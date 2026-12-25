import research.UK3.Subject
namespace UK3
open UK2 Expr

theorem fixedRun {n a} (ok : fixedAt n a = true) (s : Sub) :
    run (raises s n) a = a := by
  have fix : mapVars (restrictVars n) 0 a = a := eq_of_beq ok
  have h : ∀ d i, mapVars (atDepth s) (d+n) (restrictVars n d i) = restrictVars n d i := by
    intro d i
    unfold restrictVars
    split
    · simp [mapVars,show i+d < d+n by omega]
    · simp [mapVars]
  have e := fusion _ _ _ n h a 0
  rw [Nat.zero_add,fix] at e
  rw [runUnder]
  exact e

theorem fixedTel {n bs} (ok : scopedTel n bs = true) (s : Sub) :
    tel (raises s n) bs = bs := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    simp only [scopedTel,Bool.and_eq_true] at ok
    rw [tel,show up (raises s n) = raises s (n+1) from rfl,ih ok.2]
    simp [onBinder,fixedRun ok.1]

theorem fieldsLocal {key fs n} (h : scopedTel n (fs.map (Field.binding key)) = true) :
    LocalFields key n fs := by
  induction fs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.map_cons,scopedTel,Bool.and_eq_true] at h
    exact ⟨scopedAt h.1,ih h.2⟩

theorem familyLocal {d key f} (ok : Env.scoped d = true) (found : family d key = .ok f) :
    familyScoped key f = true := by
  unfold family at found
  split at found
  · rename_i pair
    cases found
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp pair
    have h := (Bool.and_eq_true _ _).mp ok |>.2
    rw [eq] at h
    exact List.all_eq_true.mp h _ (List.mem_append_right _ (List.mem_cons_self ..))
  · contradiction

theorem rowScopes {d} (h : Env.scoped d = true) : RowScopes d := by
  intro key f found row mem
  have ok := familyLocal h found
  simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨fieldsLocal (ok.2 row mem).2,(ok.2 row mem).1⟩

theorem checkedEnv {q : Request} {d t} (ok : q.check d t = .ok ()) : d.scoped = true := by
  have h := (accepted ok).1
  unfold Request.form at h
  rw [bindOK] at h
  obtain ⟨_,a,_⟩ := h
  exact Env.auditScoped a

theorem iotaPreservation {q : Request} {d key p m bs x u}
    (ok : q.check d (.elim key p m bs x) = .ok ())
    (red : step (.elim key p m bs x) = some u) : Judges d q.ctx u q.expected :=
  checkedIota (rowScopes (checkedEnv ok)) ok red

#print axioms iotaPreservation

theorem telAppend (s : Sub) (a b : Ctx) :
    tel s (a ++ b) = tel s a ++ tel (raises s a.length) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have h : ∀ k, raises (up s) k = raises s (k+1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k i => exact congrArg up i
    simp [tel,ih,h,raises]

structure Related (r : Sub) (a b : Branch) : Prop where
  width : b.ctx.length = a.ctx.length
  original : b.originals = a.originals
  stable : a.originals.map (run (raises r a.ctx.length)) = a.originals
  typed : tel r a.ctx.reverse = b.ctx.reverse

variable {r : Sub} {a b : Branch}
theorem Related.push (rel : Related r a b) {xs ys : Ctx} (ms : List YutaUsage.Mode)
    (nonempty : 0 < xs.length) (len : ys.length = xs.length)
    (eq : tel (raises r a.ctx.length) xs.reverse = ys.reverse) :
    Related r (a.push xs ms) (b.push ys ms) := by
  let s := raises r a.ctx.length
  have shift : raises r (xs.length + a.ctx.length) = raises s xs.length := by
    suffices h : ∀ k, raises r (k + a.ctx.length) = raises s k from h _
    intro k
    induction k with
    | zero => rw [Nat.zero_add]; rfl
    | succ k ih => rw [Nat.succ_add,raises,ih]; rfl
  refine ⟨by simp [Branch.push,len,rel.width],by simp [Branch.push,len,rel.original],?_,?_⟩
  · simp only [Branch.push,List.length_append,shift,List.map_cons,List.map_map]
    have pos : run (raises s xs.length) (.var (xs.length-1)) = .var (xs.length-1) := by
      cases xs with
      | nil => contradiction
      | cons x xs =>
        simp only [List.length_cons,runUnder,mapVars]
        rw [ite_eq_left (by omega)]
    rw [pos]
    have tail : run (raises s xs.length) ∘ lift xs.length = lift xs.length ∘ run s :=
      funext (runLift s xs.length)
    rw [tail,← List.map_map]
    exact congrArg (fun l => _ :: l.map (lift xs.length)) rel.stable
  · simp only [Branch.push,List.reverse_append,telAppend,List.length_reverse,rel.typed,eq]

theorem Related.arg (rel : Related r a b) {v : Binder}
    (ok : fixedAt a.originals.length v.ty = true) :
    onBinder (raises r a.ctx.length) (a.arg v) = b.arg v := by
  simp only [onBinder,Branch.arg,runSub,rel.stable,rel.original,fixedRun ok]

theorem Related.hyp (rel : Related r a b) {ix : List Expr} {key : String}
    (ok : fixedAt a.originals.length (.fam key ix) = true) (m : Expr) :
    run (up (raises r a.ctx.length)) (a.ih m ix) = b.ih (run r m) ix := by
  let s := raises r a.ctx.length
  have stable : (ix.map (UK2.subst a.originals)).map (run s) =
      ix.map (UK2.subst a.originals) := by
    have eq := rel.arg (v := ⟨lin,.fam key ix⟩) ok
    simp only [onBinder,Branch.arg,rel.original,Binder.mk.injEq,true_and] at eq
    rw [← runPlug,runFam,runFam] at eq
    rw [runPlug] at eq
    exact Expr.fam.inj eq |>.2
  have lifted : (ix.map (fun x => lift 1 (UK2.subst a.originals x))).map (run (up s)) =
      ix.map (fun x => lift 1 (UK2.subst a.originals x)) := by
    have eq := congrArg (List.map (lift 1)) stable
    simp only [List.map_map,Function.comp_def] at eq ⊢
    have step : ∀ t, run (up s) (lift 1 t) = lift 1 (run s t) := runLift s 1
    simp only [step,eq]
  unfold Branch.ih
  rw [runApps,rel.width,rel.original,List.map_append,lifted,List.map_cons,List.map_nil,
    runVar,up,show run (up s) (lift (a.ctx.length+1) m) = _ from runLift r (a.ctx.length+1) m]

theorem Related.grow {key m fs bits out}
    (rel : Related r a b) (ok : UK2.grow key m a fs bits = .ok out)
    (closed : scopedTel a.originals.length (fs.map (Field.binding key)) = true) :
    ∃ out', UK2.grow key (run r m) b fs bits = .ok out' ∧ Related r out out' ∧
      out.originals.length = fs.length + a.originals.length := by
  induction fs generalizing a b bits with
  | nil =>
    cases bits with
    | nil => rw [UK2.grow] at ok; cases ok; exact ⟨b,rfl,rel,by simp⟩
    | cons => simp [UK2.grow,throw] at ok
  | cons field fs ih =>
    simp only [List.map_cons,scopedTel,Bool.and_eq_true] at closed
    cases bits with
    | nil => simp [UK2.grow,throw] at ok
    | cons bit rest =>
      cases bit with
      | false =>
        rw [UK2.grow] at ok ⊢
        have next := rel.push (xs := [a.arg (field.binding key)])
          (ys := [b.arg (field.binding key)]) [] (by simp) rfl
          (by simp only [List.reverse_singleton,tel,rel.arg closed.1])
        obtain ⟨v,h,u,l⟩ := ih next ok (by simpa [Branch.push] using closed.2)
        refine ⟨v,h,u,?_⟩
        simp [Branch.push] at l ⊢
        omega
      | true =>
        cases field with
        | stored => rw [UK2.grow] at ok; contradiction
        | child c ix =>
          rw [UK2.grow] at ok ⊢
          let x := Field.binding key (.child c ix)
          have e : onBinder (raises r a.ctx.length) (a.arg x) = b.arg x := rel.arg closed.1
          have ty := congrArg Binder.ty e
          have hyp := rel.hyp (key := key) (ix := ix) closed.1 m
          have next := rel.push (xs := (a.arg x).descend (a.ih m ix))
            (ys := (b.arg x).descend (b.ih (run r m) ix)) [c] (by exact Nat.zero_lt_succ _) rfl
            (by simp only [Binder.descend,List.reverse_cons,List.reverse_nil,List.nil_append,
                  List.cons_append,tel,onBinder,Binder.index,hyp]
                exact congrArg (fun t => Binder.index t :: [⟨c,b.ih (run r m) ix⟩]) ty)
          obtain ⟨v,h,u,l⟩ := ih next ok (by simpa [Branch.push] using closed.2)
          refine ⟨v,h,u,?_⟩
          simp [Branch.push] at l ⊢
          omega

theorem runArrows (r : Sub) (bs : Ctx) (t : Expr) :
    run r (arrows bs t) = arrows (tel r bs) (run (raises r bs.length) t) := by
  induction bs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [show arrows (x::xs) t = .pi .once x.mode x.ty (arrows xs t) from rfl,runPi,ih]
    have h : ∀ k, raises (up r) k = raises r (k+1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k i => exact congrArg up i
    rw [h]
    rfl

theorem Related.expected (rel : Related r a b) {row : Row}
    (ok : rowClosed row = true) (len : a.originals.length = row.fields.length)
    (key : String) (j : Nat) (m : Expr) :
    run r (a.expected key j row m) = b.expected key j row (run r m) := by
  let s := raises r a.ctx.length
  have ix : (row.result.map (UK2.subst a.originals)).map (run s) =
      row.result.map (UK2.subst a.originals) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have fixed : fixedAt row.fields.length t = true := List.all_eq_true.mp ok t ht
    rw [Function.comp_apply,runSub,len,fixedRun fixed]
    exact congrArg (fun l => UK2.subst l t) rel.stable
  have goal : run s (a.goal key j row m) = b.goal key j row (run r m) := by
    unfold Branch.goal
    rw [runApps,List.map_append,ix,List.map_cons,List.map_nil,runIntro,List.map_reverse,
      rel.original,rel.width,show a.originals.map (run s) = _ from rel.stable,
      show run s (lift a.ctx.length m) = _ from runLift r a.ctx.length m]
  have form : ∀ u z, Branch.expected u key j row z =
      arrows u.ctx.reverse (u.goal key j row z) := by
    intros
    simp [Branch.expected,arrows,List.foldr_reverse]
  rw [form,form,runArrows,rel.typed,List.length_reverse,goal]

-- The universe at the end of a motive's type plays no part in its scope.
theorem motiveFixed {key f} (h : ∀ s, run s (motiveTy key f) = motiveTy key f) :
    ∀ s l, run s (motiveTy key f l) = motiveTy key f l := by
  have fold : ∀ (xs : List Expr) (a : Expr) (s : Sub) (l : Nat),
      run s (xs.foldr (Expr.pi .many .index) (.pi .many .index a (.univ 0))) =
        xs.foldr (Expr.pi .many .index) (.pi .many .index a (.univ 0)) →
      run s (xs.foldr (Expr.pi .many .index) (.pi .many .index a (.univ l))) =
        xs.foldr (Expr.pi .many .index) (.pi .many .index a (.univ l)) := by
    intro xs a
    induction xs with
    | nil => intro s l e; simpa using e
    | cons x xs ih =>
      intro s l e
      simp only [List.foldr_cons,runPi,Expr.pi.injEq,true_and] at e ⊢
      exact ⟨e.1,ih _ _ e.2⟩
  exact fun s l => fold _ _ s l (h s)

theorem signature {d : Env} (ok : d.scoped = true) : Signature d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e i mem s
    have h := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
    exact fixedRun (n := 0) (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).1 _ h) s
  · intro key f found s
    have h := familyLocal ok found
    simp only [familyScoped,Bool.and_eq_true] at h
    exact fixedTel h.1.2 s
  · intro key f found s
    have h := familyLocal ok found
    simp only [familyScoped,Bool.and_eq_true] at h
    exact motiveFixed (fixedRun h.1.1) s
  · intro key f found row mem
    have h := familyLocal ok found
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨closed,fields⟩ := h.2 row mem
    refine ⟨fixedTel fields,fun s t ht => fixedRun (List.all_eq_true.mp closed _ ht) s,?_⟩
    intro bits m scope built s j
    unfold branchScope at built ⊢
    simp only [bindOK] at built ⊢
    obtain ⟨u,good,v⟩ := built
    have start : Related s {} {} := ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨b',grow,rel,len⟩ := start.grow (key := key) (m := m) (fs := row.fields)
      (bits := bits) good fields
    split at v
    · rename_i guard
      cases v
      refine ⟨b',⟨b',grow,?_⟩,rel.expected closed (by simpa using len) key j m⟩
      simp only [rel.width,rel.original,guard,ite_true]
      rfl
    · contradiction

theorem checkedSubstitution {d : Env} {q : Request} {t s h} (ok : q.check d t = .ok ())
    (w : Maps d s q.ctx h) : Judges d h (run s t) (run s q.expected) :=
  substitution (signature (checkedEnv ok)) (checkedType ok) w

#print axioms checkedSubstitution
end UK3
