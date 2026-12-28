import research.CheckerTotalPreservation
import research.CheckerRuleWeaveSharing

namespace M1.Total
open UK2 UK3
open YutaUsage (Mode Fits Q rank)
variable {d : Env} {g : Ctx} {a t : Expr} {u : Uses}

/-! ## The production checker

`Request.check` stops at fixed bounds and records less. What it does accept is
admitted by the declarative judgment, and `accept` accepts it. -/

private theorem loopKeeps {P : Binder → Prop} {bs g out : Ctx} {fn : Binder → Ctx → E (ForInStep Ctx)}
    (step : ∀ {b g r}, fn b g = .ok r → P b ∧ r = .yield (b::g)) (old : ∀ b ∈ g, P b)
    (ok : forIn bs g fn = .ok out) : out = bs.reverse ++ g ∧ ∀ b ∈ out, P b := by
  induction bs generalizing g with
  | nil => simp only [List.forIn_nil,pureOK] at ok; subst out; exact ⟨rfl,old⟩
  | cons b bs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨_,h,tail⟩ := ok
    obtain ⟨p,rfl⟩ := step h
    obtain ⟨e,all⟩ := ih (List.forall_mem_cons.mpr ⟨p,old⟩) tail
    exact ⟨by simpa using e,all⟩

theorem Grounds.audited (ok : d.audit true = .ok ()) : Grounds d := by
  refine ⟨Ready.legacy ok,?_⟩
  have w := unfolding ok
  generalize SigMap.table (definitions d) = θ at w
  generalize List.replicate d.globals.length UK3.zero = vs at w
  generalize d.globals = es at w ⊢
  induction w with
  | nil => exact .nil
  | cons _ fresh _ _ _ _ ih =>
    rw [List.map_cons,List.nodup_cons]
    exact ⟨fun m => by obtain ⟨a,m,e⟩ := List.mem_map.mp m; exact fresh a m e,ih⟩

theorem checkedRequest {q : Request} (ok : q.check d t = .ok ()) : RequestOK d q t := by
  have form := (accepted ok).1
  obtain ⟨audit,wf⟩ := checkedForm ok
  have v := Grounds.audited audit
  obtain ⟨u,m,b⟩ := inventory ok
  unfold Request.measure Request.measureAt at m
  simp only [bindOK,pureOK] at m
  obtain ⟨_,_,p,run,_,_,rfl⟩ := m
  have j := checkedType ok
  unfold Request.form at form
  simp only [bindOK] at form
  obtain ⟨_,_,g,loop,last⟩ := form
  obtain ⟨eq,marks⟩ := loopKeeps (P := fun b => Share d.data b ∧ Evident d.data b.ty)
    (by
      intro b g r z
      simp only [bindOK,pureOK,discardOK] at z
      obtain ⟨_,i,_,_,_,s,rfl⟩ := z
      exact ⟨⟨validated s,inferEvident d _ i⟩,rfl⟩) (by simp) loop
  rw [List.append_nil,List.reverse_reverse] at eq
  subst g
  simp only [discardOK] at last
  obtain ⟨_,goal,_,sort⟩ := last
  have ty := (UK3.sound d _ goal).conv (level sort)
  obtain ⟨z,pt,k⟩ := ((inferEvident d _ run).price v wf j).2 (counts d _ run)
  exact ⟨wf,⟨_,ty⟩,j,frameOf v wf marks,((inferEvident d _ goal).price v wf ty).1,z,pt,k.budget b⟩

/-! ### Families -/

private theorem small (v : Grounds d) (w : Formed d g) (j : Judges d g t (.univ 0))
    (e : Evident d.data t) : SmallType d g t := ⟨j,(e.price v w j).1⟩

variable {k : String} {f : Family} {b : Bool}

/-- What one pass of `registerFamily` over a field establishes. -/
private def FieldRead (d : Env) (k : String) (f : Family) (b : Bool) (g : Ctx) : Field → Prop
  | .stored x => Judges d g x.ty (.univ 0) ∧ Evident d.data x.ty ∧ Share d.data x
  | .child m ix => Inst d g [] (f.indices.map Binder.index) ix ∧ (∀ x ∈ ix, Evident d.data x) ∧
      (b = true ∨ Share d.data ⟨m,.fam k ix⟩)

private theorem fieldsRead (fresh : d.families.lookup k = none) (v : Grounds (header d k f))
    {fn : Field → Ctx → E (ForInStep Ctx)}
    (step : ∀ {a g r}, fn a g = .ok r → FieldRead d k f b g a ∧ r = .yield (a.binding k::g))
    {result fs out} (safe : b = true → ∀ x, Field.stored x ∈ fs → x.mode ≠ .index →
      ∃ a, compute x.ty = .ok a ∧ shareShape d.data a = true)
    (w : Formed (header d k f) g) (ok : forIn fs g fn = .ok out)
    (last : Inst d out [] (f.indices.map Binder.index) result) (le : ∀ x ∈ result, Evident d.data x) :
    RowOK (header d k f) k b result g fs := by
  have inc : Includes d (header d k f) := headerIncludes fresh
  have self := headerLookup d k f
  induction fs generalizing g with
  | nil =>
    simp only [List.forIn_nil,pureOK] at ok; subst ok
    exact ⟨freshArgs fresh last,small v w (.fam self (inc.args last)) (.fam le)⟩
  | cons x fs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨_,s,tail⟩ := ok
    obtain ⟨p,rfl⟩ := step s
    have more := fun h y m => safe h y (List.mem_cons_of_mem _ m)
    cases x with
    | stored y =>
      obtain ⟨j,e,s⟩ := p
      have j' := inc.judge j
      refine ⟨⟨noForward fresh j,shareAt s v w ⟨_,j'⟩,fun h paid => ?_⟩,small v w j' e,
        ih more (.cons w j') tail⟩
      obtain ⟨n,run,sh⟩ := safe h y (List.mem_cons_self ..) paid
      obtain ⟨red,z⟩ := Compute.correct run
      exact ⟨n,⟨w,⟨_,j'⟩,red,stableOfSettled z⟩,(shareShape_iff _ _).mp sh⟩
    | child m ix =>
      obtain ⟨j,e,s⟩ := p
      have j' : Judges (header d k f) g (.fam k ix) (.univ 0) := .fam self (inc.args j)
      exact ⟨⟨freshArgs fresh j,s.imp_right fun s => shareAt s v w ⟨_,j'⟩⟩,small v w j' (.fam e),
        ih more (.cons w j') tail⟩

private theorem registered {out : Env} (v : Foundation d) (no : d.globals = [])
    (sc : familyScoped k f = true) (safe : b = true → storedSafe d.data (f.rows.flatMap Row.fields) = .ok ())
    (ok : registerFamily d k f b = .ok out) : FamilyOK d k b f := by
  have typed := registerTyped no ok v.reg b
  obtain ⟨⟨_,fresh,e,fe,ge,ix,_⟩,_⟩ := typed
  unfold registerFamily at ok
  cases all : f.rows.all rowClosed <;> rw [all] at ok
  · contradiction
  cases dup : (d.families.lookup k).isSome <;>
    simp only [dup,Bool.false_eq_true,ite_true,ite_false] at ok
  case true => contradiction
  simp only [bindOK,pureOK] at ok
  obtain ⟨_,il,_,rl,_⟩ := ok
  have grounds : Grounds d := ⟨v.ready,by rw [no]; exact .nil⟩
  have indices : ∀ {xs g out}, Formed d g → forIn xs g (fun a (r : Ctx) => do
      UK2.same (← UK2.infer d limit false r a).ty (.univ 0)
      pure (ForInStep.yield (Binder.index a::r))) = .ok out → IndexOK d g xs := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => trivial
    | cons x xs ih =>
      intro g out w ok
      rw [List.forIn_cons,bindOK] at ok
      obtain ⟨_,s,tail⟩ := ok
      simp only [bindOK,pureOK] at s
      obtain ⟨_,i,_,eq,rfl⟩ := s
      have j := convert (UK3.sound d _ i) eq
      exact ⟨small grounds w j (inferEvident d _ i),ih (.cons w j) tail⟩
  have io := indices .nil il
  have hs := headerSafe v no fresh sc (indexTyped io)
  have hg : Grounds (header d k f) := ⟨hs.ready,by
    change (d.globals.map Entry.name).Nodup; rw [no]; exact .nil⟩
  refine ⟨no,fresh,sc,io,?_⟩
  intro row mem
  have rows : ∀ {xs : List Row} {fn : Row → PUnit → E (ForInStep PUnit)} {i o}, forIn xs i fn = .ok o →
      (∀ {r i o}, fn r i = .ok o → (∃ y, o = .yield y) ∧ (r ∈ f.rows → RowOK (header d k f) k b r.result [] r.fields)) →
      (∀ r ∈ xs, r ∈ f.rows) → ∀ r ∈ xs, RowOK (header d k f) k b r.result [] r.fields := by
    intro xs fn
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro i o ok step sub
      rw [List.forIn_cons,bindOK] at ok
      obtain ⟨_,s,tail⟩ := ok
      obtain ⟨⟨_,rfl⟩,p⟩ := step s
      exact List.forall_mem_cons.mpr ⟨p (sub _ (List.mem_cons_self ..)),
        ih tail step fun r m => sub r (List.mem_cons_of_mem _ m)⟩
  refine rows rl ?_ (fun _ m => m) row mem
  intro r i o hr
  simp only [bindOK,pureOK,discardOK] at hr
  obtain ⟨_,fl,_,⟨_,last⟩,rfl⟩ := hr
  refine ⟨⟨_,rfl⟩,fun here => ?_⟩
  refine fieldsRead fresh hg ?_ ?_ .nil fl (arguments (UK3.sound d _) last)
    (argumentsEvident (fun h => inferEvident d _ h) last)
  · intro x g r z
    cases x <;> simp only [bindOK,pureOK,discardOK] at z
    · obtain ⟨_,i,_,e,_,s,rfl⟩ := z
      exact ⟨⟨convert (UK3.sound d _ i) e,inferEvident d _ i,validated s⟩,rfl⟩
    · obtain ⟨_,⟨_,i⟩,_,s,rfl⟩ := z
      refine ⟨⟨arguments (UK3.sound d _) i,argumentsEvident (fun h => inferEvident d _ h) i,?_⟩,rfl⟩
      cases b with
      | true => exact .inl rfl
      | false => exact .inr (validated s)
  · intro h x m paid
    exact storedEvidence (safe h) (List.mem_flatMap.mpr ⟨r,here,m⟩) paid

private def declareOne (x : String × Bool × Family) (d : Env) : E (ForInStep Env) := do
  let next ← if x.2.1 then declareData d x.1 x.2.2 else declare d x.1 x.2.2
  return .yield next

private theorem declared {d out : Env} {xs : FamilyList} (no : d.globals = [])
    (data : d.data = dataFor d.families) (old : Families d.families)
    (sc : ∀ x ∈ xs, familyScoped x.1 x.2.2 = true) (ok : forIn xs d declareOne = .ok out) :
    Families out.families ∧ out.data = dataFor out.families ∧ out.families = xs.reverse ++ d.families := by
  induction xs generalizing d with
  | nil => simp only [List.forIn_nil,pureOK] at ok; subst out; exact ⟨old,data,rfl⟩
  | cons x xs ih =>
    obtain ⟨key,b,f⟩ := x
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨_,a,tail⟩ := ok
    have here : d = prefixEnv d.families := by cases d; simp_all [prefixEnv]
    have v : Foundation d := here ▸ old.foundation
    have sco := sc _ (List.mem_cons_self ..)
    have next : ∃ e : Env, e.globals = [] ∧ e.families = (key,b,f)::d.families ∧ e.data = dataFor e.families ∧ Families e.families ∧
        forIn xs e declareOne = .ok out := by
      unfold declareOne at a
      cases b with
      | false =>
        simp only [Bool.false_eq_true,ite_false,bindOK,pureOK,declare] at a
        obtain ⟨_,q,rfl⟩ := a
        have fam := registered v no sco (by simp) q
        obtain ⟨_,rfl⟩ := registerTyped no q v.reg false
        exact ⟨{d with families := (key,false,f)::d.families},no,rfl,data,⟨old,here ▸ fam⟩,tail⟩
      | true =>
        simp only [ite_true,declareData,bindOK,pureOK] at a
        obtain ⟨_,⟨_,q,_,safe,rfl⟩,rfl⟩ := a
        have fam := registered v no sco (fun _ => safe) q
        obtain ⟨_,rfl⟩ := registerTyped no q v.reg true
        exact ⟨{d with families := (key,true,f)::d.families,data := key::d.data},no,rfl,by simp [dataFor,data],⟨old,here ▸ fam⟩,tail⟩
    obtain ⟨e,no,shape,data,old,tail⟩ := next
    obtain ⟨x,y,z⟩ := ih no data old (fun x m => sc x (List.mem_cons_of_mem _ m)) tail
    exact ⟨x,y,by rw [z,shape]; simp⟩

theorem auditFamilies (ok : d.audit true = .ok ()) :
    Families d.families ∧ d.data = dataFor d.families := by
  have sc := (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  unfold Env.audit at ok
  obtain ⟨_,h,_⟩ := bindOK.mp ok
  unfold Env.rebuild at h
  split at h
  · rw [bindOK] at h
    obtain ⟨p,f,h⟩ := h
    simp only at h
    split at h
    · rename_i sameData
      have out := declared (d := {}) (xs := d.families.reverse) rfl rfl trivial
        (fun x m => List.all_eq_true.mp sc x (List.mem_reverse.mp m)) f
      obtain ⟨fams,data,shape⟩ := out
      simp only [List.reverse_reverse,List.append_nil] at shape
      rw [shape] at fams data
      have := eq_of_beq sameData
      exact ⟨fams,by simp_all⟩
    · contradiction
  · contradiction

/-! ### Definitions -/

private theorem auditDeclared (ok : d.audit true = .ok ()) : ∀ a ∈ d.globals, Declared d.data a := by
  obtain ⟨out,h⟩ := Delta.familyPrefix ok
  have go : ∀ (xs : List Entry) es, forIn xs {d with globals := es} Delta.extendOne = .ok out →
      ∀ a ∈ xs, Declared d.data a := by
    intro xs
    induction xs with
    | nil => simp
    | cons e xs ih =>
      intro es loop
      rw [List.forIn_cons,bindOK] at loop
      obtain ⟨_,x,tail⟩ := loop
      unfold Delta.extendOne at x
      cases src : e.source with
      | moduleInput | external => rw [src] at x; contradiction
      | definition body =>
        simp only [src,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at x
        obtain ⟨_,check,eq⟩ := x
        cases eq
        have here := extendDeclared check
        obtain ⟨_,_,rfl⟩ := Delta.extendInfo check src
        exact List.forall_mem_cons.mpr ⟨here,ih _ tail⟩
  intro a m
  exact go _ [] h a (List.mem_reverse.mpr m)

/-- One more definition, from the declarative judgments alone. -/
theorem Entries.define {fs : FamilyList} {es : List Entry} {e : Entry} {body : Expr} (old : Entries fs es)
    (fresh : UK3.Delta.Fresh es e.name) (fix : fixedAt 0 e.binding.ty = true)
    (src : e.source = .definition body) (ty : TypeOf (prefixEnv fs es) [] e.binding.ty)
    (j : Judges (prefixEnv fs es) [] body e.binding.ty)
    (use : ∃ u, Spends (prefixEnv fs es) [] body u ∧ CapturesOnlyReusable es u)
    (m : Declared (dataFor fs) e) : Entries fs (e::es) := by
  have v : Grounds (prefixEnv fs es) := Built.grounds ⟨rfl,old⟩
  obtain ⟨u,s,cap⟩ := use
  obtain ⟨z,p,k⟩ := ((m.body _ src).price v .nil j).2 s
  refine ⟨old,fresh,fix,ty,shareAt m.binding v .nil ty,
    (m.type.price v .nil ty.choose_spec).1,body,src,j,z,p,?_⟩
  intro i used
  have lt : i.val < es.length := i.isLt
  have at_ : (es[i.val],i.val) ∈ es.zipIdx := by simp [List.mem_zipIdx_iff_getElem?,lt]
  have h := cap _ at_ (fun zero => used (by
    have := (k i.val 0).2 (by rw [zero]; decide)
    rw [this,zero]))
  exact ⟨h.1,Usage.fits k i.val h.2⟩

private theorem entriesOf {fs : FamilyList} {es : List Entry} (fam : Families fs)
    (defs : Definitions (prefixEnv fs) es) (fix : ∀ e ∈ es, fixedAt 0 e.binding.ty = true)
    (marks : ∀ e ∈ es, Declared (dataFor fs) e) : Entries fs es := by
  induction defs with
  | empty => exact fam
  | @define es e body _ fresh src ty j _ use ih =>
    exact (ih (fun x m => fix x (List.mem_cons_of_mem _ m)) fun x m => marks x (List.mem_cons_of_mem _ m)).define
      fresh (fix e (List.mem_cons_self ..)) src ty j use (marks e (List.mem_cons_self ..))

/-- The bounded audit is sound for the unbounded one. -/
theorem auditBuilt (ok : d.audit true = .ok ()) : Built d := by
  obtain ⟨fam,data⟩ := auditFamilies ok
  refine ⟨data,entriesOf fam ?_ ?_ ?_⟩
  · have := auditDefinitions ok
    simpa only [prefixEnv,← data] using this
  · exact List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).1
  · rw [← data]; exact auditDeclared ok

/-- Whatever the production checker accepts, the total checker accepts. The
converse fails for every fixed bound: `productionGap`. -/
theorem production {q : Request} (ok : q.check d t = .ok ()) : accepts d q t = true :=
  (accepts_iff ..).mpr ⟨auditBuilt (checkedForm ok).1,checkedRequest ok⟩

/-- So a reduct of what production accepts is accepted, without running it again. -/
theorem productionReduct {q : Request} {r} (ok : q.check d t = .ok ()) (p : Star t r) :
    accepts d q r = true := readmission (production ok) p

#print axioms auditBuilt
#print axioms production
#print axioms productionReduct
end M1.Total
