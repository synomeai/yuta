import Yuta.Kernel.M1.AuditSound
import Yuta.Kernel.M1.Declarations
namespace M1.Total
open UK2 UK3
variable {d : Env} {g : Ctx}

theorem restricted {a n} (fix : fixedAt n a = true) {xs : List Expr} {k : Nat}
    (seen : ∀ i, i < n → xs[i]? = some (.var (i+k))) : UK2.subst xs a = lift k a := by
  have h : mapVars (restrictVars n) 0 a = a := eq_of_beq fix
  have u := fusion (restrictVars n) (replace xs)
    (fun d i => mapVars (shift k) d (restrictVars n d i)) 0 (by
      intro d i
      unfold restrictVars
      split
      · rename_i l
        simp [mapVars,replace,shift,seen i l,show ¬i+d < d by omega,lift]
      · simp [mapVars]) a 0
  have v := fusion (restrictVars n) (shift k)
    (fun d i => mapVars (shift k) d (restrictVars n d i)) 0 (by intros; rfl) a 0
  rw [h] at u v
  exact u.trans v.symm

theorem variables {bs n seen} (fix : scopedTel n bs = true)
    (ok : ∀ i, i < n → (seen : List Expr)[i]? = some (.var (i+bs.length))) :
    Inst d (bs.reverse ++ g) seen bs ((List.range bs.length).reverse.map Expr.var) := by
  induction bs generalizing n seen g with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [scopedTel,Bool.and_eq_true] at fix
    simp only [List.length_cons,List.range_succ,List.reverse_append,
      List.singleton_append,List.reverse_cons,List.append_assoc]
    refine .cons ?_ (ih fix.2 ?_)
    · rw [restricted fix.1 ok]
      apply Judges.var (b := b)
      rw [List.getElem?_append_right (by simp)]
      simp
    · intro i l
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem?_cons_succ,ok i (by omega)]
        simp only [List.length_cons]; congr 2; omega

theorem motiveForm {k f l} (u : family d k = .ok f) (sc : d.scoped = true)
    (idx : Typed d [] (f.indices.map Binder.index)) : TypeOf d g (motiveTy k f l) := by
  apply closedType (signature sc)
  have fix := familyLocal sc u
  simp only [familyScoped,Bool.and_eq_true] at fix
  rw [show motiveTy k f l = tele .many (f.indices.map Binder.index)
      (.pi .many .index (.fam k ((List.range f.indices.length).reverse.map Expr.var)) (.univ l)) by
    simp [motiveTy,tele,List.foldr_map,Binder.index]]
  apply closeTele _ idx
  refine ⟨_,.pi (.fam u ?_) .univ⟩
  simpa only [List.length_map] using variables (d := d) (g := []) (seen := []) fix.1.2 (by simp)


theorem shiftMap (g extra : Ctx) : Maps d (fun i => .var (i+extra.length)) g (extra ++ g) := by
  intro i b e
  rw [runShift,lift_add,Nat.add_right_comm]
  exact .var (b := b) (by simp [List.getElem?_append_right,e])

theorem localPrefix {ps qs : Ctx} {n} (h : scopedTel n (ps ++ qs) = true) :
    scopedTel n ps = true := by
  induction ps generalizing n with
  | nil => rfl
  | cons b ps ih =>
    simp only [List.cons_append,scopedTel,Bool.and_eq_true] at *
    exact ⟨h.1,ih h.2⟩

theorem moved {ps : Ctx} {s : Branch} (sig : Signature d)
    (fix : scopedTel 0 ps = true)
    (p : Inst d (s.ctx ++ g) [] ps s.originals.reverse)
    (b : Binder) (fixed : fixedAt ps.length b.ty = true) (a : Expr) (modes) (ex : Ctx)
    (eq : a = (s.arg b).ty) (pos : ∃ mode, ex[ex.length-1]? = some (⟨mode,a⟩ : Binder)) :
    Inst d ((s.push ex modes).ctx ++ g) [] (ps ++ [b]) (s.push ex modes).originals.reverse := by
  have u := replaceArgs sig (shiftMap _ ex) p
  simp only [List.map_nil,List.length_nil,raises,runShift,List.map_reverse] at u
  rw [show tel (fun i => .var (i+ex.length)) ps = ps from fixedTel fix _] at u
  simp only [Branch.push,List.append_assoc,List.reverse_cons]
  apply instAppend u
  apply Inst.cons _ Inst.nil
  simp only [List.reverse_reverse,List.append_nil]
  have len : s.originals.length = ps.length := by simpa using instLength p
  obtain ⟨m,z⟩ := pos
  have lt := List.getElem?_eq_some_iff.mp z |>.1
  have v := Judges.var (d := d) (g := ex ++ (s.ctx ++ g)) (i := ex.length-1)
    (b := ⟨m,a⟩) (by rw [List.getElem?_append_left lt]; exact z)
  change Judges _ _ _ (lift _ a) at v
  rw [show ex.length - 1 + 1 = ex.length by omega,eq] at v
  change Judges _ _ _ (lift _ (UK2.subst s.originals b.ty)) at v
  rw [← runShift,runSub,runShift] at v
  -- The domain is closed relative to the earlier binders.
  rw [len,fixedRun fixed] at v
  exact v

theorem closeCtx {xs : Ctx} {t} (formed : Formed d (xs ++ g)) (a : TypeOf d (xs ++ g) t) :
    TypeOf d g (xs.foldl (fun t b => .pi .once b.mode b.ty t) t) := by
  induction xs generalizing t with
  | nil => exact a
  | cons b bs ih =>
    cases formed with
    | cons w j =>
      obtain ⟨l,h⟩ := a
      exact ih w ⟨_,.pi j h⟩

theorem asMap {ps xs} (p : Inst d g [] ps xs.reverse) :
    Maps d (plug xs) ps.reverse g := by
  simpa using instMap (g := []) (by simp [Maps]) p

theorem movedMotive {k f m l} (sig : Signature d) (h : family d k = .ok f)
    (j : Judges d g m (motiveTy k f l)) (ex : Ctx) :
    Judges d (ex ++ g) (lift ex.length m) (motiveTy k f l) := by
  have v := substitution sig j (shiftMap _ ex)
  rw [sig.motive _ _ h,runShift] at v
  exact v

theorem suffix {ps qs : Ctx} {n} (h : scopedTel n (ps ++ qs) = true) :
    scopedTel (n+ps.length) qs = true := by
  induction ps generalizing n with
  | nil => simpa using h
  | cons b ps ih =>
    simp only [List.cons_append,scopedTel,Bool.and_eq_true] at h
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2

theorem growTyped {k f m l s} {fs : List Field} {bits out ps}
    (sig : Signature d) (h : family d k = .ok f) (j : Judges d g m (motiveTy k f l))
    (form : Formed d (Branch.ctx s ++ g))
    (p : Inst d (s.ctx ++ g) [] ps s.originals.reverse)
    (fix : scopedTel 0 (ps ++ fs.map (Field.binding k)) = true)
    (t : Typed d ps.reverse (fs.map (Field.binding k)))
    (v : grow k m s fs bits = .ok out) :
    Formed d (out.ctx ++ g) ∧
    Inst d (out.ctx ++ g) [] (ps ++ fs.map (Field.binding k)) out.originals.reverse := by
  induction fs generalizing s ps bits with
  | nil =>
    cases bits with
    | cons => contradiction
    | nil => cases v; simpa using And.intro form p
  | cons a fs ih =>
    cases bits with
    | nil => contradiction
    | cons b bits =>
      let arg := a.binding k
      have u := substitution sig t.1 (asMap p)
      rw [runUniv,runPlug] at u
      have fix' := suffix fix
      simp only [Nat.zero_add,List.map_cons,scopedTel,Bool.and_eq_true] at fix'
      have next : ∀ ex modes, Formed d (ex ++ (s.ctx ++ g)) →
          (∃ mode, ex[ex.length-1]? = some (⟨mode,(s.arg arg).ty⟩ : Binder)) →
          grow k m (s.push ex modes) fs bits = .ok out →
          Formed d (out.ctx ++ g) ∧ Inst d (out.ctx ++ g) []
            (ps ++ (a::fs).map (Field.binding k)) out.originals.reverse := by
        intro ex modes w z q
        have z' := moved sig (localPrefix fix) p arg fix'.1 _ modes ex rfl z
        have target := ih (s := s.push ex modes) (ps := ps ++ [arg]) (bits := bits)
          (by simpa [Branch.push] using w) z' (by simpa [arg] using fix)
          (by simpa [arg] using t.2) q
        simpa [arg] using target
      cases b with
      | false =>
        exact next [s.arg arg] [] (.cons form u) ⟨_,rfl⟩ v
      | true =>
        cases a with
        | stored => contradiction
        | child mode ix =>
          let x := s.arg ⟨mode,.fam k ix⟩
          have ux : Judges d (s.ctx ++ g) x.ty (.univ 0) := u
          have eq : x.ty = .fam k (ix.map (UK2.subst s.originals)) := by
            simp [x,Branch.arg,← runPlug]
          have y := weaken sig ux ⟨keep x.mode,x.ty⟩
          rw [eq,← runShift,runFam,runUniv,runShift] at y
          obtain ⟨_,hf,args⟩ := declNeeds ⟨_,y⟩
          cases h.symm.trans hf
          have mm := movedMotive sig h j (⟨keep x.mode,x.ty⟩::s.ctx)
          have vx := Judges.var (d := d) (g := ⟨keep x.mode,x.ty⟩::(s.ctx ++ g))
            (i := 0) (b := ⟨keep x.mode,x.ty⟩) rfl
          rw [show (Binder.mk (keep x.mode) x.ty).ty = x.ty from rfl,eq,← runShift,runFam,runShift] at vx
          rw [eq] at mm
          have why := useMotive mm args vx
          have hyp : Judges d (⟨keep x.mode,x.ty⟩::(s.ctx ++ g)) (s.ih m ix) (.univ l) := by
            simpa [Branch.ih,eq,List.map_map,Function.comp_def] using why
          exact next (x.descend (s.ih m ix)) [mode] (.cons (.cons form ux) hyp) ⟨_,rfl⟩ v


theorem schemaOf (sc : d.scoped = true) (reg : Registered d.families)
    (globals : ∀ a ∈ d.globals, TypeOf d [] a.binding.ty) : Schema d := by
  have sig := signature sc
  refine ⟨fun _ _ a mem => closedType sig (globals a mem),?_,?_,?_,?_,?_,?_⟩
  · intro g _ k f h
    obtain ⟨_,w,i,_⟩ := older reg h
    exact typedTel sig (typedIndices w i) (by simp [Maps])
  · intro g _ k f h r mem
    obtain ⟨_,w,_,rows⟩ := older reg h
    exact typedTel sig (typedFields w h (rows r mem)).1 (by simp [Maps])
  · intro g _ k f h r mem xs a
    obtain ⟨_,w,_,rows⟩ := older reg h
    have p := (typedFields w h (rows r mem)).2
    have m := instMap (g := []) (by simp [Maps]) a
    exact ⟨0,.fam h (by simpa [runPlug] using atIndices sig h m p)⟩
  · intro g _ k f h l
    obtain ⟨_,w,i,_⟩ := older reg h
    exact motiveForm h sc (typedIndices w i)
  · intro g form k f h m l j r i atRow bits s built
    have mem := List.mem_of_getElem? atRow
    obtain ⟨_,w,_,rows⟩ := older reg h
    obtain ⟨t,v⟩ := typedFields w h (rows r mem)
    rw [List.append_nil] at v
    have fix := familyLocal sc h
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at fix
    unfold branchScope at built
    rw [bindOK] at built
    obtain ⟨q,u,b⟩ := built
    simp only at b
    split at b
    · cases b
      obtain ⟨ctx,p⟩ := growTyped (s := {}) (ps := []) (fs := r.fields) (bits := bits)
        sig h j form .nil (fix.2 r mem).2 t u
      have a := atIndices sig h (asMap p) v
      rw [runPlug] at a
      have z := Judges.intro h atRow p
      rw [List.reverse_reverse] at z
      exact closeCtx ctx ⟨_,useMotive (movedMotive sig h j s.ctx) a z⟩
    · contradiction
  · intro g _ k f h m l j x ix a z
    obtain ⟨_,y⟩ := a
    obtain ⟨_,l,args⟩ := declNeeds ⟨_,y⟩
    cases h.symm.trans l
    exact ⟨_,useMotive j args z⟩

structure Ready (d : Env) : Prop extends Basis d where
  schema : Schema d

theorem validSchema (ok : ValidEnv d) : Schema d :=
  schemaOf (scope_iff.mpr ok.scope) ok.families (globalTypes ok)

#print axioms validSchema

theorem auditedSchema (ok : d.audit true = .ok ()) : Schema d :=
  validSchema (auditSound ok)

theorem Ready.legacy (ok : d.audit true = .ok ()) : Ready d :=
  ⟨Basis.legacy ok,auditedSchema ok⟩

def decideType (ok : d.audit true = .ok ()) := verify (Basis.legacy ok) (auditedSchema ok)

theorem decideType_iff (ok : d.audit true = .ok ()) (g : Ctx) (t a : Expr) :
    decideType ok g t a = true ↔ Formed d g ∧ TypeOf d g a ∧ Judges d g t a :=
  verifyComplete (Basis.legacy ok) (auditedSchema ok) g t a

#print axioms auditedSchema
#print axioms decideType_iff
end M1.Total
