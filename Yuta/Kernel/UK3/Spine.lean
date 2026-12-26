import Yuta.Kernel.UK3.Transport
namespace UK3
open UK2 Expr

theorem openOne (xs : List Expr) (x e : Expr) :
    UK2.subst [x] (run (up (plug xs)) e) = UK2.subst (x::xs) e := by
  rw [← runPlug,← runPlug,runRun]
  congr 1
  funext i
  cases i with
  | zero => rw [Function.comp_apply,up,runVar]; rfl
  | succ i =>
    rw [Function.comp_apply,up,runPlug]
    have h := cancel [x] 0 (plug xs i)
    rw [lift_zero] at h
    rw [show plug (x::xs) (i+1) = plug xs i by simp [plug]]
    exact h

def arrows (bs : Ctx) (a : Expr) :=
  bs.foldr (fun b t => Expr.pi .once b.mode b.ty t) a

variable {d : Env} {g : Ctx}
theorem applyList {seen bs xs} (ok : Inst d g seen bs xs) (a : Expr) {f}
    (fn : Judges d g f (UK2.subst seen (arrows bs a))) :
    Judges d g (apps f xs) (UK2.subst (xs.reverse ++ seen) a) := by
  induction bs generalizing seen xs f with
  | nil => cases ok; exact fn
  | cons b bs ih =>
    cases ok with
    | @cons _ x _ _ _ _ head tail =>
      rw [← runPlug,show arrows (b::bs) a = .pi .once b.mode b.ty (arrows bs a) from rfl,
        runPi,runPlug] at fn
      have next := Judges.app fn .refl (x := x) (.cons (by simpa using head) .nil)
      rw [openOne] at next
      rw [List.reverse_cons,List.append_assoc]
      exact ih tail next

def LocalFields (key : String) : Nat → List Field → Prop
  | _,[] => True
  | n,f::fs => Scoped n (f.binding key).ty ∧ LocalFields key (n+1) fs

structure Prefix (d : Env) (g : Ctx) (s : Branch) (seen actual : List Expr) : Prop where
  width : actual.length = s.ctx.length
  recover : s.originals.map (UK2.subst actual) = seen
  typed : Inst d g [] s.ctx.reverse actual.reverse

variable {s : Branch} {seen actual : List Expr}
theorem Prefix.arg (p : Prefix d g s seen actual) {b : Binder}
    (closed : Scoped seen.length b.ty) :
    UK2.subst actual (s.arg b).ty = UK2.subst seen b.ty := by
  simp only [Branch.arg,compose,p.recover]
  exact closed _ _ rfl

theorem Prefix.more (p : Prefix d g s seen actual) {added : Ctx} {extra : List Expr}
    (x : Expr) (ms : List YutaUsage.Mode) (width : extra.length = added.length)
    (pos : UK2.subst (extra ++ actual) (.var (extra.length-1)) = x)
    (args : Inst d g actual added.reverse extra.reverse) :
    Prefix d g (s.push added ms) (x::seen) (extra ++ actual) := by
  refine ⟨by simp [Branch.push,width,p.width],?_,?_⟩
  · simp only [Branch.push,List.map_cons,← width,pos,List.map_map,List.cons.injEq,true_and]
    rw [← p.recover]
    exact List.map_congr_left fun t _ => dropPrefix extra actual t
  · simp only [Branch.push,List.reverse_append]
    apply instAppend p.typed
    simpa using args

theorem Prefix.ihType (p : Prefix d g s seen actual) (m x : Expr) (ix : List Expr)
    (closed : Scoped seen.length (.fam key ix)) :
    UK2.subst (x::actual) (s.ih m ix) =
      apps m (ix.map (UK2.subst seen) ++ [x]) := by
  have eq := p.arg (b := ⟨lin,.fam key ix⟩) closed
  have inner : (ix.map (UK2.subst s.originals)).map (UK2.subst actual) =
      ix.map (UK2.subst seen) := by
    simp only [Branch.arg,UK2.subst,mapVars,Expr.fam.injEq,true_and] at eq
    exact eq
  have c : UK2.subst (x::actual) (lift (s.ctx.length+1) m) = m := by
    rw [← p.width]
    exact (cancel (x::actual) 0 m).trans (lift_zero m)
  have a : (ix.map (fun z => lift 1 (UK2.subst s.originals z))).map
      (UK2.subst (x::actual)) = ix.map (UK2.subst seen) := by
    rw [← inner,List.map_map,List.map_map]
    exact List.map_congr_left fun t _ => dropPrefix [x] actual _
  unfold Branch.ih
  rw [← runPlug,runApps,runPlug,c,List.map_append,a,List.map_cons,List.map_nil]
  simp [UK2.subst,mapVars,lift_zero]

structure Elimination (d : Env) (g : Ctx) (key : String) (p : Routes)
    (m : Expr) (bs : List Expr) (f : Family) : Prop where
  found : family d key = .ok f
  routes : p.length = f.rows.length
  arms : bs.length = f.rows.length
  motive : ∃ l, Judges d g m (motiveTy key f l)
  methods : Methods d g key m (f.rows.zipIdx.zip (p.zip bs))

variable {key : String} {p : Routes} {m : Expr} {bs : List Expr} {f : Family}

theorem argumentsGrow (E : Elimination d g key p m bs f)
    {fs bits xs out} (scope : grow key m s fs bits = .ok out)
    (closed : LocalFields key seen.length fs)
    (args : Inst d g seen (fs.map (Field.binding key)) xs)
    (pre : Prefix d g s seen actual) :
    Prefix d g out (xs.reverse ++ seen) ((inputs key p m bs xs bits).reverse ++ actual) := by
  induction fs generalizing s seen actual bits xs with
  | nil =>
    cases args
    cases bits with
    | nil => rw [grow] at scope; cases scope; exact pre
    | cons => simp [grow,throw] at scope
  | cons field fs ih =>
    rw [LocalFields] at closed
    cases args with
    | @cons _ x _ _ _ _ head tail =>
      have a := pre.arg (b := field.binding key) closed.1
      cases bits with
      | nil => simp [grow,throw] at scope
      | cons down rs =>
        cases down with
        | false =>
          rw [grow] at scope
          have next := pre.more (added := [s.arg (field.binding key)]) (extra := [x]) x []
            rfl (by simp [UK2.subst,mapVars,lift_zero]) (.cons (a.symm ▸ head) .nil)
          simpa [inputs,List.append_assoc] using ih (seen := x::seen) scope closed.2 tail next
        | true =>
          cases field with
          | stored => rw [grow] at scope; contradiction
          | child b ix =>
            rw [grow] at scope
            let y := Expr.elim key p m bs x
            have child : Judges d g x (.fam key (ix.map (UK2.subst seen))) := by
              simp only [Field.binding,UK2.subst,mapVars] at head
              exact head
            have hyp : Judges d g y (UK2.subst (x::actual) (s.ih m ix)) := by
              rw [pre.ihType m x ix (key := key) closed.1]
              exact .elim E.found E.routes E.arms E.motive.choose_spec child .refl E.methods
            have first : Judges d g x (UK2.subst actual (s.arg ⟨b,.fam key ix⟩).ty) :=
              a.symm ▸ head
            have next := pre.more (added := (s.arg ⟨b,.fam key ix⟩).descend (s.ih m ix))
              (extra := [y,x]) x [b] rfl (by simp [UK2.subst,mapVars,lift_zero])
              (.cons first (.cons hyp .nil))
            simpa [inputs,List.append_assoc,y] using ih (seen := x::seen) scope closed.2 tail next

theorem applyArm (E : Elimination d g key p m bs f)
    {row : Row} {bits xs j arm}
    (scope : branchScope key row bits m = .ok s)
    (fields : LocalFields key 0 row.fields) (closed : rowClosed row = true)
    (args : Inst d g [] (row.fields.map (Field.binding key)) xs)
    (fn : Judges d g arm (s.expected key j row m)) :
    Judges d g (apps arm (inputs key p m bs xs bits))
      (apps m (row.result.map (UK2.subst xs.reverse) ++ [.intro key j xs])) := by
  have h : grow key m {} row.fields bits = .ok s := by
    unfold branchScope at scope
    rw [bindOK] at scope
    obtain ⟨_,ok,k⟩ := scope
    simp only at k
    split at k
    · cases k; exact ok
    · contradiction
  have pre : Prefix d g {} [] [] := ⟨rfl,rfl,.nil⟩
  have a := (argumentsGrow E (seen := []) h fields args pre).typed
  rw [List.append_nil,List.reverse_reverse] at a
  have typed := applyList a (s.goal key j row m) (f := arm) (by
    simpa [arrows,Branch.expected,List.foldr_reverse] using fn)
  rw [List.append_nil,branchResult scope closed p j bs xs (by simpa using instLength args)] at typed
  exact typed

#print axioms applyArm
end UK3
