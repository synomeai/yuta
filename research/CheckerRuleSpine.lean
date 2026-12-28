import Yuta.Kernel.UK3.Spine
import research.CheckerRuleTransport
namespace UK3
open UK2 Expr

variable {d : Env} {g : Ctx}

variable {s : Branch} {seen actual : List Expr}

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
