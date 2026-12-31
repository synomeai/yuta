import Yuta.Kernel.Scope
import research.EnvironmentJudgment

namespace Yuta.Metatheory
open Yuta.Term

theorem instLength {d g seen bs xs} (ok : Inst d g seen bs xs) : xs.length = bs.length := by
  induction bs generalizing seen xs with
  | nil => cases ok; rfl
  | cons b bs ih =>
    cases ok with
    | cons _ tail => exact congrArg Nat.succ (ih tail)

-- The constructor telescope and branch checks now discharge every
-- structural premise of resultType for an actual iota argument list.
theorem declaredBranch {d out : Env} {key : String} {f : Family} {row : Row}
    {j : Nat} {bits : List Bool} {m : Expr} {s : Branch} {xs : List Expr} {g : Ctx}
    (transparent : Bool)
    (decl : (if transparent then declareData d key f else declare d key f) = .ok out)
    (tag : f.rows[j]? = some row)
    (ok : branchScope key row bits m = .ok s)
    (args : Inst out g [] (row.fields.map (Field.binding key)) xs)
    (p : Routes) (bs : List Expr) :
    Yuta.Term.subst (inputs key p m bs xs bits).reverse (s.goal key j row m) =
      apps m (row.result.map (Yuta.Term.subst xs.reverse) ++ [.intro key j xs]) :=
  branchResult ok (declaredRows transparent decl (List.mem_of_getElem? tag)) p j bs xs
    (by simpa using instLength args)

theorem canonicalTarget {d key ix t} (v : Canonical d key ix t) :
    Request.check ⟨[],.fam key (ix.map (expanded d))⟩ {d with globals := []}
      (.intro key v.tag.val v.args) = .ok () := by
  rw [← v.form]
  have h := v.result.checked
  simp only [expanded,expand] at h
  exact h

theorem canonicalOrigin {d key ix t} (v : Canonical d key ix t) :
    Star (expanded d t) (.intro key v.tag.val v.args) := by
  rw [← v.form]
  exact v.result.reached

#print axioms declaredBranch
#print axioms canonicalOrigin
#print axioms canonicalTarget
end Yuta.Metatheory

namespace Yuta.Metatheory
open Yuta.Term
-- Composition of dependent argument lists keeps the older prefix in
-- newest-first order, even when the second group mentions the first.
theorem instAppend {d g seen bs xs cs ys}
    (a : Inst d g seen bs xs) (b : Inst d g (xs.reverse ++ seen) cs ys) :
    Inst d g seen (bs ++ cs) (xs ++ ys) := by
  induction bs generalizing seen xs with
  | nil => cases a; exact b
  | cons _ _ ih =>
    cases a with
    | cons first tail =>
      apply Inst.cons first
      apply ih tail
      simpa [List.reverse_cons] using b

-- The batch proof keeps each typing derivation and the actual sum.
inductive Joint (d : Env) (g : Ctx) (limit : Nat) : Uses → List Part → Uses → Prop where
  | nil : Joint d g limit u [] u
  | cons : Judges d g p.term p.expected →
      Request.measureAt limit ⟨g,p.expected⟩ d p.term true = .ok next →
      Joint d g limit (fun i => u i + next i) ps v → Joint d g limit u (p::ps) v

theorem measured {d g limit u ps v}
    (ok : measureParts limit d g true u ps = .ok v) : Joint d g limit u ps v := by
  induction ps generalizing u with
  | nil => simp [measureParts] at ok; subst v; exact .nil
  | cons p ps ih =>
    rw [measureParts,bindOK] at ok
    obtain ⟨next,form,rest⟩ := ok
    refine .cons ?_ form (ih rest)
    simp only [Request.measureAt,bindOK,pureOK] at form
    obtain ⟨_,_,_,r,_,eq,_⟩ := form
    exact convert (sound d limit r) eq

theorem batchSound {d g limit ps v} (ok : batchAt limit d g ps true = .ok v) :
    Joint d g limit (fun _ => 0) ps v.val ∧
    ∀ i : Fin (resources d g).length, YutaUsage.Fits ((resources d g).get i).mode (v.val i.val) := by
  refine ⟨?_,v.property⟩
  unfold batchAt at ok
  split at ok
  · contradiction
  · rw [bindOK] at ok
    obtain ⟨_,h,ok⟩ := ok
    dsimp only at ok
    split at ok
    · cases ok; exact measured h
    · contradiction

#print axioms instAppend
#print axioms batchSound
end Yuta.Metatheory
