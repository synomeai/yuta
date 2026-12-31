import Yuta.Surface.Projection

namespace Tests.Projection
open Surface Yuta.Term Yuta.Metatheory Expr

private def N := fam "N" []
private def zero := intro "N" 0 []
private def suc (x : Expr) := intro "N" 1 [x]
private def base : Option Surface.Kernel :=
  (default : Surface.Kernel).push (.data "N" true false
    ⟨[],[⟨[],[]⟩,⟨[.child (.pass .reuse) []],[]⟩]⟩ none)

private def probe (t : Expr) (x expected : Expr) : Option (List Nat × Bool) := do
  let d ← base
  let d ← d.push (.const "x" ⟨.pass .reuse,N⟩ none)
  let d ← d.push (.const "indirect" ⟨.pass .reuse,N⟩ (some (.global "x")))
  let d ← d.push (.const "unused" ⟨.pass .reuse,N⟩ none)
  let z ← d.project? t N
  let p := z.instantiate (fun i => if i == 1 then d.entry x else d.entry zero)
  return (z.positions,(← (computeAt 128 p.1).toOption) == d.entry expected)

private def branch (arg : Expr) :=
  elim "N" [[],[false]] (lam .many .index N N)
    [.global "indirect",lam .once (.pass .reuse) N (.var 0)] arg

-- The only occurrence is via another definition in one branch.
#guard probe (branch zero) zero zero == some ([1],true)
#guard probe (branch zero) (suc zero) (suc zero) == some ([1],true)
-- This branch ignores the same dependency. Structural support can be conservative.
#guard probe (branch (suc zero)) (suc zero) zero == some ([1],true)

-- Follow the recursive result through two successors to the hidden base case.
private def recurse := elim "N" [[],[true]] (lam .many .index N N)
  [.global "indirect",lam .once (.pass .reuse) N (lam .once (.pass .reuse) N (.var 0))]
  (suc (suc zero))

#guard probe recurse zero zero == some ([1],true)
#guard probe recurse (suc zero) (suc zero) == some ([1],true)

private def poly : Option (List Nat × Expr × Expr) := do
  let d ← (default : Surface.Kernel).push (.const "A" ⟨.index,.univ 0⟩ none)
  let d ← d.push (.const "x" ⟨.pass .reuse,.global "A"⟩ none)
  let d ← d.push (.const "unused" ⟨.index,.univ 0⟩ none)
  let z ← d.project? (.lam .many .index (.univ 0) (.global "x"))
    (.pi .many .index (.univ 0) (.global "A"))
  return (z.positions,z.instantiate (fun i => .var (i+3)))

-- The type parameter must not capture the open images of x and A.
#guard poly == some ([1,2],lam .many .index (.univ 0) (.var 5),
  pi .many .index (.univ 0) (.var 6))

private def frame (m : YutaUsage.Mode) : Ctx := [⟨m,.univ 0⟩]

-- Even identity on indices can lose the evidence needed for duplication.
example (d : Yuta.Typing.Sig) :
    Yuta.Typing.Maps d Expr.var (frame .copied) (frame (.pass .linear)) ∧
    ¬ Yuta.Admission.Images d Expr.var (Yuta.Admission.marks (frame .copied))
      (Yuta.Admission.marks (frame (.pass .linear))) := by
  constructor
  · intro i b e
    cases i with
    | zero =>
      simp [frame] at e
      subst b
      rw [idRun]
      exact Yuta.Typing.Derivation.var (g := frame (.pass .linear)) (i := 0) (b := ⟨.pass .linear,.univ 0⟩) rfl
    | succ i => simp [frame] at e
  · intro h
    obtain ⟨n,p,c⟩ := h 0 rfl
    rw [Yuta.Typing.starVar p,Yuta.Admission.copies] at c
    contradiction

end Tests.Projection
