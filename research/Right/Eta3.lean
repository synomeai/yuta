import research.Right.Kept3

namespace Right.Eta3
open Surface Surface.Reread UK2
open Right.Waiting3.Example (N A z ps nm v c constZ mods)

/- In the old comparison a replay of x = Z let the inner binder y
   borrow that fact. These tests exercise the actual comparison in enter. -/
def inner (s : String) : Syn :=
  .lam {col := 2} [.mk {} none "y" none]
    (.cases {} (nm "y") "" [(.ctor {} "Z" [],nm "Z"),(.ctor {} "S" [],nm s)])
def source : Syn := .lam {} ps (.cases {} (nm "x") ""
  [(.ctor {} "Z" [],inner "S"),(.ctor {} "S" [],.lam {col := 3} [.mk {} none "y" none] (nm "Z"))])
def typeOf := Expr.pi .many reuse N A
def kernel := Expr.lam .many reuse N constZ
def test := sameBody {} "test" source typeOf kernel
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem observed : Meaning.evalAt mods 40 "M" [] (.call {} (.call {} source [nm "Z"]) [nm "S"]) =
    some (.con "S" []) := by cbv
theorem kernelZ : compute (.app (.app kernel z) (.intro "N" 1 [])) = .ok z := by cbv

private theorem allSuccess (f : String → R Bool) (xs : List String) (v : View) (c : Case)
    (h : ∀ k, f k v c = .ok (true,c)) : xs.allM f v c = .ok (true,c) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [List.allM]
    change Except.bind (f k v c) _ = _
    rw [h]
    exact ih

theorem rejected : (enter {} "test" v source [] typeOf kernel [] v c).isOk = false := by
  cbv
  repeat first
    | (rw [goesOn]; cbv)
    | (rw [allSuccess]; cbv)
  all_goals first | (intro k; simp only [List.lookup_cons]; split <;> cbv) | simp

#print axioms observed
#print axioms kernelZ
#print axioms rejected
end Right.Eta3
