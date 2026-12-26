import research.Right.Kept3

namespace Right.Eta3
open Surface Surface.Reread UK2
open Right.Waiting3.Example (N A z ps nm v c constZ mods)

/- A replay of x = Z lets the inner binder y borrow that fact. The
   alternative below keeps the argument in the scope of its comparison. -/
def inner (s : String) : Syn :=
  .lam {col := 2} [.mk {} none "y" none]
    (.cases {} (nm "y") "" [(.ctor {} "Z" [],nm "Z"),(.ctor {} "S" [],nm s)])
def source : Syn := .lam {} ps (.cases {} (nm "x") ""
  [(.ctor {} "Z" [],inner "S"),(.ctor {} "S" [],.lam {col := 3} [.mk {} none "y" none] (nm "Z"))])
def typeOf := Expr.pi .many reuse N A
def kernel := Expr.lam .many reuse N constZ
def test := sameBody {} "test" source typeOf kernel
def scopedAt (fuel : Nat) (a l r : Expr) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
    if ← equal deep l r then return true
    match ← settle a with
    | .pi _ _ x t =>
      let u ← fresh x
      equal.holds (scopedAt fuel (subst [u] t) (.app l u) (.app r u))
    | _ => return false

def scopedTest (body : Syn) (a t : Expr) : R Unit := do
  let r ← Reread.check deep body a
  unless ← scopedAt deep a t r do throw (.wrong "")

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem observed : Meaning.evalAt mods 40 "M" [] (.call {} (.call {} source [nm "Z"]) [nm "S"]) =
    some (.con "S" []) := by cbv
theorem kernelZ : compute (.app (.app kernel z) (.intro "N" 1 [])) = .ok z := by cbv

theorem privateArgument :
    (match test v c with
     | .error (.open_ t _ _) => some t
     | _ => none) = some (.global (freshName 2)) := by cbv

private theorem allSuccess (f : String → R Bool) (xs : List String) (v : View) (c : Case)
    (h : ∀ k, f k v c = .ok (true,c)) : xs.allM f v c = .ok (true,c) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [List.allM]
    change Except.bind (f k v c) _ = _
    rw [h]
    exact ih

theorem accepted : (enter {} "test" v source [] typeOf kernel [] v c).isOk = true := by
  cbv
  rw [allSuccess]
  · cbv
    rw [allSuccess]
    · cbv
    · intro k; cbv
  · intro k; cbv

theorem scopedRejects : (everywhere 256 (scopedTest source typeOf kernel) v c).isOk = false := by
  cbv
  repeat first
    | (rw [goesOn]; cbv)
    | (rw [allSuccess]; cbv)
  all_goals first | (intro k; simp only [List.lookup_cons]; split <;> cbv) | simp

open Right.Kept3 (etaView etaType etaBody etaTerm before)

theorem scopedAcceptsEta :
    (everywhere 256 (scopedTest etaBody etaType etaTerm) etaView before).isOk = true := by
  cbv
  repeat first
    | (rw [goesOn]; cbv)
    | (rw [allSuccess]; cbv)
  all_goals first | (intro k; simp only [List.lookup_cons]; split <;> cbv) | simp

#print axioms scopedAcceptsEta
#print axioms observed
#print axioms kernelZ
#print axioms privateArgument
#print axioms accepted
#print axioms scopedRejects
end Right.Eta3
