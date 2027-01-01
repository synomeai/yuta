import Yuta.Kernel_Checking

/-! Only the syntax layer is available here. In particular neither the
normalization theorem for typed terms nor a default conversion procedure
is needed to state and prove the following checks. -/
namespace Tests.RuleDescent
open Yuta.Term Yuta.Typing Yuta.Metatheory

variable {ρ : Resolution} {d : Sig} {g : Ctx}
  (sn : ∀ {a}, HasSort (TypesWith ρ d g) a → SN a)
  (unique : ∀ {x a b}, TypesWith ρ d g x a → TypesWith ρ d g x b → Join a b)

/-- A checked prefix need not be walked again. Its actual arguments,
in reverse order, are still available to the dependent suffix. -/
theorem resume [Conversion] {seen bs xs cs ys} (front : InstsWith ρ d g seen bs xs)
    (tel : TelescopeFor (TypesWith ρ d g) (xs.reverse ++ seen) cs)
    (answers : Each (AnswerFor (TypesWith ρ d g)) ys) :
    @decide _ (args sn unique _ _ tel _ answers) = true ↔
      Derivation ρ (.args d g seen (bs ++ cs) (xs ++ ys)) := by
  letI := args sn unique _ _ tel _ answers
  rw [decide_eq_true_iff]
  exact (and_iff_right front).symm.trans (InstsWith.append_iff (instLength front)).symm

/-- Different representatives and comparison strategies cannot change
the decision. No equality of the inferred syntax is required. -/
theorem compare {x a} (u : HasSort (TypesWith ρ d g) a)
    (r s : AnswerFor (TypesWith ρ d g) x) (c c' : Conversion) :
    @AnswerFor.against d g ρ sn unique c x a u r =
    @AnswerFor.against d g ρ sn unique c' x a u s := Subsingleton.elim _ _

end Tests.RuleDescent
