import K2.Context

namespace Yuta.K2

-- Raw computation for conversion. No typing or operational permission follows.
inductive Step : {n : Nat} → Term n → Term n → Prop where
  | beta : Step (.app (.lam k b A t) x) (inst t x)
  | domainPi : Step A A' → Step (.pi k b A t) (.pi k b A' t)
  | bodyPi : Step t t' → Step (.pi k b A t) (.pi k b A t')
  | domainLam : Step A A' → Step (.lam k b A t) (.lam k b A' t)
  | bodyLam : Step t t' → Step (.lam k b A t) (.lam k b A t')
  | fn : Step f f' → Step (.app f x) (.app f' x)
  | arg : Step x x' → Step (.app f x) (.app f x')

theorem Step.subst {n m : Nat} {a b : Term n} (s : Step a b) (σ : Sub n m) :
    Step (sub σ a) (sub σ b) := by
  induction s generalizing m with
  | beta => rw [sub_inst]; exact .beta
  | domainPi _ ih => exact .domainPi (ih σ)
  | bodyPi _ ih => exact .bodyPi (ih (under σ))
  | domainLam _ ih => exact .domainLam (ih σ)
  | bodyLam _ ih => exact .bodyLam (ih (under σ))
  | fn _ ih => exact .fn (ih σ)
  | arg _ ih => exact .arg (ih σ)

end Yuta.K2
