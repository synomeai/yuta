import Yuta.Kernel.UK3.ComputeEnds
import Yuta.Kernel.UK3.Registered
import Yuta.Kernel.UK3.Canonical

-- Strong normalization of every checked term, and consistency.
namespace UK3
open UK2 Expr

-- Every type in the context is itself typed over the older entries.
inductive Formed (d : Env) : Ctx → Prop where
  | nil : Formed d []
  | cons : Formed d g → Judges d g b.ty (.univ l) → Formed d (b::g)

theorem runIdentity (t : Expr) : run (fun i => .var i) t = t := by
  have h := congrFun (runShift 0) t
  simpa [lift_zero] using h

theorem formLoop {d : Env} {fn : Binder → Ctx → E (ForInStep Ctx)}
    (step : ∀ b g r, fn b g = .ok r → (∃ l, Judges d g b.ty (.univ l)) ∧ r = .yield (b::g))
    {bs g out : Ctx} (old : Formed d g) (ok : forIn bs g fn = .ok out) :
    Formed d (bs.reverse ++ g) := by
  induction bs generalizing g with
  | nil => exact old
  | cons b bs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨⟨_,p⟩,rfl⟩ := step b g r x
    simpa using ih (.cons old p) tail

end UK3
