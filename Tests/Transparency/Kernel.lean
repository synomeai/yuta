import Yuta.Kernel.RelationalConversion
import Yuta.Surface.Transparency.OpenTransparency
namespace Yuta.Admission.Many.OpenTransparency
open Yuta.Term Yuta.Metatheory
open Yuta.Typing (Sig Types Declared Formed Maps)
variable {d : Sig} {g : Ctx} {x y a c b : Expr} {m : YutaUsage.Grant}

/- Substitution respects common reducts, including underneath binders.
The context can also be a dependent result type. -/
example {x y : Expr} (eq : Join x y) (c : Expr) :
    Join (Yuta.Term.subst [x] c) (Yuta.Term.subst [y] c) :=
  joinOpen (.refl c) eq

/- A common reduct suffices for equal first-order observations in
every typed closing substitution. No evaluation of source syntax is used. -/
example (h : Declared d) (shut : d.holes = [])
    (jx : Types d g x a) (jy : Types d g y a) (eq : Join x y)
    (w : Formed d (⟨m,a⟩ :: g)) (j : Types d (⟨m,a⟩ :: g) c b)
    (first : firstTy d.fams (firstOrder d.fams) (fun _ => false) b = true)
    {σ : Yuta.Metatheory.Sub} (cl : Maps d σ g []) :
    ∃ z, Shows d.fams z (run σ (Yuta.Term.subst [x] c)) ∧ Shows d.fams z (run σ (Yuta.Term.subst [y] c)) := by
  have wg : Formed d g := by cases w; assumption
  exact allClosings h shut jx jy (conversion h shut wg jx eq) w j first cl
end Yuta.Admission.Many.OpenTransparency
