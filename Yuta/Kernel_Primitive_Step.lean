import Yuta.Kernel_Primitive_Basic
namespace Yuta.Primitive
open Yuta.Term Yuta.Metatheory Yuta.Decision.Total

abbrev Step := Expr → Expr → Prop

def Accelerate (R : Step) : Step :=
  fun x z => R x z ∨ ∃ y, R x y ∧ R y z
def Stops (R : Step) (x : Expr) := ∀ y, ¬ R x y
def Strong (R : Step) (x : Expr) := Acc (fun y x => R x y) x

variable {R : Step} {x y : Expr}

theorem paths : StepsOf (Accelerate R) x y ↔ StepsOf R x y := by
  constructor
  · intro p
    refine p.expand ?_
    rintro _ _ (h | ⟨_,a,b⟩)
    · exact .one h
    · exact .cons a (.one b)
  · exact fun p => p.expand fun h => .one (.inl h)

theorem stops : Stops (Accelerate R) x ↔ Stops R x := by
  constructor
  · exact fun n y r => n y (.inl r)
  · rintro n y (r|⟨z,a,_⟩)
    · exact n y r
    · exact n z a

theorem strong : Strong (Accelerate R) x ↔ Strong R x := by
  unfold Strong
  constructor
  · exact Subrelation.accessible fun r => Or.inl r
  · intro p
    induction p with
    | intro _ _ ih =>
      constructor
      rintro y (r|⟨z,a,b⟩)
      · exact ih y r
      · exact (ih z a).inv (.inl b)

theorem skipJoin :
    (∃ z, StepsOf (Accelerate Red) x z ∧ StepsOf (Accelerate Red) y z) ↔ Join x y := by
  simp only [paths,reds_iff_star,Join]

theorem skipNF :
    (StepsOf (Accelerate Red) x y ∧ Stops (Accelerate Red) y) ↔ Normalizes x y := by
  simp only [paths,reds_iff_star,stops]
  rfl

def wrap (t : Expr) := Expr.app (.lam .many .index (.univ 1) (.var 0)) t
def u := Expr.univ 0

theorem wrapped {d : Yuta.Typing.Sig} {g : Ctx} (j : Yuta.Typing.Types d g x (.univ 1)) :
    Yuta.Typing.Types d g (wrap x) (.univ 1) := by
  have b : Yuta.Typing.Types d (Binder.index (.univ 1)::g) (.var 0) (.univ 1) :=
    by simpa [Binder.index,lift,mapVars] using Yuta.Typing.Derivation.var (d := d) (i := 0) (g := Binder.index (.univ 1)::g) (b := .index (.univ 1)) rfl
  simpa [Yuta.Term.subst,mapVars,wrap] using Yuta.Typing.Derivation.app (x := x) (e := .univ 1) (a := .univ 1) (b := .index) (k := .many)
    (.lam .univ b) (.refl _) (.cons (by simpa [Yuta.Term.subst,mapVars] using j) .nil)

theorem unwrapped (x : Expr) : Red (wrap x) x := by
  have h : Red (wrap x) (Yuta.Term.subst [x] (.var 0)) := .beta
  simpa [Yuta.Term.subst,mapVars,lift_zero] using h

theorem distinct :
    Yuta.Typing.Types {} [] (wrap (wrap u)) (.univ 1) ∧
    Accelerate Red (wrap (wrap u)) u ∧ ¬ Red (wrap (wrap u)) u := by
  refine ⟨wrapped (wrapped .univ),.inr ⟨_,unwrapped _,unwrapped _⟩,?_⟩
  intro h
  have one (z : Expr) (p : Red (wrap (wrap u)) z) : z ≠ u := by
    unfold wrap at p
    cases p with
    | beta => simp [Yuta.Term.subst,mapVars,lift_zero,u]
    | appL | appR => intro e; cases e
  exact one _ h rfl

/-- Identical variable judgments, including every conversion test, cannot
recover the syntax of a non-normal assumption, even in formed contexts. -/
theorem aliases (d : Yuta.Typing.Sig) (ok : Yuta.Typing.Tidy d) :
    let g : Ctx := [.index u]
    let h : Ctx := [.index (wrap u)]
    Yuta.Typing.Formed d g ∧ Yuta.Typing.Formed d h ∧ g ≠ h ∧
    ∀ t A, Yuta.Typing.Types d g t A ↔ Yuta.Typing.Types d h t A := by
  intro g h
  refine ⟨.cons .nil (l := 1) .univ,.cons .nil (l := 1) (wrapped .univ),(show g ≠ h from by unfold g h; intro e; cases e),?_⟩
  have eq := (unwrapped u).par.join
  exact fun _ _ => ⟨(Yuta.Typing.Retypes.refl.cons eq.symm).typed ok,
    (Yuta.Typing.Retypes.refl.cons eq).typed ok⟩
end Yuta.Primitive
