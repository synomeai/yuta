import research.PrinciplesPrimitiveBasic
namespace Yuta.Primitive
open UK2 UK3 M1.Total

abbrev Step := Expr → Expr → Prop

inductive Path (R : Step) : Step where
  | nil : Path R x x
  | more : R x y → Path R y z → Path R x z

def Accelerate (R : Step) : Step :=
  fun x z => R x z ∨ ∃ y, R x y ∧ R y z
def Stops (R : Step) (x : Expr) := ∀ y, ¬ R x y
def Strong (R : Step) (x : Expr) := Acc (fun y x => R x y) x

variable {R : Step} {x y : Expr}

theorem paths : Path (Accelerate R) x y ↔ Path R x y := by
  constructor
  · intro p
    induction p with
    | nil => exact .nil
    | more r _ ih =>
      rcases r with h | ⟨_,a,b⟩
      · exact .more h ih
      · exact .more a (.more b ih)
  · intro p
    induction p with
    | nil => exact .nil
    | more r _ ih => exact .more (.inl r) ih

theorem stops : Stops (Accelerate R) x ↔ Stops R x := by
  constructor
  · exact fun n y r => n y (.inl r)
  · rintro n y (r|⟨z,a,_⟩)
    · exact n y r
    · exact n z a

theorem strong : Strong (Accelerate R) x ↔ Strong R x := by
  unfold Strong
  constructor
  · intro p
    induction p with
    | intro _ _ ih => exact .intro _ fun _ r => ih _ (.inl r)
  · intro p
    induction p with
    | intro _ _ ih =>
      constructor
      rintro y (r|⟨z,a,b⟩)
      · exact ih y r
      · exact (ih z a).inv (.inl b)

theorem basePath : Path Red x y ↔ Star x y := by
  constructor
  · intro p
    induction p with
    | nil => exact .refl
    | more h _ ih => exact .cons h.par ih
  · intro p
    replace p := p.reds
    induction p with
    | refl => exact .nil
    | cons h _ ih => exact .more h ih

theorem skipJoin :
    (∃ z, Path (Accelerate Red) x z ∧ Path (Accelerate Red) y z) ↔ Join x y := by
  simp only [paths,basePath,Join]

theorem skipNF :
    (Path (Accelerate Red) x y ∧ Stops (Accelerate Red) y) ↔ Normalizes x y := by
  rw [paths,basePath,stops]
  rfl

def wrap (t : Expr) := Expr.app (.lam .many .index (.univ 1) (.var 0)) t
def u := Expr.univ 0

theorem wrapped {d : Param.Sig} {g : Ctx} (j : Param.Types d g x (.univ 1)) :
    Param.Types d g (wrap x) (.univ 1) := by
  have b : Param.Types d (Binder.index (.univ 1)::g) (.var 0) (.univ 1) :=
    by simpa [Binder.index,lift,mapVars] using Param.Types.var (d := d) (i := 0) (g := Binder.index (.univ 1)::g) (b := .index (.univ 1)) rfl
  simpa [UK2.subst,mapVars,wrap] using Param.Types.app (x := x) (e := .univ 1) (a := .univ 1) (b := .index) (k := .many)
    (.lam .univ b) (.refl _) (.cons (by simpa [UK2.subst,mapVars] using j) .nil)

theorem unwrapped (x : Expr) : Red (wrap x) x := by
  have h : Red (wrap x) (UK2.subst [x] (.var 0)) := .beta
  simpa [UK2.subst,mapVars,lift_zero] using h

theorem distinct :
    Param.Types {} [] (wrap (wrap u)) (.univ 1) ∧
    Accelerate Red (wrap (wrap u)) u ∧ ¬ Red (wrap (wrap u)) u := by
  refine ⟨wrapped (wrapped .univ),.inr ⟨_,unwrapped _,unwrapped _⟩,?_⟩
  intro h
  have one (z : Expr) (p : Red (wrap (wrap u)) z) : z ≠ u := by
    unfold wrap at p
    cases p with
    | beta => simp [UK2.subst,mapVars,lift_zero,u]
    | appL | appR => intro e; cases e
  exact one _ h rfl

/-- Identical variable judgments, including every conversion test, cannot
recover the syntax of a non-normal assumption, even in formed contexts. -/
theorem aliases (d : Param.Sig) (ok : Param.Tidy d) :
    let g : Ctx := [.index u]
    let h : Ctx := [.index (wrap u)]
    Param.Formed d g ∧ Param.Formed d h ∧ g ≠ h ∧
    ∀ t A, Param.Types d g t A ↔ Param.Types d h t A := by
  intro g h
  refine ⟨.cons .nil (l := 1) .univ,.cons .nil (l := 1) (wrapped .univ),(show g ≠ h from by unfold g h; intro e; cases e),?_⟩
  have eq := (Reds.one (unwrapped u)).star.join
  have both (a b : Expr) (j : Join b a) : Includes [.index a] [.index b] := by
    rintro (_|i) c e
    · cases e; exact ⟨_,rfl,j⟩
    · simp at e
  exact fun t A => ⟨(all_iff ok).mpr (both _ _ eq) t A,
    (all_iff ok).mpr (both _ _ eq.symm) t A⟩
end Yuta.Primitive
