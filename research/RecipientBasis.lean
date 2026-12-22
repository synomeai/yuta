import Std

/-! B4.0. The observation space is already fixed by the recipient.
Arbitrary relations allow partial behavior. No progress is implied. -/
namespace RecipientBasis
variable {X Y : Type}
structure Contract (X Y : Type) where
  env : X → Prop
  guarantee : X → Y → Prop

def Meets (c : Contract X Y) (run : X → Y → Prop) :=
  ∀ x y, run x y → c.env x → c.guarantee x y

-- A particular artifact may satisfy both contracts even if a general
-- replacement policy cannot accept all providers of the proposed contract.
theorem allProviders (old new : Contract X Y) :
    (∀ run, Meets new run → Meets old run) ↔
      ∀ x y, old.env x → (new.env x → new.guarantee x y) → old.guarantee x y := by
  constructor
  · intro h x y ho hn
    apply h (fun a b => a = x ∧ b = y) _ x y ⟨rfl,rfl⟩ ho
    rintro _ _ ⟨rfl,rfl⟩
    exact hn
  · intro h run ok x y actual ho
    exact h x y ho (ok x y actual)

theorem transfer {old new : Contract X Y}
    (assumptions : ∀ x, old.env x → new.env x)
    (results : ∀ x y, old.env x → new.guarantee x y → old.guarantee x y) :
    ∀ run, Meets new run → Meets old run :=
  (allProviders old new).mpr fun x y ho hn => results x y ho (hn (assumptions x ho))

-- The law is textually unchanged, but its environment excludes the failing input.
def original : Contract Bool Bool := ⟨fun _ => True, fun x y => x = y⟩
def restricted : Contract Bool Bool := {original with env := fun x => x = false}
def alwaysFalse : Bool → Bool → Prop := fun _ y => y = false

example : Meets restricted alwaysFalse ∧ ¬ Meets original alwaysFalse := by
  constructor
  · intro x y hy hx
    exact hx.trans hy.symm
  · intro h
    have bad : true = false := h true false rfl trivial
    contradiction

example : Meets restricted Eq ∧ Meets original Eq :=
  ⟨fun _ _ e _ => e, fun _ _ e _ => e⟩
end RecipientBasis
