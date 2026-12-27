import research.ContextExchange.Local
import Yuta.Kernel.Usage.Mode

/-! The allowed maps have structure *before* any observations are compared.
A wire forgets part of a context. Its square must commute strictly.
A budget describes demands a client may make on a transported slot. -/
namespace Yuta.ContextExchange
open YutaUsage
variable {S : Schema}
structure Rules (S : Schema) where
  wire : S.I → S.I → Type

structure World (R : Rules S) extends Model S where
  forget : ∀ {i j}, R.wire i j → X i → X j
  permits : ∀ i, X i → D → Prop

variable {R : Rules S} (A B C : World R)
abbrev Map := Env B.toModel A.X

structure Legal (f : Map A B) : Prop where
  square : ∀ {i j} (w : R.wire i j) x, B.forget w (f i x) = f j (A.forget w x)
  budget : ∀ i x u, B.permits i (f i x) u → A.permits i x u

theorem identity : Legal A A (diag A.toModel) :=
  ⟨fun _ _ => rfl,fun _ _ _ h => h⟩

theorem chain {f : Map A B} {g : Map B C} (p : Legal A B f) (q : Legal B C g) :
    Legal A C (fun i x => g i (f i x)) where
  square := by intro i j w x; rw [q.square,p.square]
  budget := fun i x u h => p.budget i x u (q.budget i (f i x) u h)

def Migrate := ∃ f : Map A B, Legal A B f ∧ Compatible A.toModel B.toModel (diag A.toModel) f

/-- Compare diagrams of clients admitted by the *same* source interface. -/
def Image (q : Answer S A.X) := ∃ e : Map A B, Legal A B e ∧ profile B.toModel e = q

theorem transfer :
    Migrate A B ↔ ∀ (T : World R) q, Image T A q → Image T B q := by
  constructor
  · rintro ⟨f,p,h⟩ T _ ⟨e,k,rfl⟩
    exact ⟨_,chain T A B k p,((local_iff _ _ _ _).mp (reuse _ _ e h)).symm⟩
  · intro h
    obtain ⟨f,p,e⟩ := h A _ ⟨_,identity A,rfl⟩
    exact ⟨f,p,(local_iff _ _ _ _).mpr e.symm⟩

theorem trans (p : Migrate A B) (q : Migrate B C) : Migrate A C := by
  rw [transfer] at *
  exact fun T z h => q T z (p T z h)

theorem unrestricted (p : Migrate A B) : Exchange A.toModel B.toModel := by
  obtain ⟨f,_,h⟩ := p
  exact ⟨f,h⟩

/- The profile presents the quotient faithfully. -/
variable (M : Model S) (V : S.I → Type)
def obsEq : Setoid (Env M V) :=
  ⟨fun x y => profile M x = profile M y,
    ⟨fun _ => rfl,fun h => h.symm,fun p q => p.trans q⟩⟩

def readClass : Quotient (obsEq M V) → Answer S V :=
  Quotient.lift (profile M) (fun _ _ h => h)

theorem faithful {x y : Quotient (obsEq M V)} :
    readClass M V x = readClass M V y ↔ x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact ⟨fun h => Quotient.sound h,congrArg _⟩

end Yuta.ContextExchange
