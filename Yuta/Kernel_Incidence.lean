import Yuta.Kernel_Minimality

/-! Closure by the tests shared by a family of objects. -/
namespace CompositionOrigin.Incidence
open Yuta.Minimality (required)
open scoped Yuta.Minimality.Facts
variable {X C : Type} (R : X → C → Prop)

def le (x y : X) := R x ≤ R y
def cl (P : X → Prop) (y : X) := required P R ≤ R y
def Closed (P : X → Prop) := cl R P ≤ P
def up (P : X → Prop) (y : X) := ∃ x, P x ∧ le R x y

theorem rows (x y : X) : R x = R y ↔ le R x y ∧ le R y x :=
  ⟨fun e => by unfold le; rw [e]; exact ⟨fun _ => id,fun _ => id⟩,
    fun h => Std.le_antisymm h.1 h.2⟩

theorem unit {P : X → Prop} {x : X} (h : P x) : cl R P x := fun _ k => k x h

theorem closed (P : X → Prop) : Closed R (cl R P) :=
  fun _ h c k => h c (fun _ e => e c k)

theorem column (c : C) : Closed R (fun x => R x c) := fun _ h => h c (fun _ e => e)

theorem principal (x y : X) : cl R (fun z => z = x) y ↔ le R x y :=
  ⟨fun h c k => h c (by rintro _ rfl; exact k),fun h c k => h c (k x rfl)⟩

theorem lower (P : X → Prop) (x : X) : up R P x → cl R P x :=
  fun ⟨y,h,e⟩ c k => e c (k y h)

variable (A B : X → Prop)

theorem cl_mono (h : A ≤ B) : cl R A ≤ cl R B :=
  fun _ a z b => a z fun x hx => b x (h x hx)

theorem cl_le (h : Closed R B) : cl R A ≤ B ↔ A ≤ B :=
  ⟨fun k x a => k x (unit _ a),fun k x a => h x (cl_mono R A B k x a)⟩

theorem closed_iff : Closed R A ↔ cl R A = A :=
  ⟨fun h => Std.le_antisymm h (fun _ => unit _),fun e => fun _ a => e ▸ a⟩

theorem cl_idem : cl R (cl R A) = cl R A := (closed_iff R _).mp (closed _ _)

theorem required_cl : required (cl R A) R = required A R :=
  Std.le_antisymm (fun _ h x k => h x (unit R k)) (fun y h _ k => k y h)

end CompositionOrigin.Incidence
