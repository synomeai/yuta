import research.K6Sigma

namespace Research.K6.Capability
open Ownership Native Linked

-- In the whole-cell model, a value can be duplicated only if its exclusive
-- footprint can be composed with itself. This includes captured ghost rights.
def CanDouble (r : Rights) := ∃ out, Join r r out

theorem double_iff (r : Rights) : CanDouble r ↔ r = noneHeld := by
  constructor
  · rintro ⟨_,j⟩
    funext i
    rcases j i with h|h <;> exact h.1
  · rintro rfl
    exact ⟨noneHeld,fun _ => .inl ⟨rfl,rfl⟩⟩

structure Carrier where
  key : Nat
  repr : Type
  owns : repr → Rights

def Share (a : Carrier) := ∀ x, CanDouble (a.owns x)

-- Both the family of the type and the requested capability are public.
structure Interface where
  key : Nat
  copy : Bool

structure Implements (spec : Interface) (a : Carrier) : Prop where
  identity : a.key = spec.key
  proof : spec.copy = true → Share a

theorem exchange {i : Interface} {a b : Carrier} (left : Implements i a)
    (right : Implements i b) (needed : i.copy = true) : Share a ∧ Share b :=
  ⟨left.proof needed,right.proof needed⟩

def plain (k : Nat) : Carrier := ⟨k,Handle,fun _ => noneHeld⟩
def exclusive (k : Nat) : Carrier := ⟨k,Handle,fun h => ticket h.addr h.gen⟩

theorem noTicket (p g) : ¬ CanDouble (ticket p g) := by
  intro dup
  have eq := congrFun ((double_iff _).mp dup) p
  simp [ticket,put,noneHeld] at eq

theorem sameRepr (k : Nat) : Implements ⟨k,true⟩ (plain k) ∧
    ¬ Implements ⟨k,true⟩ (exclusive k) := by
  refine ⟨⟨rfl,fun _ _ => (double_iff _).mpr rfl⟩,?_⟩
  intro imp
  exact noTicket 0 0 (imp.proof rfl ⟨0,0⟩)

variable {A : Type} {B : A → Type}

def Footprint (f : A → Rights) (g : ∀ x, B x → Rights) (p : Pair B) (out : Rights) :=
  split (fun _ => Prop) (fun x y => Join (f x) (g x y) out) p

-- A pair must first be constructible. Overlapping footprints are not legal.
theorem pairShare {f : A → Rights} {g : ∀ x, B x → Rights} {x : A} {y : B x}
    {out : Rights} (j : Footprint f g (.pack x y) out) :
    CanDouble out ↔ CanDouble (f x) ∧ CanDouble (g x y) := by
  change Join (f x) (g x y) out at j
  simp only [double_iff]
  constructor
  · rintro rfl
    constructor <;> funext i <;> rcases j i with h|h <;> first | exact h.1 | exact h.2
  · rintro ⟨l,r⟩
    rw [l,r] at j
    funext i
    rcases j i with h|h <;> exact h.2.symm

theorem ownedLinear {d : Packet 2} {p n : Nat} (buf : Buffer.Owned d p n)
    {out : Rights} (j : Footprint (B := Buffer.Owned d p) (fun _ => noneHeld)
      (fun _ _ => ticket p (d.slots 0).gen) (.pack n buf) out) : ¬ CanDouble out :=
  fun dup => noTicket _ _ ((pairShare j).mp dup).2

-- A conversion needs an explicit preservation law. Repr equality alone fails.
theorem transport {a b : Carrier} (move : a.repr → b.repr)
    (preserves : ∀ x, b.owns (move x) = a.owns x) (x : a.repr) :
    CanDouble (b.owns (move x)) ↔ CanDouble (a.owns x) := by rw [preserves]

end Research.K6.Capability
