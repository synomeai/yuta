import YutaCheck.Conversion

/-! The boundary in Guarded: an abstract family applied to neutral indices.
This says nothing about the injectivity of an arbitrary replacement family. -/
namespace YutaAuthority
open YutaCore YutaUsage YutaCheck

def ticket (issuer world key generation : Fin n) : Term n :=
  .app (.app (.app (.var issuer) (.var world)) (.var key)) (.var generation)

theorem neutral (a w k g : Fin n) : Normal (ticket a w k g) := by
  simp [ticket,Normal,lambdaHead]

theorem sameTicket {a w k g b v j h : Fin n} :
    Join (ticket a w k g) (ticket b v j h) ↔
    a = b ∧ w = v ∧ k = j ∧ g = h := by
  constructor
  · rintro ⟨z,p,q⟩
    have eq := (rigid p (neutral a w k g)).trans (rigid q (neutral b v j h)).symm
    simpa [ticket,and_assoc] using eq
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact Path.refl.join

theorem reflectRename (r : Ren n m) (inj : ∀ i j, r i = r j → i = j)
    {a w k g b v j h : Fin n}
    (e : Join (ren r (ticket a w k g)) (ren r (ticket b v j h))) :
    Join (ticket a w k g) (ticket b v j h) := by
  change Join (ticket (r a) (r w) (r k) (r g)) (ticket (r b) (r v) (r j) (r h)) at e
  obtain ⟨u,x,y,z⟩ := sameTicket.mp e
  exact sameTicket.mpr ⟨inj _ _ u,inj _ _ x,inj _ _ y,inj _ _ z⟩

-- Distinct indices need not stay distinct under a non-injective substitution.
def identify : Sub 5 4 := fun i => if i.val = 4 then .var 3 else .var ⟨i.val % 4,by omega⟩
example : ¬ Join (ticket (0 : Fin 5) 1 2 3) (ticket 0 1 2 4) := by
  rw [sameTicket]; decide
example : Join (sub identify (ticket 0 1 2 3)) (sub identify (ticket 0 1 2 4)) :=
  Path.refl.join

end YutaAuthority
