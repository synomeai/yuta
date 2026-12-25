import research.B64Compose.Shape

namespace B64Compose
open YutaCore YutaUsage B64Derive

variable {m n : Nat}

-- A schedule lists original positions, not payload values.
def mass (xs : List (Fin m)) (w : Fin m → Nat) := (xs.map w).sum

theorem massPerm {xs ys : List (Fin m)} (p : xs.Perm ys) (w : Fin m → Nat) :
    mass xs w = mass ys w := by
  unfold mass
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ l r => exact l.trans r

theorem indicator (xs : List (Fin m)) (i : Fin m) :
    mass xs (fun j => if j = i then 1 else 0) = xs.count i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold mass at *
    by_cases e : x = i <;> simp [e,ih,Nat.add_comm]

theorem routingIff (xs : List (Fin m)) :
    (∀ w, mass xs w = mass (List.finRange m) w) ↔ xs.Perm (List.finRange m) := by
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro i
    rw [← indicator,← indicator]
    exact h _
  · exact massPerm

-- Independent ports can have different types, shapes and chain lengths.
theorem batch {Γ : Ctx n} {g h} (base : Ambient Γ g h)
    (A B : Fin m → Term n) (jobs : ∀ i, Chain Γ (A i) (B i))
    (x : Fin m → Full) (v : Fin m → YutaRun.Value) (w : Fin m → Stock)
    (output : Fin m → Shape) (inputs : ∀ i, Packet (x i) (v i) (w i))
    (ready : ∀ i, predict (g.map shape) (jobs i) (shape (x i)) = some (output i))
    (xs : List (Fin m)) (ports : xs.Perm (List.finRange m)) :
    ∃ z : Fin m → YutaRun.Value,
      (∀ i, ∃ y, shape y = output i ∧ Packet y (z i) (w i) ∧
        ∃ k, ∀ k' ≥ k, Chain.drive k' h (jobs i) (v i) = .ok (z i)) ∧
      ∀ μ a, (∀ i, Own μ (z i) (a i)) →
        mass xs a = mass (List.finRange m) (fun i => w i μ) := by
  have each (i : Fin m) : ∃ z, ∃ y, shape y = output i ∧ Packet y z (w i) ∧
      ∃ k, ∀ k' ≥ k, Chain.drive k' h (jobs i) (v i) = .ok z := by
    obtain ⟨y,z,hs,hp,he⟩ := predicted base (inputs i) (ready i)
    exact ⟨z,y,hs,hp,he⟩
  refine ⟨fun i => Classical.choose (each i), fun i => Classical.choose_spec (each i),?_⟩
  intro μ a observed
  have eq : a = fun i => w i μ := by
    funext i
    obtain ⟨_,_,hp,_⟩ := Classical.choose_spec (each i)
    exact (observed i).unique (hp.own μ)
  rw [eq]
  exact massPerm ports _

end B64Compose
