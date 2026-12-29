import Yuta.Surface.WasmMemory.Progress

namespace Surface.Wasm.Memory
variable {s t : Heap} {p q i n k gen v : Nat} {xs : List Nat}

theorem slot_range (h : Good s) (w : s.width p = n) (lt : i < n) :
    addr p i = p + 8*i ∧ s.start ≤ addr p i ∧ addr p i + 8 ≤ s.top := by
  have pos : 0 < s.width p := by omega
  obtain ⟨b,c,_⟩ := h.fit p pos
  have := h.table
  rw [addr,Nat.mod_eq_of_lt (h.range pos).2]
  omega

theorem load_range (h : Good s) (e : load s p i gen = .ok t v) :
    t = s ∧ s.start ≤ addr p i ∧ addr p i + 8 ≤ s.top := by
  unfold load at e
  dsimp only at e
  split at e
  · contradiction
  next b =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at b
    split at e
    · contradiction
    split at e
    · contradiction
    cases e
    exact ⟨rfl,(slot_range h rfl (Nat.lt_of_not_ge b.2)).2⟩

theorem stores_at (m : Nat → Word) (p i : Nat) (e : xs[k]? = some v) :
    stores m p i xs (addr p (i+k)) = word v := by
  induction xs generalizing m i k with
  | nil => simp at e
  | cons x xs ih =>
    cases k with
    | zero =>
      simp at e
      subst x
      rw [Nat.add_zero,stores,stores_off,put_at]
      unfold addr
      omega
    | succ k =>
      rw [stores,show i + k.succ = i+1+k by omega]
      exact ih _ _ e

-- Only the link changes, including on the unconditional resume path.
theorem park_local (h : Good s) (e : park s p n = .ok t v) :
    Good t ∧ UnchangedOff s t p 1 ∧ t.mem p = word (s.head n) := by
  unfold park at e
  split at e
  · contradiction
  next r =>
    split at e
    · contradiction
    next b =>
      simp [valid] at b
      split at e
      · contradiction
      next o =>
        split at e
        · contradiction
        next f =>
          cases e
          have own : Owned s p n := ⟨⟨Nat.pos_of_ne_zero b.1,b.2.1,f⟩,by simpa using o⟩
          have a := h.address (p := p) (by rw [b.2.1]; exact Nat.pos_of_ne_zero b.1)
          refine ⟨(park_good h own (by simpa using r)).2,?_,?_⟩
          · intro q d
            apply put_ne
            rw [a]
            omega
          · simp [push,a]

theorem park_payload (h : Good s) (e : park s p n = .ok t v) (pos : 0 < i) :
    t.mem (addr p i) = s.mem (addr p i) := by
  have l := (park_local h e).2.1
  unfold park at e
  split at e
  · contradiction
  split at e
  · contradiction
  next b =>
    simp [valid] at b
    apply l
    rw [addr,Nat.mod_eq_of_lt (h.range (p := p) (by rw [b.2.1]; exact Nat.pos_of_ne_zero b.1)).2]
    omega

theorem made_preserves (h : Good s) (a : Made s xs (.ok t p))
    (live : Live s q k) (lt : i < k) : t.mem (addr q i) = s.mem (addr q i) := by
  obtain ⟨fresh,off,_⟩ := a
  have sep := fresh.2.2.1 q k live
  apply off
  rw [(slot_range h live.2.1 lt).1]
  unfold Apart at sep
  omega

theorem outside_live (h : Good s) (o : s.outside q = true) : Live s q (s.width q) := by
  refine ⟨h.borrowed q o,rfl,fun d => ?_⟩
  have := (h.listed _ _ d).2.2.2
  simp_all

theorem made_table (a : Made s xs (.ok t p)) (lt : q < s.base) :
    t.mem q = s.mem q := by
  obtain ⟨⟨good,own,_,_⟩,off,_,base,_⟩ := a
  have fit := good.fit p (by rw [own.1.2.1]; exact own.1.1)
  apply off
  left
  rw [base] at fit
  exact Nat.lt_of_lt_of_le lt fit.1

end Surface.Wasm.Memory
