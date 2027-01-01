import Yuta.Surface_WasmMemory_Invariant

namespace Surface.Wasm.Memory
variable {s t : Heap} {p q n k v gen j : Nat} {xs ws : List Nat} {g : Grow}

@[simp] theorem put_at {α} (f : Nat → α) (p : Nat) (x : α) : put f p x p = x := by simp [put]
theorem put_ne {α} {p q : Nat} (h : q ≠ p) (f : Nat → α) (x : α) :
    put f p x q = f q := by simp [put,h]

theorem Good.small (h : Good s) : s.top ≤ limit := by
  have := h.room
  have := h.bound
  unfold page at *
  unfold limit
  omega

theorem Good.range (h : Good s) (a : 0 < s.width p) : 0 < p ∧ p < limit := by
  have := h.start
  have := h.table
  have := h.small
  have := h.fit p a
  omega

theorem Good.address (h : Good s) (a : 0 < s.width p) : addr p 0 = p := by
  simp [addr, Nat.mod_eq_of_lt (h.range a).2]

theorem Good.valid (h : Good s) (a : 0 < n) (w : s.width p = n) : valid s p n = true := by
  subst n
  obtain ⟨b,c,d⟩ := h.fit p a
  exact decide_eq_true ⟨a,rfl,b,c,Nat.le_trans c h.room,Nat.le_trans c h.small,d⟩

theorem Good.headSmall (h : Good s) (n : Nat) : s.head n < modulus := by
  have l := h.links n
  cases e : s.free n with
  | nil => rw [e] at l; change s.head n = 0 at l; rw [l]; decide
  | cons p ps =>
    rw [e] at l
    obtain ⟨_,a,w,_⟩ := h.listed n p (by simp [e])
    rw [(show s.head n = p from l.1)]
    have := (h.range (p := p) (w.symm ▸ a : 0 < s.width p)).2
    unfold limit at this
    unfold modulus
    omega

theorem Links.agree {m m' : Nat → Word} {l : List Nat} {b : Nat}
    (h : Links m b l) (eq : ∀ p ∈ l, m' (addr p 0) = m (addr p 0)) : Links m' b l := by
  induction l generalizing b with
  | nil => exact h
  | cons p ps ih =>
    simp only [Links] at *
    rw [eq p (by simp)]
    exact ⟨h.1,ih h.2 (fun q a => eq q (by simp [a]))⟩

theorem Good.disjoint_free (h : Good s) (a : Live s p n) (b : q ∈ s.free k) :
    Apart p n q k := by
  obtain ⟨_,pos,w,_⟩ := h.listed k q b
  obtain ⟨d,u,f⟩ := a
  have ne : p ≠ q := by
    rintro rfl
    exact f (by rwa [← u,w])
  rw [← u,← w]
  exact h.separate p q (by omega) (by omega) ne

theorem Good.off (h : Good s) (a : Live s p n) (b : q ∈ s.free k) :
    q < p ∨ p + 8*n ≤ q := by
  have pos := (h.listed k q b).2.1
  have sep := h.disjoint_free a b
  unfold Apart at sep
  omega

theorem park_good (h : Good s) (a : Owned s p n) (r : n ∈ s.sizes) :
    park s p n = .ok (push s p n) p ∧ Good (push s p n) := by
  obtain ⟨⟨pos,w,f⟩,o⟩ := a
  constructor
  · simp [park,r,h.valid pos w,o,f]
  have eq : ∀ k q, q ∈ s.free k → (push s p n).mem (addr q 0) = s.mem (addr q 0) := by
    intro k q b
    obtain ⟨_,d,u,_⟩ := h.listed k q b
    have := h.off ⟨pos,w,f⟩ b
    apply put_ne
    rw [h.address (p := q) (by omega),h.address (p := p) (by omega)]
    omega
  refine {h with listed := ?_, unique := ?_, links := ?_}
  · intro k q b
    change q ∈ put s.free n (p :: s.free n) k at b
    by_cases e : k = n
    · subst k
      rw [put_at,List.mem_cons] at b
      rcases b with rfl | b
      · exact ⟨r,pos,w,o⟩
      · exact h.listed _ _ b
    · rw [put_ne e] at b
      exact h.listed _ _ b
  · intro k
    simp only [push,put]
    split
    · exact List.nodup_cons.mpr ⟨f,h.unique n⟩
    · exact h.unique k
  · intro k
    have old := (h.links k).agree (eq k)
    by_cases e : k = n
    · subst k
      simp only [push,put_at,Links,word,Nat.mod_eq_of_lt (h.headSmall n)]
      simp only [push,word,Nat.mod_eq_of_lt (h.headSmall n)] at old
      exact ⟨trivial,old⟩
    · simp only [push,put_ne e]
      exact old

theorem stores_off (m : Nat → Word) (p i q : Nat) (xs : List Nat)
    (b : q < addr p i ∨ addr p i + 8*xs.length ≤ q) :
    stores m p i xs q = m q := by
  induction xs generalizing m i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,addr] at b
    rw [stores,ih,put_ne]
    · unfold addr; omega
    · unfold addr; omega

theorem write_local (h : Good s) (e : write s p gen xs = .ok t v) :
    Good t ∧ UnchangedOff s t p xs.length := by
  unfold write at e
  split at e
  · contradiction
  next b =>
    simp [valid] at b
    split at e
    · contradiction
    next f =>
      split at e
      · contradiction
      split at e
      · contradiction
      cases e
      have a : Live s p xs.length := ⟨List.length_pos_iff.mpr b.1,b.2.1,f⟩
      have u : ∀ q, q < p ∨ p + 8*xs.length ≤ q → stores s.mem p 0 xs q = s.mem q := by
        intro q d
        apply stores_off
        rwa [h.address (p := p) (by rw [a.2.1]; exact a.1)]
      refine ⟨{h with links := ?_},u⟩
      intro k
      apply (h.links k).agree
      intro q d
      obtain ⟨_,pos,w,_⟩ := h.listed k q d
      rw [h.address (p := q) (by omega)]
      exact u q (h.off a d)

theorem load_inv {i : Nat} (e : load s p i gen = .ok t v) :
    t = s ∧ gen = s.epoch p ∧ v = (s.mem (addr p i)).val ∧ i < s.width p := by
  unfold load at e
  dsimp only at e
  split at e
  · contradiction
  next b =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at b
    split at e <;> try contradiction
    split at e <;> try contradiction
    cases e
    exact ⟨rfl,by simp_all,rfl,Nat.lt_of_not_ge b.2⟩

theorem tag_inv (e : tag s p gen ws = .ok t j) :
    j = (if p < s.start then p else (s.mem (addr p 0)).val) ∧
    (s.start ≤ p → gen = s.epoch p) ∧
    ((t = s ∧ (p < s.entry ∨ tagWidth ws j = none)) ∨
      (s.entry ≤ p ∧ ∃ n q, tagWidth ws j = some n ∧ park s p n = .ok t q)) := by
  unfold tag at e
  split at e
  · next u v read =>
    split at e
    · next _ q rel =>
      cases e
      refine ⟨?_,?_,?_⟩
      · split at read
        · next lt => cases read; exact (ite_eq_left lt).symm
        · next ge => rw [ite_eq_right ge]; exact (load_inv read).2.2.1
      · intro ge
        rw [ite_eq_right (Nat.not_lt_of_ge ge)] at read
        exact (load_inv read).2.1
      · unfold reclaim at rel
        split at rel
        · cases rel; exact .inl ⟨rfl,.inl (by assumption)⟩
        next ge =>
          split at rel
          · exact .inr ⟨Nat.le_of_not_lt ge,_,_,by assumption,rel⟩
          · cases rel; exact .inl ⟨rfl,.inr (by assumption)⟩
    · next bad => exact False.elim (bad _ _ e)
  · next bad => exact False.elim (bad _ _ e)

theorem tag_old (lt : p < s.entry) (e : tag s p gen ws = .ok t j) : t = s := by
  exact ((tag_inv e).2.2.resolve_right fun a => Nat.not_le_of_lt lt a.1).1

theorem call_old (lt : p < s.entry) : callPtr s p ws = .ok s p := by
  simp [callPtr,reclaim,lt]

end Surface.Wasm.Memory
