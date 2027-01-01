import Yuta.Surface_WasmMemory_Safety

namespace Surface.Wasm.Memory
variable {s t : Heap} {p q n k b : Nat} {g : Grow}

theorem capacity_ok (bound : b ≤ 65536) (e : capacity g b n = some k) :
    n ≤ k * page ∧ k ≤ 65536 := by
  unfold capacity at e
  unfold page limit at *
  split at e
  · cases e; omega
  split at e
  · contradiction
  dsimp only at e
  split at e
  · next h => simp only [Bool.and_eq_true,decide_eq_true_eq] at h; cases e; omega
  split at e
  · cases e; omega
  contradiction

theorem Good.below (h : Good s) (a : 0 < s.width q) : q < s.top := by
  have := h.fit q a
  omega

theorem Good.old (h : Good s) (a : 0 < s.width q) :
    (bump s n k).width q = s.width q :=
  put_ne (Nat.ne_of_lt (h.below a)) _ _

theorem Good.bump_ok (h : Good s) (room : s.top + 8*n ≤ k*page) (bound : k ≤ 65536) :
    Good (bump s n k) := by
  refine ⟨h.start,h.table,h.entry, Nat.le_trans h.floor (Nat.le_add_right _ _),
    ?_,room,bound,?_,?_,?_,h.unique,h.links,?_⟩
  · simp [bump,Nat.add_mod,h.aligned]
  · intro p
    simp only [bump,put]
    split
    · next e =>
        subst p
        exact fun _ => ⟨Nat.le_trans h.entry h.floor,Nat.le_refl _,h.aligned⟩
    · intro a
      obtain ⟨u,v,w⟩ := h.fit p a
      exact ⟨u,by omega,w⟩
  · intro p q
    simp only [bump,put]
    split <;> split <;> intro a b ne
    · omega
    · exact Or.inr (by have := h.fit q b; omega)
    · exact Or.inl (by have := h.fit p a; omega)
    · exact h.separate p q a b ne
  · intro m p d
    obtain ⟨r,a,w,o⟩ := h.listed m p d
    exact ⟨r,a,(h.old (by omega : 0 < s.width p)).trans w,o⟩
  · intro p o
    have a := h.borrowed p o
    rwa [h.old a]

theorem alloc_inv (e : alloc s n g = .ok t p) :
    ∃ k, capacity g s.pages (s.top + 8*n) = some k ∧ t = bump s n k ∧ p = s.top ∧ 0 < n := by
  unfold alloc at e
  dsimp only at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  next nz =>
    split at e <;> try contradiction
    cases e
    exact ⟨_,by assumption,rfl,rfl,Nat.pos_of_ne_zero nz⟩

theorem alloc_fresh (h : Good s) (e : alloc s n g = .ok t p) : Fresh s t p n := by
  obtain ⟨k,cap,rfl,rfl,pos⟩ := alloc_inv e
  obtain ⟨room,bound⟩ := capacity_ok h.bound cap
  have empty : s.width s.top = 0 :=
    Nat.eq_zero_of_not_pos fun a => Nat.lt_irrefl _ (h.below a)
  refine ⟨h.bump_ok room bound,⟨⟨pos,put_at _ _ _,?_⟩,?_⟩,?_⟩
  · intro d
    have w := (h.listed n s.top d).2.2.1
    omega
  · change s.outside s.top = false
    exact Bool.eq_false_iff.mpr fun o => Nat.lt_irrefl _ (h.below (h.borrowed _ o))
  · rintro q m ⟨pos,w,_⟩
    exact Or.inr (by have := h.fit q (by omega); omega)

theorem take_fresh (h : Good s) {tail : List Nat} (l : s.free n = p :: tail) :
    Fresh s (takeHead s n p) p n := by
  obtain ⟨_,pos,w,o⟩ := h.listed n p (by simp [l])
  have u := h.unique n
  have links := h.links n
  rw [l,List.nodup_cons] at u
  rw [l,Links] at links
  have good : Good (takeHead s n p) := by
    refine {h with listed := ?_, unique := ?_, links := ?_}
    · intro k q d
      apply h.listed
      by_cases e : k = n
      · subst k
        simp only [takeHead,put_at,l,List.tail_cons] at d
        simp [l,d]
      · simpa only [takeHead,put_ne e] using d
    · intro k
      by_cases e : k = n
      · subst k; simp [takeHead,l,u.2]
      · simpa only [takeHead,put_ne e] using h.unique k
    · intro k
      by_cases e : k = n
      · subst k; simp only [takeHead,put_at,l,List.tail_cons]; exact links.2
      · simpa only [takeHead,put_ne e] using h.links k
  have a : Live (takeHead s n p) p n := ⟨pos,w,by simp [takeHead,l,u.1]⟩
  refine ⟨good,⟨a,o⟩,?_⟩
  intro q m live
  exact Or.symm (h.disjoint_free live (k := n) (q := p) (by simp [l]))

theorem pop_inv (e : pop s n = .ok t p) :
    ∃ tail, s.free n = p :: tail ∧ t = takeHead s n p := by
  unfold pop at e
  dsimp only at e
  repeat first | contradiction | split at e
  rename_i hd
  cases e
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp (Decidable.of_not_not hd)
  exact ⟨tail,eq,rfl⟩

theorem pop_fresh (h : Good s) (e : pop s n = .ok t p) : Fresh s t p n := by
  obtain ⟨_,head,rfl⟩ := pop_inv e
  exact take_fresh h head

theorem spend_fresh (h : Good s) (e : spend s n g = .ok t p) : Fresh s t p n := by
  unfold spend at e
  split at e
  · contradiction
  split at e
  · exact alloc_fresh h e
  · exact pop_fresh h e

theorem alloc_trap (e : alloc s n g = .trap t) :
    t = {s with top := s.top + 8*n} := by
  unfold alloc at e
  dsimp only at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  split at e <;> cases e
  rfl

end Surface.Wasm.Memory
