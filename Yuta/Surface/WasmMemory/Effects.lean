import Yuta.Surface.WasmMemory.Read

namespace Surface.Wasm.Memory.Path

-- One epoch lasts from allocation to the next reuse. A free node can only
-- leave the list by advancing its epoch.
structure Frame (s t : Heap) : Prop where
  base : t.base = s.base
  entry : t.entry = s.entry
  ext : t.outside = s.outside
  table : ∀ q, q < s.base → t.mem q = s.mem q
  width : ∀ q, s.outside q = true → t.width q = s.width q
  kept : ∀ q i, s.outside q = true → i < s.width q → t.mem (addr q i) = s.mem (addr q i)
  mono : ∀ q, s.epoch q ≤ t.epoch q
  free : ∀ q n, q ∈ s.free n → s.epoch q = t.epoch q → q ∈ t.free n

variable {s t u : Heap} {p n v : Nat} {xs : List Nat} {g : Grow}

theorem Frame.refl (s : Heap) : Frame s s :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,
   fun _ => Nat.le_refl _,fun _ _ a _ => a⟩

theorem Frame.trans (a : Frame s t) (b : Frame t u) : Frame s u := by
  refine ⟨b.base.trans a.base,b.entry.trans a.entry,b.ext.trans a.ext,?_,?_,?_,
    fun q => Nat.le_trans (a.mono q) (b.mono q),?_⟩
  · intro q l
    exact (b.table q (by rwa [a.base])).trans (a.table q l)
  · intro q o
    exact (b.width q (by rwa [a.ext])).trans (a.width q o)
  · intro q i o l
    exact (b.kept q i (by rwa [a.ext]) (by rwa [a.width q o])).trans (a.kept q i o l)
  · intro q k m eq
    have := a.mono q
    have := b.mono q
    exact b.free q k (a.free q k m (by omega)) (by omega)

theorem park_inv (e : park s p n = .ok t v) :
    Owned s p n ∧ n ∈ s.sizes ∧ t = push s p n ∧ v = p := by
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
          exact ⟨⟨⟨Nat.pos_of_ne_zero b.1,b.2.1,f⟩,by simpa using o⟩,by simpa using r,rfl,rfl⟩

theorem park_frame (h : Good s) (e : park s p n = .ok t v) : Frame s t := by
  obtain ⟨⟨⟨pos,w,_⟩,o⟩,_,rfl,_⟩ := park_inv e
  have a : 0 < s.width p := by omega
  have eq := h.address a
  refine ⟨rfl,rfl,rfl,?_,fun _ _ => rfl,?_,fun _ => Nat.le_refl _,?_⟩
  · intro q l
    apply put_ne
    rw [eq]
    have := h.fit p a
    omega
  · intro q i ext lt
    apply put_ne
    rw [eq,(slot_range h rfl lt).1]
    have ne : p ≠ q := by rintro rfl; simp [o] at ext
    have sep := h.separate p q a (h.borrowed q ext) ne
    unfold Apart at sep
    omega
  · intro q k m _
    simp only [push,put]
    split
    · next d => subst k; simp [m]
    · exact m

theorem once (h : Good t) (a : Frame s t) (m : p ∈ s.free n)
    (e : park t p v = .ok u k) : s.epoch p < t.epoch p := by
  obtain ⟨⟨⟨_,w,f⟩,_⟩,_⟩ := park_inv e
  have := a.mono p
  apply Nat.lt_of_le_of_ne this
  intro eq
  have b := a.free p n m eq
  have d := (h.listed n p b).2.2.1
  exact f (by rwa [← w,d])

theorem reserve_frame (h : Good s) (b : Bool)
    (e : (if b && n ∈ s.sizes then spend s n g else alloc s n g) = .ok t p) :
    Frame s t := by
  have fresh : ∀ t p, alloc s n g = .ok t p → Frame s t := by
    intro t p d
    unfold alloc at d
    dsimp only at d
    split at d <;> try contradiction
    split at d <;> try contradiction
    split at d <;> cases d
    exact ⟨rfl,rfl,rfl,fun _ _ => rfl,fun q o => h.old (h.borrowed q o),
      fun _ _ _ _ => rfl,fun _ => Nat.le_refl _,fun _ _ m _ => m⟩
  split at e
  · unfold spend at e
    split at e
    · contradiction
    split at e
    · exact fresh _ _ e
    unfold pop at e
    dsimp only at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e
    · contradiction
    next d =>
      cases e
      refine ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,?_,?_⟩
      · intro q
        simp only [takeHead,put]
        split <;> simp_all
      · intro q k m eq
        simp only [takeHead,put] at eq ⊢
        split
        · next l =>
            subst k
            cases z : s.free n with
            | nil => simp [z] at m
            | cons y ys =>
              simp [z] at d m
              rcases m with rfl | m
              · split at eq <;> simp_all
              · exact m
        · exact m
  · exact fresh _ _ e

theorem make_frame {eligible : Bool} (h : Good s) (e : make s eligible xs g = .ok t p) : Good t ∧ Frame s t := by
  unfold make at e
  split at e
  · next u q d =>
      have a := reserve_frame h eligible d
      have good : Good u := by
        split at d
        · exact (spend_fresh h d).1
        · exact (alloc_fresh h d).1
      obtain ⟨gt,off⟩ := write_local good e
      have w : Owned u q xs.length := by
        split at d
        · exact (spend_fresh h d).2.1
        · exact (alloc_fresh h d).2.1
      refine ⟨gt,a.trans ?_⟩
      unfold write at e
      split at e <;> try contradiction
      split at e <;> try contradiction
      split at e <;> try contradiction
      split at e <;> cases e
      have pos : 0 < u.width p := by rw [w.1.2.1]; exact w.1.1
      refine ⟨rfl,rfl,rfl,?_,fun _ _ => rfl,?_,fun _ => Nat.le_refl _,fun _ _ m _ => m⟩
      · intro k l
        exact off k (.inl (Nat.lt_of_lt_of_le l (good.fit p pos).1))
      · intro k i o l
        apply off
        rw [(slot_range good rfl l).1]
        have ne : p ≠ k := by rintro rfl; simp [w.2] at o
        have sep := good.separate p k pos (good.borrowed k o) ne
        rw [w.1.2.1] at sep
        unfold Apart at sep
        omega
  · next _ bad => exact False.elim (bad t p e)

end Surface.Wasm.Memory.Path
