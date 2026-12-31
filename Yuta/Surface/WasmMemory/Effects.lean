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

theorem reserve_cases {eligible : Bool}
    (e : (if eligible && n ∈ s.sizes then spend s n g else alloc s n g) = .ok t p) :
    (∃ pages, t = bump s n pages ∧ p = s.top) ∨
    (∃ tail, s.free n = p :: tail ∧ t = takeHead s n p) := by
  have fresh : alloc s n g = .ok t p → ∃ pages, t = bump s n pages ∧ p = s.top := by
    intro d
    unfold alloc at d
    dsimp only at d
    repeat first | contradiction | split at d
    cases d
    exact ⟨_,rfl,rfl⟩
  split at e
  · unfold spend at e
    split at e
    · contradiction
    split at e
    · exact .inl (fresh e)
    unfold pop at e
    dsimp only at e
    repeat first | contradiction | split at e
    rename_i hd
    cases e
    cases eq : s.free n with
    | nil => simp [eq] at hd
    | cons x xs => simp [eq] at hd; exact .inr ⟨xs,by rw [hd],rfl⟩
  · exact .inl (fresh e)

theorem make_inv {eligible : Bool} (e : make s eligible xs g = .ok t p) :
    ∃ u, (if eligible && xs.length ∈ s.sizes then spend s xs.length g else alloc s xs.length g) = .ok u p ∧
      write u p (u.epoch p) xs = .ok t p ∧ t = {u with mem := stores u.mem p 0 xs} := by
  unfold make at e
  split at e
  · next u q d =>
    have ok := e
    unfold write at e
    repeat first | contradiction | split at e
    cases e
    exact ⟨_,d,ok,rfl⟩
  · next _ bad => exact False.elim (bad t p e)

theorem reserve_frame (h : Good s) (b : Bool)
    (e : (if b && n ∈ s.sizes then spend s n g else alloc s n g) = .ok t p) :
    Frame s t := by
  rcases reserve_cases e with ⟨_,rfl,rfl⟩ | ⟨tail,head,rfl⟩
  · exact ⟨rfl,rfl,rfl,fun _ _ => rfl,fun q o => h.old (h.borrowed q o),
      fun _ _ _ _ => rfl,fun _ => Nat.le_refl _,fun _ _ m _ => m⟩
  refine ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,?_,?_⟩
  · intro q
    simp only [takeHead,put]
    split <;> simp_all
  · intro q k m eq
    by_cases same : k = n
    · subst k
      rw [head,List.mem_cons] at m
      rcases m with rfl | m
      · simp [takeHead] at eq
      · simpa [takeHead,head] using m
    · simpa only [takeHead,put_ne same] using m

theorem make_frame {eligible : Bool} (h : Good s) (e : make s eligible xs g = .ok t p) : Good t ∧ Frame s t := by
  obtain ⟨u,d,ok,rfl⟩ := make_inv e
  have fresh : Fresh s u p xs.length := by
    split at d
    · exact spend_fresh h d
    · exact alloc_fresh h d
  have good := fresh.1
  have w := fresh.2.1
  obtain ⟨gt,off⟩ := write_local good ok
  refine ⟨gt,(reserve_frame h eligible d).trans ?_⟩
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

end Surface.Wasm.Memory.Path
