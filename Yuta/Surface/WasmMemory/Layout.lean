import Yuta.Surface.WasmMemory.Access

namespace Surface.Wasm.Memory
variable {s : Heap} {p n j : Nat} {ws : List Nat}

-- Wasm.lean:533,881,886. The private constant reduces to six.
theorem head_index (l : Layout) (r : n ∈ l.sizes) :
    7 ≤ l.headOf n ∧ l.headOf n < 7 + l.sizes.length := by
  change 7 ≤ 7 + l.sizes.idxOf n ∧ 7 + l.sizes.idxOf n < 7 + l.sizes.length
  have := List.idxOf_lt_length_iff.mpr r
  omega

theorem head_injective (l : Layout) (a : n ∈ l.sizes) (b : j ∈ l.sizes)
    (eq : l.headOf n = l.headOf j) : n = j := by
  have d := Nat.add_left_cancel eq
  have x := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr a)
  have y := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr b)
  apply x.symm.trans
  apply Eq.trans _ y
  congr 1

theorem registered (frames : List (Nat × Nat)) (pools : Array (Option PoolPlan))
    {plan : PoolPlan} {site : ParkSite} (a : some plan ∈ pools.toList)
    (b : site ∈ plan.sites) (c : n ∈ site.widths) (pos : 0 < n) :
    n ∈ (frames.map Prod.snd ++ (pools.toList.filterMap id).flatMap PoolPlan.sizes).eraseDups := by
  apply List.mem_eraseDups.mpr
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨plan,List.mem_filterMap.mpr ⟨_,a,rfl⟩,
    List.mem_flatMap.mpr ⟨site,b,List.mem_filter.mpr ⟨c,decide_eq_true pos⟩⟩⟩

-- Even in the common-width shortcut, a genuine boxed tag picks its own width.
theorem width_correct (e : ws[j]? = some n) (pos : 0 < n) :
    tagWidth ws j = some n := by
  have mem : n ∈ (ws.filter (· > 0)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨List.mem_of_getElem? e,decide_eq_true pos⟩)
  unfold tagWidth
  split
  · next w d =>
      rw [d] at mem
      simp at mem
      rw [mem]
  · simp [e,Option.filter,pos]

theorem immediate (h : Good s) (small : p < s.start) (gen : Nat) :
    tag s p gen ws = .ok s p := by
  have lt := Nat.lt_of_lt_of_le small (Nat.le_trans h.table h.entry)
  simp [tag,small,reclaim,lt]

theorem tag_box (h : Good s) (a : Live s p n)
    (layout : ws[(s.mem p).val]? = some n) (reg : n ∈ s.sizes)
    (own : s.entry ≤ p → s.outside p = false) :
    tag s p (s.epoch p) ws =
      .ok (if p < s.entry then s else push s p n) (s.mem p).val ∧
    Good (if p < s.entry then s else push s p n) := by
  obtain ⟨pos,w,f⟩ := a
  have d : 0 < s.width p := by omega
  have ge := Nat.le_trans h.table (h.fit p d).1
  have rd : load s p 0 (s.epoch p) = .ok s (s.mem p).val := by
    simp [load,w,h.valid pos w,Nat.not_le_of_lt pos,f,h.address d]
  simp only [tag,Nat.not_lt_of_ge ge,↓reduceIte,rd,width_correct layout pos,reclaim]
  by_cases b : p < s.entry
  · simp [b,h]
  · simp only [b,↓reduceIte]
    obtain ⟨e,good⟩ := park_good h ⟨⟨pos,w,f⟩,own (Nat.le_of_not_lt b)⟩ reg
    rw [e]
    exact ⟨rfl,good⟩

end Surface.Wasm.Memory
