import Yuta.Surface.WasmMemory.Body

namespace Surface.Wasm.Memory.Path
variable {s : State} {info : IR.Info} {x : Ticket} {v r i n j dst : Nat} {ws : List Nat}

theorem slot_declared :
    (v,i) ∈ slots info r j ↔ ∃ k, (v,r,j,k) ∈ info.fields ∧ i = k+1 := by
  simp only [slots,List.mem_filterMap]
  constructor
  · rintro ⟨⟨w,t,a,k⟩,m,e⟩
    split at e
    · next check =>
        simp at e check
        obtain ⟨rfl,rfl⟩ := check
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨_,m,rfl⟩
    · contradiction
  · rintro ⟨k,m,rfl⟩
    exact ⟨_,m,by simp⟩

-- A current, active ticket suffices. This direction does not assume
-- a successful load.
theorem read_active (g : Good s.heap) (a : Ready info s) (m : x ∈ s.tickets)
    (ptr : s.val r = x.ptr) (gen : s.gen r = x.gen) (root : x.root = r)
    (active : x.fields = some (slots info x.tag x.arm))
    (decl : (v,i) ∈ slots info x.tag x.arm) (lt : i < s.heap.width x.ptr) :
    read s v r i = .ok s.heap (x.before (addr x.ptr i)).val := by
  have ok := a x m
  obtain ⟨k,_,eq⟩ := slot_declared.mp decl
  have pos : 0 < i := by omega
  have valid := g.valid (p := x.ptr) (Nat.lt_of_le_of_lt (Nat.zero_le i) lt) rfl
  have hit : s.tickets.any (fun y => allows y v r x.ptr x.gen i) = true :=
    List.any_eq_true.mpr ⟨x,m,by simp [allows,root,active,pos,decl]⟩
  simp only [read,ptr,gen,load,valid,Nat.not_le_of_lt lt,ok.freed,
    decide_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  rw [ite_eq_right (show ¬ x.gen ≠ s.heap.epoch x.ptr from fun e => e ok.epoch),ite_eq_left hit,ok.saved i pos lt]

-- Both the borrowed and parked paths of a boxed tag. The arm is entered
-- with its actual constructor number; the width includes the header.
theorem tag_field (g : Good s.heap) (a : Ready info s) (live : Live s.heap (s.val r) n)
    (gen : s.gen r = s.heap.epoch (s.val r)) (head : (s.heap.mem (s.val r)).val = j)
    (layout : ws[j]? = some n) (reg : n ∈ s.heap.sizes)
    (own : s.heap.entry ≤ s.val r → s.heap.outside (s.val r) = false)
    (fresh : r ≠ v) (decl : (dst,i) ∈ slots info v j) (lt : i < n) :
    ∃ t, openTag s v r ws = .ok t ∧ t.val v = j ∧
      read (arm info t (.var v) j) dst r i =
        .ok t.heap (s.heap.mem (addr (s.val r) i)).val := by
  have boxed := tag_box g live (ws := ws) (by rwa [head]) reg own
  rw [head] at boxed
  simp only [openTag,gen,boxed.1,next,Except.ok.injEq]
  let h := if s.val r < s.heap.entry then s.heap else push s.heap (s.val r) n
  let t := afterTag s h v r j ws
  refine ⟨t,rfl,by simp [t,afterTag,bind],?_⟩
  have p : t.val r = s.val r := put_ne fresh _ _
  have d : t.gen r = s.gen r := put_ne fresh _ _
  by_cases old : s.val r < s.heap.entry
  · have e : t.heap = s.heap := ite_eq_left old
    let u := arm info t (.var v) j
    have eq : u.heap = s.heap := e
    have q : u.val r = s.val r := p
    have b : u.gen r = s.gen r := d
    have rd := read_old (s := u) (v := dst) (r := r) (by rwa [eq])
      (by rwa [eq,q]) (by rwa [eq,q,b]) lt
    rw [q] at rd
    change read u dst r i = .ok u.heap _
    rw [rd,eq]
  · have ge := Nat.le_of_not_lt old
    have own' : Owned s.heap (s.val r) n := ⟨live,own ge⟩
    have e : t.heap = push s.heap (s.val r) n := ite_eq_right old
    have ready : Ready info t := by
      unfold t h
      rw [ite_eq_right old]
      exact issue_ready g a own' reg gen ws
    let y : Ticket := ⟨v,r,j,s.val r,s.gen r,s.heap.mem,none⟩
    have m : y ∈ t.tickets := by
      simp [t,y,afterTag,bind,ge,width_correct layout live.1]
    have ok := arm_ready ready (.var v) j
    have mem : activate info v j y ∈ (arm info t (.var v) j).tickets :=
      List.mem_map_of_mem m
    have eq : activate info v j y = {y with fields := some (slots info v j)} := by
      simp [activate,y]
    rw [eq] at mem
    have bound : i < t.heap.width (s.val r) := by rw [e]; exact live.2.1.symm ▸ lt
    exact read_active boxed.2 ok mem p d rfl rfl decl bound

end Surface.Wasm.Memory.Path
