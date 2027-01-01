import Yuta.Surface_WasmMemory_Permission

namespace Surface.Wasm.Memory.Path
variable {s : State} {h t : Heap} {info : IR.Info} {x : Ticket} {v r i p n j : Nat}

structure TicketOk (info : IR.Info) (h : Heap) (x : Ticket) : Prop where
  freed : x.ptr ∈ h.free (h.width x.ptr)
  epoch : x.gen = h.epoch x.ptr
  declared : ∀ fs, x.fields = some fs → fs = slots info x.tag x.arm
  saved : ∀ i, 0 < i → i < h.width x.ptr → h.mem (addr x.ptr i) = x.before (addr x.ptr i)

def Ready (info : IR.Info) (s : State) := ∀ x ∈ s.tickets, TicketOk info s.heap x

theorem cleared : Ready info (barrier s) := by simp [Ready,barrier]

theorem arm_ready (a : Ready info s) (w : Operand) (j : Nat) :
    Ready info (arm info s w j) := by
  cases w with
  | const => exact a
  | var tag =>
    intro y hy
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp hy
    have b := a z m
    change TicketOk info s.heap (activate info tag j z)
    unfold activate
    split
    · next d =>
        simp at d
        refine ⟨b.freed,b.epoch,?_,b.saved⟩
        simp [d.1.2,d.2]
    · exact b

theorem park_ready (g : Good h) (a : TicketOk info h x) (own : Owned h p n) :
    TicketOk info (push h p n) x := by
  have b := a.freed
  obtain ⟨_,pos,w,_⟩ := g.listed _ _ b
  refine ⟨?_,a.epoch,a.declared,?_⟩
  · simp only [push,put]
    split
    · next e => exact List.mem_cons_of_mem _ (e ▸ b)
    · exact b
  · intro k hk lt
    rw [← a.saved k hk lt]
    apply put_ne
    have sep := g.disjoint_free own.1 b
    have u := own.1.2.1
    have d := own.1.1
    change k < h.width x.ptr at lt
    rw [(slot_range g rfl lt).1,g.address (p := p) (by omega)]
    unfold Apart at sep
    omega

theorem issue_ready (g : Good s.heap) (a : Ready info s)
    (own : Owned s.heap (s.val r) n) (reg : n ∈ s.heap.sizes)
    (gen : s.gen r = s.heap.epoch (s.val r)) (ws : List Nat) :
    Ready info (afterTag s (push s.heap (s.val r) n) v r j ws) := by
  intro y hy
  simp only [afterTag,bind] at hy ⊢
  have old := fun z hz => park_ready g (a z hz) own
  split at hy
  · rcases List.mem_cons.mp hy with rfl | m
    · have eq := (park_good g own reg).1
      refine ⟨?_,gen,by simp,fun k hk _ => park_payload g eq hk⟩
      simp [push,own.1.2.1]
    · exact old y m
  · exact old y hy

theorem read_permitted (a : Ready info s)
    (fail : load s.heap (s.val r) i (s.gen r) = .violation .freedRead)
    (ok : read s v r i = .ok t j) :
    t = s.heap ∧ 0 < i ∧ ∃ x ∈ s.tickets,
      x.root = r ∧ x.ptr = s.val r ∧ x.gen = s.gen r ∧
      x.fields = some (slots info x.tag x.arm) ∧ (v,i) ∈ slots info x.tag x.arm ∧
      j = (x.before (addr x.ptr i)).val := by
  have lt : i < s.heap.width (s.val r) := by
    apply Nat.lt_of_not_ge
    intro b
    simp [load,b] at fail
  simp only [read,fail] at ok
  split at ok
  · contradiction
  split at ok
  · next d =>
      cases ok
      obtain ⟨y,m,b⟩ := List.any_eq_true.mp d
      have u := a y m
      cases f : y.fields with
      | none => simp [allows,f] at b
      | some fs =>
       simp [allows,f] at b
       obtain ⟨⟨⟨⟨rr,ptr⟩,ep⟩,pos⟩,mem⟩ := b
       have e := u.declared fs f
       subst fs
       refine ⟨rfl,pos,y,m,rr,ptr,ep,f,mem,?_⟩
       rw [← u.saved i pos (by rwa [ptr]),ptr]
  · contradiction

theorem read_old (g : Good s.heap) (a : Live s.heap (s.val r) n)
    (gen : s.gen r = s.heap.epoch (s.val r)) (lt : i < n) :
    read s v r i = .ok s.heap (s.heap.mem (addr (s.val r) i)).val := by
  obtain ⟨pos,w,f⟩ := a
  simp [read,load,w,g.valid pos w,Nat.not_le_of_lt lt,f,gen]

end Surface.Wasm.Memory.Path
