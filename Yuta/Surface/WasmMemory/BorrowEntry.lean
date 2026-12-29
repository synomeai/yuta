import Yuta.Surface.WasmMemory.BorrowShared

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}


variable {L : Layout} {base n : Nat} {ws : List Word}

theorem gather (len : ws.length = ks.length)
    (each : ∀ (i : Nat) (k : IR.Kind) (w : Word), ks[i]? = some k → ws[i]? = some w →
      ∀ name, k = .data name true →
        ∃ xs, Tree L.defs base (.cell name) w.val xs ∧ xs ⊆ ns) :
    ∃ xs, Children L.defs base (ks.map IR.Kind.root) ws xs ∧ xs ⊆ ns := by
  induction ks generalizing ws with
  | nil =>
    cases ws with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons => contradiction
  | cons k ks ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨ys,tail,sub⟩ := ih (Nat.succ.inj len) fun i => each (i+1)
      cases e : k.root with
      | none =>
        rw [List.map_cons,e]
        exact ⟨ys,.skip tail,sub⟩
      | some key =>
        have eq : k = .data key true := by
          cases k <;> simp [IR.Kind.root] at e
          next _ own => cases own <;> simp_all
        obtain ⟨xs,head,left⟩ := each 0 k w rfl rfl key eq
        rw [List.map_cons,e]
        exact ⟨_,.child head tail,List.append_subset.mpr ⟨left,sub⟩⟩

theorem Graph.tree (compat : Compatible D L) (priv : Internal ns)
    (graph : Graph D base ns k n) :
    ∀ key, k = .data key true → ∃ xs, Tree L.defs base (.cell key) n xs ∧ xs ⊆ ns := by
  induction graph with
  | num | byte => intros; contradiction
  | imm sm shape hit =>
    rintro key eq; cases eq
    exact ⟨[],.imm sm (by simp [Pool.immediate,compat.rows _ _ shape,hit]),by simp⟩
  | @node k x j ws row m data head size edges ih =>
    rintro key eq; cases eq
    cases head with
    | data shape hit ne =>
      obtain ⟨xs,children,sub⟩ := gather size ih
      exact ⟨_,.cell (compat.rows _ _ shape) (by simp [hit]) (by simpa using ne) data
        (priv x m) children, List.cons_subset.mpr ⟨m,sub⟩⟩

-- At a public entry all reachable cells may be marked private in the
-- ghost bank when there are no separately dereferenced shared locals.
def claim (x : Cell) : Cell := {x with privateCell := true}

theorem before (w : World h ns) (entry : h.entry = h.top) :
    Backed h (ns.map claim) ∧ Old h (ns.map claim) := by
  have old : Old h (ns.map claim) := by
    intro x m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have live := (w.back.valid y my).live
    have pos : 0 < h.width y.ptr := by rw [live.2.1]; exact live.1
    have fit := (w.good.fit _ pos).2.1
    change y.ptr < h.entry
    omega
  refine ⟨⟨?_,?_⟩,old⟩
  · rw [List.map_map]; exact w.back.unique
  intro x m
  have lt := old _ m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  have a := w.back.valid y my
  exact ⟨a.live,a.gen,fun _ ge => False.elim (Nat.not_lt_of_ge ge lt),a.words⟩

theorem Graph.claimed (g : Graph D base ns k n) : Graph D base (ns.map claim) k n := by
  induction g with
  | num => exact .num
  | byte => exact .byte
  | imm a b c => exact .imm a b c
  | @node k x j ws row m data head size _ ih =>
    exact .node (x := claim x) (List.mem_map_of_mem m) data head size ih

theorem parameters (compat : Compatible D L) (a : Valid D s ns Γ)
    (entry : s.heap.entry = s.heap.top) (inputs : Paired (Has D Γ) ks args) (count : Option Nat) :
    Parameters L.defs s (ns.map claim) count (ks.map IR.Kind.root) args := by
  have old := (before a.world entry).2
  have priv : Internal (ns.map claim) := by
    intro _ m; obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  intro key v m _
  induction inputs with
  | nil => contradiction
  | @cons k op ks args head _ ih =>
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨root,eq⟩ := Prod.mk.inj eq
      subst op
      have typ := head.typed a
      have kind : k = .data key true := by
        cases k <;> simp [IR.Kind.root] at root
        next _ own => cases own <;> simp_all
      obtain ⟨xs,tree,sub⟩ := typ.1.claimed.tree compat priv key kind
      refine ⟨xs,⟨[],by simp,by simp,sub,.tree tree,⟨?_,by simp⟩,typ.2.1⟩,
        fun _ m => old _ (sub m)⟩
      intro x tail eq
      subst xs
      have ptr : x.ptr = (eval s (.var v)).1 := by
        generalize (eval s (.var v)).1 = p at tree ⊢
        cases tree; rfl
      obtain ⟨y,my,same⟩ := List.mem_map.mp (sub List.mem_cons_self)
      subst x
      exact typ.2.2 y my ptr (by rw [kind])
    · exact ih m

theorem public_tail {ts : Pool.Types} {sig : Pool.Signature} {j : Nat}
    {count : Option Nat} {copies : Pool.Copies} {w : Workers}
    (hit : ts.fns[j]?.join = some sig)
    (edge : ((Pool.target ⟨ts,.borrow,count⟩ j args true).run copies).1 = i)
    (changed : i ≠ j) (decl : w.fns[i]?.join = some sig) (defs : ts.defs = w.defs)
    (a : Valid D s ns Γ) (sizes : w.Registered s.heap)
    (small : BoundedConstants w.defs s.heap.start) (compat : Compatible D w.dataLayout)
    (entry : s.heap.entry = s.heap.top) (inputs : Paired (Has D Γ) ks args)
    (row : sig.args = ks.map IR.Kind.root) :
    w.FromBorrow i s.heap (args.map (eval s)) sig w.dataLayout [] (ns.map claim) [] ∧
    ∃ xs, Tuple (layout w.defs) s.heap.start (ns.map claim) (sig.args.map erased)
      (args.map (eval s)) xs ∧ Old s.heap xs := by
  apply crossing hit edge changed decl defs a.world.good sizes a.bounds small (before a.world entry).1
  · rw [row]; exact parameters compat a entry inputs count
  · simp
  · simp
  · simp [Locals]

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
