import Yuta.Surface.WasmMemory.BorrowTable

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}


-- The two layout tables agree about all data edges. Opaque words do
-- not become references merely because their bits resemble an address.
structure Compatible (D : Schema) (L : Layout) : Prop where
  rows : ∀ key rows, D.shapes.lookup key = some rows →
    L.defs.lookup key = some (rows.map fun row => row.map IR.Kind.root)
  edges : ∀ key rows (j : Nat) row (i : Nat) kind name,
    D.shapes.lookup key = some rows → rows[j]? = some row → row[i]? = some kind →
    (IR.Kind.root kind <|> L.shared key j i) = some name → ∃ own, kind = .data name own

variable {L : Layout} {base n : Nat} {w : Workers}

theorem Graph.project (compat : Compatible D L) (graph : Graph D base ns k n) :
    ∀ key own, k = .data key own → Shared L base ns key n := by
  induction graph with
  | num | byte => intros; contradiction
  | imm sm shape hit =>
    rintro _ _ e; cases e
    exact .imm sm (by simp [Pool.immediate,compat.rows _ _ shape,hit])
  | node m data head size edges ih =>
    rintro _ _ e; cases e
    cases head with
    | data shape hit ne =>
      rename_i _ _ _ row _ _ _
      refine .node (row := row.map IR.Kind.root) m (compat.rows _ _ shape) (by simp [hit]) (by simpa using ne) data
        (by simpa using size) ?_
      intro i k w name get read key
      rw [List.getElem?_map] at get
      obtain ⟨kind,atKind,rfl⟩ := Option.map_eq_some_iff.mp get
      obtain ⟨own,eq⟩ := compat.edges _ _ _ _ _ _ _ shape hit atKind key
      exact ih i _ _ atKind read name own eq

theorem atIndex (given : Values D base ns ks vs) (slot : ks[i]? = some k) :
    ∃ v, vs[i]? = some v ∧ Typed D base ns k v := by
  induction given generalizing i with
  | nil => simp at slot
  | cons head _ ih =>
    cases i with
    | zero => cases slot; exact ⟨_,rfl,head⟩
    | succ i => exact ih slot

theorem assigned (nd : ds.Nodup) (slot : ds[i]? = some r) (value : vs[i]? = some v) :
    eval (assign s ds vs) (.var r) = v := by
  induction ds generalizing i s vs with
  | nil => simp at slot
  | cons d ds ih =>
    cases vs with
    | nil => simp at value
    | cons x xs =>
      change eval (assign (Path.bind s d x.1 x.2) ds xs) _ = _
      cases i with
      | zero =>
        cases slot; cases value
        rw [assign_source (List.nodup_cons.mp nd).1]
        simp [eval,Path.bind]
      | succ i => exact ih (List.nodup_cons.mp nd).2 slot value

def Slots (w : Workers) (i : Nat) (ks : List IR.Kind) (env : Env) :=
  ∀ r key, (r,key) ∈ env → r < (w.body i).params ∧ ks[r]? = some (.data key false)

-- The ordinary graph supplies the shared locals of this invocation.
theorem locals {env} (compat : Compatible D w.dataLayout)
    (given : Values D h.start ns ks vs) (slots : Slots w i ks env) :
    Locals w.dataLayout (view (w.start i h vs)) ns env := by
  intro r key m
  obtain ⟨lt,slot⟩ := slots _ _ m
  obtain ⟨v,value,typed⟩ := atIndex given slot
  have eq : eval (w.start i h vs) (.var r) = v :=
    assigned (i := r) (s := {heap := h}) (ds := List.range (w.body i).params)
      List.nodup_range (by rw [List.getElem?_eq_getElem (by simpa using lt)]; simp) value
  simp only [eval,Prod.ext_iff] at eq
  simp only [view,Workers.start_heap,eq.1,eq.2]
  exact ⟨typed.1.project compat key false rfl,fun x mx e => typed.2.2 x mx e rfl⟩

theorem Graph.publishAll (g : Graph D base ns k n) : Graph D base (ns.map publish) k n := by
  induction g with
  | num => exact .num
  | byte => exact .byte
  | imm a b c => exact .imm a b c
  | @node k x j ws row m data head size _ ih =>
    exact .node (x := publish x) (List.mem_map_of_mem m) data head size ih

theorem Values.publishAll (g : Values D base ns ks vs) : Values D base (ns.map publish) ks vs := by
  induction g with
  | nil => exact .nil
  | cons hd _ ih =>
    refine .cons ⟨hd.1.publishAll,hd.2.1,?_⟩ ih
    intro y m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact hd.2.2 x mx

-- No owned variable can be supplied on an intermediate edge.
theorem middle {ts : Pool.Types} {sig : Pool.Signature} {j : Nat}
    {entry : Option Nat} {copies : Pool.Copies} {env : Env}
    (hit : ts.fns[j]?.join = some sig)
    (edge : ((Pool.target ⟨ts,.borrow,entry⟩ j args false).run copies).1 = i)
    (changed : i ≠ j) (decl : w.fns[i]?.join = some sig) (defs : ts.defs = w.defs)
    (a : Valid D s ns Γ) (sizes : w.Registered s.heap)
    (small : BoundedConstants w.defs s.heap.start)
    (compat : Compatible D w.dataLayout) (slots : Slots w i ks env)
    (inputs : Paired (Has D Γ) ks args) :
    w.FromBorrow i s.heap (args.map (eval s)) sig w.dataLayout env (ns.map publish) (ns.map publish) ∧
      Tuple (layout w.defs) s.heap.start (ns.map publish) (sig.args.map erased) (args.map (eval s)) [] := by
  have check := target_guard hit (edge.symm ▸ changed :
    ((Pool.target ⟨ts,.borrow,entry⟩ j args false).run copies).1 ≠ j)
  rw [defs] at check
  have tuple : Tuple (layout w.defs) s.heap.start (ns.map publish) (sig.args.map erased) (args.map (eval s)) [] := by
    generalize sig.args = row at check ⊢
    clear inputs slots edge
    induction check with
    | nil => exact .nil
    | @cons k op _ _ ok _ ih =>
      have lt : (eval s op).1 < modulus := by
        cases op with
        | var => exact a.bounds _
        | const j => exact (word j).isLt
      cases k with
      | none => exact .cons (xs := []) ⟨[],by simp,by simp,by simp,.num,by simp [CurrentAt],lt⟩ ih
      | some key =>
        cases op with
        | var => cases ok.1
        | const n =>
          have tree : Tree w.defs s.heap.start (.cell key) (eval s (.const n)).1 [] := by
            simp only [eval,word,Nat.mod_eq_of_lt (small key n ok).2]
            exact .imm (small key n ok).1 ok
          exact .cons (xs := []) ⟨[],by simp,by simp,by simp,.tree tree,by simp [CurrentAt],lt⟩ ih
  exact ⟨⟨a.world.good,sizes,small,decl,published a.world.back,⟨[],tuple,.nil⟩,List.Subset.refl _,
    fun _ m => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl,
    locals compat (operands inputs a).publishAll slots⟩,tuple⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
