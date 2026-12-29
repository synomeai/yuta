import Yuta.Surface.WasmMemory.BorrowEdge

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow

-- Unabridged layouts. In particular a non-linear field is not erased.
structure Schema where
  shapes : IR.Shapes
  signatures : Array IR.Sig

inductive Header (D : Schema) : IR.Kind → Nat → List IR.Kind → Prop where
  | data {key own j rows row} (shape : D.shapes.lookup key = some rows)
      (hit : rows[j]? = some row) (ne : row ≠ []) : Header D (.data key own) j row
  | closure {key j f} (small : j < limit) (hit : D.signatures[j]? = some f)
      (role : f.role = .closure) (kind : f.args.head? = some (.clo key)) :
      Header D (.clo key) j f.captures

-- Aliases are unrestricted. Every non-immediate edge has a finite
-- description in the same bank, including every closure capture.
inductive Graph (D : Schema) (start : Nat) (ns : Bank) : IR.Kind → Nat → Prop where
  | num {n} : Graph D start ns .num n
  | byte {n} : Graph D start ns .byte n
  | imm {key own j rows} (small : j < start) (shape : D.shapes.lookup key = some rows)
      (hit : rows[j]? = some []) : Graph D start ns (.data key own) j
  | node {k} {x : Cell} {j : Word} {ws : List Word} {row : List IR.Kind} (m : x ∈ ns) (data : x.data = j::ws)
      (head : Header D k j.val row) (size : ws.length = row.length)
      (edges : ∀ (i : Nat) (kind : IR.Kind) (w : Word), row[i]? = some kind → ws[i]? = some w → Graph D start ns kind w.val) :
      Graph D start ns k x.ptr

def Typed (D : Schema) (start : Nat) (ns : Bank) (k : IR.Kind) (v : Value) :=
  Graph D start ns k v.1 ∧ v.1 < modulus ∧
  (∀ x ∈ ns, x.ptr = v.1 → (k matches .data .. | .clo _) → x.gen = v.2)

variable {D : Schema} {h t : Heap} {ns bs : Bank} {k : IR.Kind}
  {x : Cell} {v : Value} {j : Word} {ws : List Word} {s : State} {r i : Nat}

theorem Graph.weaken {start n} (g : Graph D start ns k n) (sub : ns ⊆ bs) :
    Graph D start bs k n := by
  induction g with
  | num => exact .num
  | byte => exact .byte
  | imm a b c => exact .imm a b c
  | node m data head size _ ih => exact .node (sub m) data head size ih

theorem lower (good : Good h) (back : Backed h ns) (m : x ∈ ns) : h.start ≤ x.ptr := by
  have live := (back.valid _ m).live
  exact Nat.le_trans good.table (good.fit x.ptr (by rw [live.2.1]; exact live.1)).1

theorem Typed.weaken (g : Typed D h.start ns k v) (sub : ns ⊆ bs)
    (good : Good h) (back : Backed h bs) : Typed D h.start bs k v := by
  refine ⟨g.1.weaken sub,g.2.1,?_⟩
  intro x m eq ptr
  have graph := g.1
  generalize a : v.1 = n at graph
  cases graph with
  | num | byte => contradiction
  | imm sm => exact False.elim (Nat.not_lt_of_ge (lower good back m) (by rwa [eq,a]))
  | @node _ y _ _ _ my =>
    have same := bank_unique back.unique m (sub my) (eq.trans a)
    subst x; exact g.2.2 _ my eq ptr

theorem loaded (good : Good h) (back : Backed h ns) (m : x ∈ ns)
    {w : Word} (get : x.data[i]? = some w) :
    load h x.ptr i x.gen = .ok h w.val ∧ h.start ≤ addr x.ptr i ∧ addr x.ptr i + 8 ≤ h.top := by
  have live := back.valid _ m
  have lt : i < x.width := (List.getElem?_eq_some_iff.mp get).choose
  have rd := live_read (s := {heap := h,val := fun _ => x.ptr,gen := fun _ => x.gen})
    (r := 0) good live ⟨rfl,rfl⟩ lt
  change load h x.ptr i x.gen = .ok h (h.mem (addr x.ptr i)).val at rd
  rw [live.words i w get] at rd
  exact ⟨rd,(load_range good rd).2⟩

def Edges (D : Schema) (start : Nat) (ns : Bank) (row : List IR.Kind) (ws : List Word) :=
  ws.length = row.length ∧
  ∀ (i : Nat) (kind : IR.Kind) (w : Word), row[i]? = some kind → ws[i]? = some w → Graph D start ns kind w.val

theorem Edges.read {row} (edges : Edges D h.start ns row ws)
    (good : Good h) (back : Backed h ns) (m : x ∈ ns) (data : x.data = j::ws)
    (field : row[i]? = some k) :
    ∃ n, load h x.ptr (i+1) x.gen = .ok h n ∧ Typed D h.start ns k (n,h.epoch n) ∧
      h.start ≤ addr x.ptr (i+1) ∧ addr x.ptr (i+1) + 8 ≤ h.top := by
  have lt : i < ws.length := by rw [edges.1]; exact (List.getElem?_eq_some_iff.mp field).choose
  have hit := List.getElem?_eq_getElem lt
  obtain ⟨rd,range⟩ := loaded (i := i+1) (w := ws[i]) good back m (by simp [data,hit])
  exact ⟨_,rd,⟨edges.2 _ _ _ field hit,(ws[i]).isLt,fun y my eq _ =>
    (back.valid _ my).gen.trans (congrArg h.epoch eq)⟩,range⟩

theorem closure {key} (g : Typed D h.start ns (.clo key) v)
    (good : Good h) (back : Backed h ns) :
    ∃ (j : Word) (f : IR.Sig) (x : Cell) (ws : List Word), v = x.ref ∧ x ∈ ns ∧ x.data = j::ws ∧
      load h v.1 0 v.2 = .ok h j.val ∧ j.val % limit = j.val ∧
      D.signatures[j.val]? = some f ∧ f.role = .closure ∧ f.args.head? = some (.clo key) ∧
      Edges D h.start ns f.captures ws := by
  obtain ⟨graph,_,cur⟩ := g
  generalize eq : v.1 = n at graph
  cases graph with
  | @node _ x j ws _ m data head size edges =>
    cases head with
    | closure small hit role kind =>
      have e : v = x.ref := Prod.ext eq (cur x m eq.symm rfl).symm
      exact ⟨j,_,x,ws,e,m,data,by rw [e]; exact (loaded good back m (by simp [data])).1,
        Nat.mod_eq_of_lt small,hit,role,kind,size,edges⟩

-- The selected row is the actual row even for the final (default) arm.
theorem inspect {key own rows} (g : Typed D h.start ns (.data key own) v)
    (good : Good h) (back : Backed h ns) (shape : D.shapes.lookup key = some rows) :
    ∃ n row, n < modulus ∧ tag h v.1 v.2 [] = .ok h n ∧ branch rows.length n = n ∧ rows[n]? = some row ∧
      (row ≠ [] → ∃ x ∈ ns, ∃ ws, v = x.ref ∧ x.data = word n :: ws ∧ Edges D h.start ns row ws) := by
  obtain ⟨graph,ltv,cur⟩ := g
  generalize eq : v.1 = n at graph
  cases graph with
  | imm sm sh hit =>
    rw [shape] at sh; cases sh
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    refine ⟨_,[],by rwa [eq] at ltv,?_,by unfold branch; omega,hit,fun ne => False.elim (ne rfl)⟩
    exact Memory.immediate good sm _
  | @node _ x j ws _ m data head size edges =>
    cases head with
    | data sh hit ne =>
      rw [shape] at sh; cases sh
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      have e : v = x.ref := Prod.ext eq (cur x m eq.symm rfl).symm
      have read := (loaded (i := 0) (w := j) good back m (by simp [data])).1
      refine ⟨j.val,_,j.isLt,?_,by unfold branch; omega,hit,fun _ => ⟨x,m,ws,e,?_,size,edges⟩⟩
      · rw [e]; simp [Cell.ref,tag,Nat.not_lt_of_ge (lower good back m),read,tagWidth,reclaim]
      · have w : word j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        rwa [w]

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
