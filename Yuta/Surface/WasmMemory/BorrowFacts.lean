import Yuta.Surface.WasmMemory.BorrowHeap

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
inductive Fact where
  | slot (r : Nat) (k : IR.Kind)
  | tag (d r : Nat) (rows : List (List IR.Kind))
  | opened (r : Nat) (row : List IR.Kind)

section
variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}

def Payload (D : Schema) (start : Nat) (ns : Bank) (v : Value) (ks : List IR.Kind) :=
  ∃ x ∈ ns, ∃ (j : Word) (ws : List Word), v = x.ref ∧ x.data = j::ws ∧ Edges D start ns ks ws

def Fact.holds (D : Schema) (s : State) (ns : Bank) : Fact → Prop
  | .slot q kind => Typed D s.heap.start ns kind (eval s (.var q))
  | .opened q row => Payload D s.heap.start ns (eval s (.var q)) row
  | .tag d q rows => ∀ j row, branch rows.length (s.val d) = j → rows[j]? = some row →
      row ≠ [] → Payload D s.heap.start ns (eval s (.var q)) row

def Fact.avoids (v : Nat) : Fact → Prop
  | .slot q _ | .opened q _ => q ≠ v
  | .tag d q _ => d ≠ v ∧ q ≠ v

def Fresh (Γ : List Fact) (v : Nat) := ∀ f ∈ Γ, Fact.avoids v f
def Models (D : Schema) (s : State) (ns : Bank) (Γ : List Fact) :=
  ∀ f ∈ Γ, Fact.holds D s ns f

def Small (D : Schema) (start : Nat) :=
  ∀ key rows n, D.shapes.lookup key = some rows → rows[n]? = some [] → n < start ∧ n < modulus

structure Valid (D : Schema) (s : State) (ns : Bank) (Γ : List Fact) : Prop where
  world : World s.heap ns
  small : Small D s.heap.start
  bounds : Bounds s
  regs : Models D s ns Γ

theorem Payload.grow (val : Payload D h.start ns v ks) (g : Growth h ns u bs) :
    Payload D u.start bs v ks := by
  obtain ⟨x,m,j,ws,e,words,edges⟩ := val
  exact ⟨x,g.sub m,j,ws,e,words,edges.grow g⟩

theorem Valid.change (a : Valid D s ns Γ) (g : Growth s.heap ns t.heap bs)
    (val : t.val = s.val) (gen : t.gen = s.gen) : Valid D t bs Γ := by
  refine ⟨g.toWorld,by rw [g.start]; exact a.small,by rw [Bounds,val]; exact a.bounds,?_⟩
  intro f m
  have q := a.regs f m
  cases f with
  | slot => simp only [Fact.holds,eval,val,gen]; exact Typed.grow q g
  | opened => simp only [Fact.holds,eval,val,gen]; exact Payload.grow q g
  | tag =>
    simp only [Fact.holds,eval,val,gen]
    exact fun j row e hit ne => Payload.grow (q j row e hit ne) g

theorem Valid.bind (a : Valid D s ns Γ) (fresh : Fresh Γ d) (b : Typed D s.heap.start ns k v) :
    Valid D (Path.bind s d v.1 v.2) ns (.slot d k::Γ) := by
  refine ⟨a.world,a.small,bind_bound a.bounds b.2.1,?_⟩
  intro f m
  rcases List.mem_cons.mp m with rfl | m
  · simpa [Fact.holds,eval,Path.bind] using b
  have ne := fresh f m
  have q := a.regs f m
  cases f with
  | slot | opened => simpa only [Fact.holds,eval,Path.bind,put_ne ne] using q
  | tag => simpa only [Fact.holds,eval,Path.bind,put_ne ne.1,put_ne ne.2] using q

end
inductive Has (D : Schema) (Γ : List Fact) : IR.Kind → Operand → Prop where
  | slot {k v} (m : Fact.slot v k ∈ Γ) : Has D Γ k (.var v)
  | num {n} : Has D Γ .num (.const n)
  | byte {n} : Has D Γ .byte (.const n)
  | widen {v} (m : Fact.slot v .byte ∈ Γ) : Has D Γ .num (.var v)
  | imm {n key rows own} (sh : D.shapes.lookup key = some rows)
      (hit : rows[n]? = some []) : Has D Γ (.data key own) (.const n)

section
variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}

theorem Has.typed {op} (h : Has D Γ k op) (a : Valid D s ns Γ) :
    Typed D s.heap.start ns k (eval s op) := by
  cases h with
  | slot m => exact a.regs _ m
  | num => exact ⟨.num,(word _).isLt,by intros; contradiction⟩
  | byte => exact ⟨.byte,(word _).isLt,by intros; contradiction⟩
  | widen m =>
    have b : Typed D s.heap.start ns .byte _ := a.regs _ m
    exact ⟨.num,b.2.1,by intros; contradiction⟩
  | imm sh hit =>
    obtain ⟨sm,lt⟩ := a.small _ _ _ sh hit
    simp only [eval,word,Nat.mod_eq_of_lt lt]
    refine ⟨.imm sm sh hit,lt,?_⟩
    intro x m e
    exact False.elim (Nat.not_lt_of_ge (lower a.world.good a.world.back m) (by rwa [e]))

theorem operands (argsOk : Paired (Has D Γ) ks args) (a : Valid D s ns Γ) :
    Values D s.heap.start ns ks (args.map (eval s)) := by
  induction argsOk with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.typed a) ih

-- Match the left-to-right writes of assign, after all reads.
end
inductive Bind : List Fact → List Nat → List IR.Kind → List Fact → Prop where
  | nil {Γ} : Bind Γ [] [] Γ
  | cons {Γ Δ d ds k ks} (fresh : Fresh Γ d) (rest : Bind (.slot d k::Γ) ds ks Δ) :
      Bind Γ (d::ds) (k::ks) Δ

variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}

theorem Bind.assign (bind : Bind Γ ds ks Δ) (a : Valid D s ns Γ)
    (values : Values D s.heap.start ns ks vs) : Valid D (Path.assign s ds vs) ns Δ := by
  induction bind generalizing s vs with
  | nil => cases values; exact a
  | cons fresh _ ih =>
    cases values with
    | cons head rest => exact ih (a.bind fresh head) rest


end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
