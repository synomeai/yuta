import Yuta.Surface.WasmMemory.Exits

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

namespace Workers
variable (w : Workers)

def start (i : Nat) (h : Heap) (vs : List Value) : State :=
  assign {heap := h} (w.params i) vs

structure CheckedFor (env : Nat → Env) : Prop where
  code : ∀ i sig, w.fns[i]?.join = some sig → ∃ cert a,
    localPlan (w.types i) i (w.body i) sig = .ok cert ∧ (w.ctx i).plan = cert.plan ∧
    Populated (w.types i) (w.body i) sig ∧
    Facts.bindRow {} (w.params i) sig.args = .ok a ∧
    attach (w.params i) sig.args [] = some a.roots ∧
    Program w.abi (w.types i) (env i) a [] (tasks ((w.body i).code,(w.body i).last))

abbrev Checked := w.CheckedFor (fun _ => [])

def Registered (w : Workers) (h : Heap) :=
  ∀ j sg, w.fns[j]?.join = some sg → (w.ctx j).plan.sizes ⊆ h.sizes

structure Input (w : Workers) (i : Nat) (h : Heap) (vs : List Value)
    (sig : Signature) (ns spent extra : Bank) : Prop where
  decl : w.fns[i]?.join = some sig
  good : Good h
  sizes : w.Registered h
  small : BoundedConstants w.defs h.start
  backed : Backed h (ns ++ extra)
  args : Tuple (layout w.defs) h.start ns (sig.args.map erased) vs spent
  linear : Linear h.entry spent

-- The public entry hides the particular ledger and owned argument cells.
-- No suspended caller contributes an extra suffix here.
def Entry (i : Nat) (h : Heap) (vs : List Value) (result : Row) :=
  ∃ sig ns spent, sig.result = result ∧ w.Input i h vs sig ns spent []

variable {w} {i j : Nat} {h t : Heap} {vs ys : List Value} {result : Row}

theorem start_heap : (w.start i h vs).heap = h := (assign_eq _ _ _).1

-- Installing the argument tuple gives the initial roots in the chosen bank.
theorem start_forest {a : Facts} {row ns spent}
    (dest : attach (w.params i) row [] = some a.roots)
    (tuple : Tuple (layout w.defs) h.start ns (row.map erased) vs spent)
    (lin : Linear h.entry spent) :
    Bounds (w.start i h vs) ∧ Forest w.defs (view (w.start i h vs)) a ns ∧
      (w.start i h vs).tickets = [] := by
  have zero : Bounds ({heap := h} : State) := fun _ => show 0 < modulus by decide
  obtain ⟨bound,roots⟩ := install (defs := w.defs) zero dest tuple .nil (by simp) (by simpa using lin)
  refine ⟨bound,?_,(assign_eq _ _ _).2⟩
  unfold Forest
  rw [show (view (w.start i h vs)).entry = h.entry from congrArg Heap.entry start_heap]
  exact roots

-- Ordinary callers must supply the shared graph in addition to the
-- erased arguments. The same old tree may occur more than once.
structure FromBorrow (w : Workers) (i : Nat) (h : Heap) (vs : List Value)
    (sig : Signature) (D : Layout) (Γ : Env) (ns ss : Bank) : Prop where
  good : Good h
  sizes : w.Registered h
  small : BoundedConstants w.defs h.start
  decl : w.fns[i]?.join = some sig
  backed : Backed h ns
  args : Outgoing (w.types i) {heap := h} ns sig.args vs
  shared : ss ⊆ ns
  publicCells : ∀ x ∈ ss, x.privateCell = false
  locals : Locals D (view (w.start i h vs)) ss Γ

theorem FromBorrow.input {sig D Γ ns ss spent} (b : FromBorrow w i h vs sig D Γ ns ss)
    (tuple : Tuple (layout w.defs) h.start ns (sig.args.map erased) vs spent)
    (lin : Linear h.entry spent) : w.Input i h vs sig ns spent [] :=
  ⟨b.decl,b.good,b.sizes,b.small,by simpa using b.backed,tuple,lin⟩

theorem FromBorrow.entry {sig D Γ ns ss} (b : FromBorrow w i h vs sig D Γ ns ss) :
    w.Entry i h vs sig.result := by
  obtain ⟨_,tuple,lin⟩ := b.args
  exact ⟨_,_,_,rfl,b.input tuple lin⟩

theorem FromBorrow.activation {api : Interface} {sig D Γ ns ss cert a}
    (boundary : FromBorrow w i h vs sig D Γ ns ss)
    (acc : localPlan (w.types i) i (w.body i) sig = .ok cert)
    (plan : (w.ctx i).plan = cert.plan) (pop : Populated (w.types i) (w.body i) sig)
    (bindRow : Facts.bindRow {} (w.params i) sig.args = .ok a)
    (dest : attach (w.params i) sig.args [] = some a.roots)
    (code : Program w.abi (w.types i) Γ a [] (tasks ((w.body i).code,(w.body i).last)))
    (regCalls : api.required ⊆ h.sizes) (calls : Calls (layout w.defs) w.abi api (w.ctx i).invoke) :
    (∀ v, ¬ Fails (w.ctx i) (w.body i) (w.start i h vs) (.violation v)) ∧
    ∀ s out, Run (w.ctx i) (w.body i) (w.start i h vs) s out →
      Good s.heap ∧ Frame h s.heap ∧ ∃ bs, Backed s.heap bs ∧ s.heap.sizes = h.sizes ∧
        Bounds s ∧ BoundedConstants w.defs s.heap.start ∧ Handoff (w.types i) sig s bs out := by
  obtain ⟨g,reg,small,hit,back,⟨xs,tuple,lin⟩,sub,pub,locals⟩ := boundary
  obtain ⟨bound,forest,clean⟩ := start_forest (a := a) (w := w) (i := i) dest tuple lin
  obtain ⟨safe,done⟩ := safe_activation (D := D) (ss := ss) (s := w.start i h vs)
    (ns := ns) (ts := w.types i) hit acc plan rfl pop calls
    (by rw [start_heap]; exact g) clean (by rw [start_heap]; exact back) (by rw [start_heap]; exact reg i sig hit)
    (by rw [start_heap]; exact regCalls) (by rw [start_heap]; exact small) bound bindRow code forest sub pub locals
  rw [start_heap] at done
  exact ⟨safe,done⟩

end Workers
end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
