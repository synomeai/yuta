import Yuta.Surface.WasmMemory.Exits

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

-- Ordinary entries are absent from the signature array. Every declared
-- index has one body and uses the same numbering for its tail edges.
structure Workers where
  defs : Shapes
  fns : Array (Option Signature)
  captures : Array (Option Row)
  body : Nat → Body
  ctx : Nat → Context
  abi : Targets
  sharedField : String → Nat → Nat → Option String := fun _ _ _ => none

namespace Workers
variable (w : Workers)

def dataLayout : Layout := ⟨w.defs,w.sharedField⟩

def types (i : Nat) : Types := ⟨w.defs,w.fns,w.captures,(w.ctx i).info⟩
def params (i : Nat) := List.range (w.body i).params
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

-- This boundary permits repeated old roots by Linear. No shared local is
-- dereferenced in a worker checked with an empty environment.
structure Entry (i : Nat) (h : Heap) (vs : List Value) (result : Row) : Prop where
  good : Good h
  sizes : ∀ j sig, w.fns[j]?.join = some sig → (w.ctx j).plan.sizes ⊆ h.sizes
  small : BoundedConstants w.defs h.start
  args : ∃ sig ns, w.fns[i]?.join = some sig ∧ sig.result = result ∧ Backed h ns ∧
    Outgoing (w.types i) {heap := h} ns sig.args vs

variable {w} {i j : Nat} {h t : Heap} {vs ys : List Value} {result : Row}

-- Ordinary callers must supply the shared graph in addition to the
-- erased arguments. The same old tree may occur more than once.
structure FromBorrow (w : Workers) (i : Nat) (h : Heap) (vs : List Value)
    (sig : Signature) (D : Layout) (Γ : Env) (ns ss : Bank) : Prop where
  good : Good h
  sizes : ∀ j sg, w.fns[j]?.join = some sg → (w.ctx j).plan.sizes ⊆ h.sizes
  small : BoundedConstants w.defs h.start
  decl : w.fns[i]?.join = some sig
  backed : Backed h ns
  args : Outgoing (w.types i) {heap := h} ns sig.args vs
  shared : ss ⊆ ns
  publicCells : ∀ x ∈ ss, x.privateCell = false
  locals : Locals D (view (w.start i h vs)) ss Γ

theorem FromBorrow.entry {sig D Γ ns ss} (b : FromBorrow w i h vs sig D Γ ns ss) :
    w.Entry i h vs sig.result :=
  ⟨b.good,b.sizes,b.small,sig,ns,b.decl,rfl,b.backed,b.args⟩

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
  have zero : Bounds ({heap := h} : State) := fun _ => show 0 < modulus by decide
  obtain ⟨bound,forest⟩ := install (defs := w.defs) zero dest tuple (.nil)
    (by simp) (by simpa using lin)
  have eq : (w.start i h vs).heap = h := (assign_eq _ _ _).1
  have clean : (w.start i h vs).tickets = [] := (assign_eq _ _ _).2
  obtain ⟨safe,done⟩ := safe_activation (D := D) (ss := ss) (s := w.start i h vs)
    (ns := ns) (ts := w.types i) hit acc plan rfl pop calls
    (by rw [eq]; exact g) clean (by rw [eq]; exact back) (by rw [eq]; exact reg i sig hit)
    (by rw [eq]; exact regCalls) (by rw [eq]; exact small) bound bindRow code (by
      unfold Forest
      rw [show (view (w.start i h vs)).entry = h.entry from congrArg Heap.entry eq]
      exact forest) sub pub locals
  rw [eq] at done
  exact ⟨safe,done⟩

-- Used by isolated projections, whose code has no call instructions.
def unused : Invoke := fun _ _ => .error .unsupported

end Workers
end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
