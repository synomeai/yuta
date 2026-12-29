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
  api : Interface

namespace Workers
variable (w : Workers)

def types (i : Nat) : Types := ⟨w.defs,w.fns,w.captures,(w.ctx i).info⟩
def params (i : Nat) := List.range (w.body i).params
def start (i : Nat) (h : Heap) (vs : List Value) : State :=
  assign {heap := h} (w.params i) vs

structure Checked : Prop where
  code : ∀ i sig, w.fns[i]?.join = some sig → ∃ cert a,
    localPlan (w.types i) i (w.body i) sig = .ok cert ∧ (w.ctx i).plan = cert.plan ∧
    Populated (w.types i) (w.body i) sig ∧
    Facts.bindRow {} (w.params i) sig.args = .ok a ∧
    attach (w.params i) sig.args [] = some a.roots ∧
    Program w.abi (w.types i) [] a [] (tasks ((w.body i).code,(w.body i).last))

def Nested := ∀ i sig, w.fns[i]?.join = some sig →
  Calls (layout w.defs) w.abi w.api (w.ctx i).invoke

-- This boundary permits repeated old roots by Linear. No shared local is
-- dereferenced in a worker checked with an empty environment.
structure Entry (i : Nat) (h : Heap) (vs : List Value) (result : Row) : Prop where
  good : Good h
  sizes : ∀ j sig, w.fns[j]?.join = some sig → (w.ctx j).plan.sizes ⊆ h.sizes
  small : BoundedConstants w.defs h.start
  args : ∃ sig ns, w.fns[i]?.join = some sig ∧ sig.result = result ∧ Backed h ns ∧
    Outgoing (w.types i) {heap := h} ns sig.args vs

variable {w} {i j : Nat} {h t : Heap} {vs ys : List Value} {result : Row}

def After (w : Workers) (i : Nat) (t : Heap) (result : Row) : Exit → Prop
  | .give ys => ∃ ns, Backed t ns ∧ Outgoing (w.types i) {heap := t} ns result ys
  | .again xs => w.Entry i t xs result
  | .tail req => req.indirect = false ∧ w.Entry req.id t req.args result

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

theorem FromBorrow.activation {sig D Γ ns ss cert a}
    (boundary : FromBorrow w i h vs sig D Γ ns ss)
    (acc : localPlan (w.types i) i (w.body i) sig = .ok cert)
    (plan : (w.ctx i).plan = cert.plan) (pop : Populated (w.types i) (w.body i) sig)
    (bindRow : Facts.bindRow {} (w.params i) sig.args = .ok a)
    (dest : attach (w.params i) sig.args [] = some a.roots)
    (code : Program w.abi (w.types i) Γ a [] (tasks ((w.body i).code,(w.body i).last)))
    (calls : Calls (layout w.defs) w.abi w.api (w.ctx i).invoke) :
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
    (by rw [eq]; exact small) bound bindRow code (by
      unfold Forest
      rw [show (view (w.start i h vs)).entry = h.entry from congrArg Heap.entry eq]
      exact forest) sub pub locals
  rw [eq] at done
  exact ⟨safe,done⟩

theorem activation (ok : w.Checked) (nested : w.Nested) (e : w.Entry i h vs result) :
    (∀ v, ¬ Fails (w.ctx i) (w.body i) (w.start i h vs) (.violation v)) ∧
    ∀ s out, Run (w.ctx i) (w.body i) (w.start i h vs) s out →
      Good s.heap ∧ Frame h s.heap ∧ After w i s.heap result out := by
  obtain ⟨g,reg,small,sig,ns,hit,rfl,back,xs,tuple,lin⟩ := e
  obtain ⟨cert,a,acc,plan,pop,bindRow,dest,code⟩ := ok.code i sig hit
  have boundary : FromBorrow w i h vs sig (layout w.defs) [] ns [] :=
    ⟨g,reg,small,hit,back,⟨xs,tuple,lin⟩,by simp,by simp,by simp [Locals]⟩
  obtain ⟨safe,done⟩ := boundary.activation acc plan pop bindRow dest code (nested i sig hit)
  refine ⟨safe,?_⟩
  intro s out run
  obtain ⟨good,frame,bs,placed,sz,_,constants,handoff⟩ := done s out run
  have sizes : ∀ j sig, w.fns[j]?.join = some sig → (w.ctx j).plan.sizes ⊆ s.heap.sizes :=
    fun j sg f => by rw [sz]; exact reg j sg f
  refine ⟨good,frame,?_⟩
  cases out with
  | give => exact ⟨bs,placed,handoff⟩
  | again => exact ⟨good,sizes,constants,sig,bs,hit,rfl,placed,handoff⟩
  | tail =>
    obtain ⟨direct,callee,decl,same,args⟩ := handoff
    exact ⟨direct,good,sizes,constants,callee,bs,decl,same,placed,args⟩

-- A finite prefix of tail transfers. The final activation may still fail,
-- return, or have another outgoing edge.
inductive Chain (w : Workers) (i : Nat) (h : Heap) (vs : List Value) :
    Nat → Heap → List Value → Prop where
  | nil : Chain w i h vs i h vs
  | again {j t ys s} (prev : Chain w i h vs j t ys) {zs}
      (run : Run (w.ctx j) (w.body j) (w.start j t ys) s (.again zs)) :
      Chain w i h vs j s.heap zs
  | tail {j t ys s} (prev : Chain w i h vs j t ys) {req}
      (run : Run (w.ctx j) (w.body j) (w.start j t ys) s (.tail req)) :
      Chain w i h vs req.id s.heap req.args

theorem reached (ok : w.Checked) (nested : w.Nested) (e : w.Entry i h vs result)
    (chain : Chain w i h vs j t ys) : Frame h t ∧ w.Entry j t ys result := by
  induction chain with
  | nil => exact ⟨.refl _,e⟩
  | again _ run ih =>
    obtain ⟨_,frame,next⟩ := (activation ok nested ih.2).2 _ _ run
    exact ⟨ih.1.trans frame,next⟩
  | tail _ run ih =>
    obtain ⟨_,frame,_,next⟩ := (activation ok nested ih.2).2 _ _ run
    exact ⟨ih.1.trans frame,next⟩

theorem safe_chain (ok : w.Checked) (nested : w.Nested) (e : w.Entry i h vs result)
    (chain : Chain w i h vs j t ys) :
    (∀ v, ¬ Fails (w.ctx j) (w.body j) (w.start j t ys) (.violation v)) ∧
    ∀ s zs, Run (w.ctx j) (w.body j) (w.start j t ys) s (.give zs) →
      Good s.heap ∧ Frame h s.heap ∧ ∃ ns, Backed s.heap ns ∧
        Outgoing (w.types j) s ns result zs := by
  obtain ⟨frame,here⟩ := reached ok nested e chain
  obtain ⟨safe,done⟩ := activation ok nested here
  refine ⟨safe,?_⟩
  intro s zs run
  obtain ⟨good,last,reply⟩ := done s _ run
  exact ⟨good,frame.trans last,reply⟩

-- With an empty ABI no nested call rule can be used. The interpreter
-- installs an unused fallback for Invoke, which is total up to traps.
def unused : Invoke := fun h _ => .error (.trap h)

theorem tail_only (empty : w.abi = {}) (fallback : ∀ k, (w.ctx k).invoke = unused) :
    w.Nested := by
  intro k sig _
  rw [empty,fallback]
  apply Calls.empty
  constructor
  · constructor <;> intros <;> contradiction
  · intro _ _ _ _ _ e; contradiction
  · intros; contradiction
  · intros; exact .inr ⟨_,rfl⟩
  · intros; contradiction

theorem safe_closed (ok : w.Checked) (empty : w.abi = {})
    (fallback : ∀ k, (w.ctx k).invoke = unused)
    (e : w.Entry i h vs result) (chain : Chain w i h vs j t ys) :
    (∀ v, ¬ Fails (w.ctx j) (w.body j) (w.start j t ys) (.violation v)) ∧
    ∀ s zs, Run (w.ctx j) (w.body j) (w.start j t ys) s (.give zs) →
      Good s.heap ∧ Frame h s.heap ∧ ∃ ns, Backed s.heap ns ∧
        Outgoing (w.types j) s ns result zs :=
  safe_chain ok (tail_only empty fallback) e chain

end Workers
end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
