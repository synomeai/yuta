import Yuta.Surface.WasmMemory.MultiSound
import Yuta.Surface.WasmMemory.Body

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

variable {ts : Types} {ns ss : Bank} {s t : State} {ms : List Phase}
  {c : Context} {api : Interface} {D : Layout} {a b : Facts} {Γ : Env} {abi : Targets}
  {id : Nat} {f : Body} {sig : Signature} {cert : Certificate} {out : Exit}

-- A return gives the caller the result row. A tail edge hands a whole
-- argument row to a callee whose result agrees with the current caller.
def Outgoing (ts : Types) (s : State) (ns : Bank) (row : Row) (vs : List Value) :=
  ∃ xs, Tuple (layout ts.defs) s.heap.start ns (row.map erased) vs xs ∧ Linear s.heap.entry xs

def Handoff (ts : Types) (sig : Signature) (s : State) (ns : Bank) : Exit → Prop
  | .give vs => Outgoing ts s ns sig.result vs
  | .again vs => Outgoing ts s ns sig.args vs
  | .tail req => req.indirect = false ∧ ∃ callee, ts.fns[req.id]?.join = some callee ∧
      callee.result = sig.result ∧ Outgoing ts s ns callee.args req.args

theorem Program.final_nd {k : List Task} {last : Last}
    (prog : Program abi ts Γ a ms k) (eq : k = [.last last]) (fin : Finish s last out) :
    (a.roots.map Prod.fst).Nodup := by
  induction prog <;> cases eq
  all_goals first | assumption | solve | cases fin | apply_assumption <;> rfl

theorem finish_move {args : List Operand}
    (ok : finish ts a sig.result id args = .ok b) :
    ∃ callee, ts.fns[id]?.join = some callee ∧ callee.result = sig.result ∧
      move ts.defs a callee.args args = .ok b := by
  unfold finish at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨_,by assumption,eq_of_beq (by assumption),ok⟩

theorem handoff {last : Last} {logs : List (List Event)}
    (self : ts.fns[id]?.join = some sig)
    (sched : Schedule ⟨ts,id,sig.result,logs⟩ a [.last last])
    (inv : mark abi D ts a [.last last] (view s) ns) (fin : Finish s last out) :
    Handoff ts sig s ns out := by
  obtain ⟨small,words,_,_,prog,res⟩ := inv
  have nd := prog.final_nd rfl fin
  obtain ⟨_,roots,sub,lin⟩ := res.forest
  have send : ∀ {row args b}, move ts.defs a row args = .ok b →
      Outgoing ts s ns row (args.map (eval s)) := by
    intro row args b ok
    obtain ⟨xs,ys,tuple,_,p⟩ := move_args small words ok nd roots sub
    rw [show eval s = arg (view s) by funext op; cases op <;> rfl]
    exact ⟨xs,tuple,(List.pairwise_append.mp (linear_perm p lin)).1⟩
  cases sched with
  | branch => cases fin
  | last ok =>
    cases fin with
    | give => exact send ok
    | again =>
      obtain ⟨callee,hit,_,mv⟩ := finish_move (ts := ts) (sig := sig) (id := id) ok
      rw [self] at hit; cases hit; exact send mv
    | @tail j xs =>
      obtain ⟨callee,hit,same,mv⟩ := finish_move (ts := ts) (sig := sig) (id := j) ok
      exact ⟨rfl,callee,hit,same,send mv⟩
    | indirect => contradiction

theorem safe_activation (self : ts.fns[id]?.join = some sig)
    (accepted : localPlan ts id f sig = .ok cert)
    (planEq : c.plan = cert.plan) (info : c.info = ts.info) (pop : Populated ts f sig)
    (calls : Calls (layout ts.defs) abi api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = []) (back : Backed s.heap ns)
    (reg : c.plan.sizes ⊆ s.heap.sizes) (regCalls : api.required ⊆ s.heap.sizes)
    (constants : BoundedConstants ts.defs s.heap.start)
    (words : Bounds s) (bindRow : Facts.bindRow {} (List.range f.params) sig.args = .ok a)
    (code : Program abi ts Γ a [] (tasks (f.code,f.last)))
    (input : Forest ts.defs (view s) a ns) (shared : ss ⊆ ns)
    (publicCells : ∀ x ∈ ss, x.privateCell = false)
    (locals : Locals D (view s) ss Γ) :
    (∀ fault, ¬ Fails c f s (.violation fault)) ∧
    ∀ t out, Run c f s t out → Good t.heap ∧ Frame s.heap t.heap ∧
      ∃ bs, Backed t.heap bs ∧ t.heap.sizes = s.heap.sizes ∧ Bounds t ∧
        BoundedConstants ts.defs t.heap.start ∧ Handoff ts sig t bs out := by
  refine ⟨fun _ => safe_body accepted planEq info pop calls entry clean back reg regCalls constants words
    bindRow code input shared publicCells locals,?_⟩
  intro t out run
  obtain ⟨g,frame,_⟩ := body_safe accepted planEq info entry clean calls.success calls.unpack run
  obtain ⟨last,steps,fin⟩ := run
  have start : Corresponds c (along ts f sig (mark abi D ts)) a (tasks (f.code,f.last)) s ns :=
    ⟨⟨entry,by simp [Ready,clean]⟩,⟨.start bindRow,constants,words,_,_,code,ss,[],locals,.nil,
      shared,publicCells,by simp,input⟩,back,reg⟩
  have sched := schedule_at accepted (.start bindRow)
  obtain ⟨_,bs,sz,_,tail,inv⟩ := walk (derived accepted planEq pop info calls) calls.toCallEffects
    regCalls steps (.start bindRow) sched start
  exact ⟨g,frame,bs,inv.placed,sz,inv.assigned.2.2.1,inv.assigned.2.1,
    handoff self tail inv.assigned.2 fin⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
