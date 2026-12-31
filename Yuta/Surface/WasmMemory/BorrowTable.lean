import Yuta.Surface.WasmMemory.BorrowBody

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow

def start (f : Body) (h : Heap) (vs : List Value) := assign {heap := h} (List.range f.params) vs

variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}

theorem assign_source (ne : r ∉ ds) :
    eval (assign s ds vs) (.var r) = eval s (.var r) := by
  induction ds generalizing s vs with
  | nil => rfl
  | cons d ds ih =>
    simp at ne
    cases vs with
    | nil => rfl
    | cons x xs =>
      change eval (assign (Path.bind s d x.1 x.2) ds xs) _ = _
      rw [ih ne.2]
      simp [eval,Path.bind,put_ne ne.1]

theorem install {f : Body} {sig : IR.Sig} (checked : Checked D sig f) (w : World h ns)
    (small : Small D h.start) (typed : Values D h.start ns sig.args vs)
    (capture : sig.role = .closure → ∃ v rest, vs = v::rest ∧ Payload D h.start ns v sig.captures) :
    Inside D sig (start f h vs) (tasks (f.code,f.last)) ns := by
  obtain ⟨Γ,bind,code⟩ := checked
  have a : Valid D {heap := h} ns [] :=
    ⟨w,small,fun _ => show 0 < modulus by decide,by simp [Models]⟩
  have b : Valid D (start f h vs) ns Γ := bind.assign a typed
  refine ⟨_,?_,code⟩
  unfold initialFacts
  split <;> try exact b
  next role =>
    obtain ⟨v,rest,rfl,payload⟩ := capture role
    refine ⟨b.world,b.small,b.bounds,?_⟩
    intro fact m
    rcases List.mem_cons.mp m with rfl | m
    · have heap : (start f h (v::rest)).heap = h := (assign_eq _ _ _).1
      have val : eval (start f h (v::rest)) (.var 0) = v := by
        unfold start
        generalize f.params = n at bind ⊢
        cases n with
        | zero =>
          generalize sig.args = ks at bind typed
          cases bind; cases typed
        | succ n =>
          rw [List.range_succ_eq_map]
          change eval (assign (Path.bind {heap := h} 0 v.1 v.2) _ rest) _ = _
          rw [assign_source (by simp)]
          simp [eval,Path.bind]
      simp only [Fact.holds,heap,val]; exact payload
    · exact b.regs fact m

structure Table where
  body : Nat → Body
  info : Nat → IR.Info
  grow : Grow := {}

def Table.ctx (fs : Table) (i : Nat) (prev : Invoke) : Context :=
  ⟨fs.info i,⟨[]⟩,prev,fs.grow⟩

def Table.CheckedAll (fs : Table) (D : Schema) :=
  ∀ i sig, D.signatures[i]? = some sig → Checked D sig (fs.body i)

def finish (prev : Invoke) (id : Nat) (t : State) : Exit → RunM (Heap × List Value)
  | .give ys => .ok (t.heap,ys)
  | .again ys => prev t.heap ⟨id,ys,false⟩
  | .tail req => prev t.heap req

def Runs (fs : Table) (prev : Invoke) (h : Heap) (q : Request) (out : Workers.Outcome) :=
  let f := fs.body q.id
  let s := start f h q.args
  let c := fs.ctx q.id prev
  (∃ why, Fails c f s why ∧ out = .error why) ∨
    ∃ t exit, Run c f s t exit ∧ out = finish prev q.id t exit

-- A finite stack of invokers. The choice of depth need not imply
-- termination. An ordinary closure uses the same rule as a direct call.
inductive Layer (D : Schema) (fs : Table) : Invoke → Prop where
  | zero : Layer D fs (fun _ _ => .error .fuel)
  | more {prev invoke} (smaller : Layer D fs prev)
      (body : ∀ (h : Heap) (q : Request) sig, D.signatures[q.id]? = some sig →
        Runs fs prev h q (invoke h q)) :
      Layer D fs invoke

theorem closed {fs : Table} {invoke : Invoke} (checked : fs.CheckedAll D)
    (layer : Layer D fs invoke) : Contract D invoke := by
  induction layer with
  | zero =>
    intro h ns req output w small input
    exact ⟨(by intro _ e; cases e),(by intro e; cases e)⟩
  | @more prev invoke _ body ih =>
    intro h ns req output w small input
    obtain ⟨sig,hit,rfl,typed,captures⟩ := input
    have inv := install (checked _ _ hit) w small typed captures
    have heap : (start (fs.body req.id) h req.args).heap = h := (assign_eq _ _ _).1
    obtain ⟨Γ,startOk,code⟩ := inv
    have safe := borrow_safe (f := fs.body req.id) (c := fs.ctx req.id prev) ih rfl startOk code
    rcases body h req sig hit with ⟨why,fail,eq⟩ | ⟨t,exit,run,eq⟩
    · rw [eq]; exact safe.1 why fail
    obtain ⟨bs,g,out⟩ := safe.2 t exit run
    rw [heap] at g
    have small' : Small D t.heap.start := by rwa [g.start]
    rw [eq]
    apply Answer.prepend g
    cases exit with
    | give => exact ⟨_,.refl g.toWorld,out⟩
    | tail req => exact ih _ _ req _ g.toWorld small' out
    | again ys =>
      exact ih _ _ ⟨req.id,ys,false⟩ _ g.toWorld small'
        ⟨sig,hit,rfl,out.2,fun e => False.elim (out.1 e)⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
