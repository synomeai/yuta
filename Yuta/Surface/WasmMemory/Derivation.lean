import Yuta.Surface.WasmMemory.CallSite
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool
variable {h t u : Heap} {ns bs cs extra spent gained : Bank} {s z : State}
  {ts : Types} {a b : Facts} {abi : Targets} {c : Context} {k l : List Task}
  {p : UnpackTable} {w : Workers} {i : Nat} {sig : Signature} {vs ys : List Value}

namespace Workers

noncomputable def localContext (w : Workers) (p : UnpackTable) (i : Nat) : Context :=
  {w.ctx i with invoke := p.invoke}

inductive Point where
  | enter (i : Nat) (heap : Heap) (args : List Value)
  | run (i : Nat) (state : State) (code : List Task)

abbrev Outcome := RunM (Heap × List Value)

-- No typing or safety premises occur in the execution relation. Only the
-- explicit call rules can step through a direct call. A finite prefix
-- may run out of fuel before executing its next instruction.
inductive Eval (w : Workers) (p : UnpackTable) : Point → Outcome → Type where
  | enter {i h vs out}
      (body : Eval w p (.run i (w.start i h vs) (tasks ((w.body i).code,(w.body i).last))) out) :
      Eval w p (.enter i h vs) out
  | step {i s k z l out} (one : Step (w.localContext p i) s k z l)
      (rest : Eval w p (.run i z l) out) : Eval w p (.run i s k) out
  | stop {i s k why} (fail : Stops (w.localContext p i) s k why)
      (localFailure : ∀ ds j args l, k ≠ .ins (.call ds j args)::l) : Eval w p (.run i s k) (.error why)
  | give {i s e ys} (last : Finish s e (.give ys)) :
      Eval w p (.run i s [.last e]) (.ok (s.heap,ys))
  | again {i s e vs out} (last : Finish s e (.again vs))
      (next : Eval w p (.enter i s.heap vs) out) : Eval w p (.run i s [.last e]) out
  | tail {i s e req out} (last : Finish s e (.tail req)) (direct : req.indirect = false)
      (next : Eval w p (.enter req.id s.heap req.args) out) : Eval w p (.run i s [.last e]) out
  | call {i s ds id args l h ys out}
      (nested : Eval w p (.enter id s.heap (args.map (eval s))) (.ok (h,ys)))
      (rest : Eval w p (.run i (resumeAt s ds h ys) l) out) :
      Eval w p (.run i s (.ins (.call ds id args)::l)) out
  | propagate {i s ds id args l why}
      (nested : Eval w p (.enter id s.heap (args.map (eval s))) (.error why)) :
      Eval w p (.run i s (.ins (.call ds id args)::l)) (.error why)
  | fuel {q} : Eval w p q (.error .fuel)

-- An environment only lists shared parameters that the body will
-- dereference. This condition concerns values at actual entries, not
-- successful execution, ownership transfer, or the resulting ledger.
def SharedArgs (env : Nat → Env) (ss : Bank) {q out} (ev : Eval w p q out) : Prop :=
  match ev with
  | @Eval.enter _ _ j t args _ body =>
    Locals w.dataLayout (view (w.start j t args)) ss (env j) ∧ SharedArgs env ss body
  | .step _ rest | .again _ rest | .tail _ _ rest | .propagate rest => SharedArgs env ss rest
  | .call child rest => SharedArgs env ss child ∧ SharedArgs env ss rest
  | .stop .. | .give .. | .fuel => True

theorem shared_nil {q out} (ev : Eval w p q out) : SharedArgs (fun _ => []) [] ev := by
  induction ev <;> simp_all [SharedArgs,Locals]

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

structure Inside (w : Workers) (p : UnpackTable) (i : Nat) (s : State) (k : List Task)
    (sig : Signature) (a : Facts) (ns extra : Bank) : Prop where
  decl : w.fns[i]?.join = some sig
  safe : Safe (w.localContext p i) s
  sizes : w.Registered s.heap
  backed : Backed s.heap (ns ++ extra)
  reach : At (w.types i) (w.body i) sig a k
  assigned : mark w.abi w.dataLayout (w.types i) a k (view s) ns

def Allowed (why : Stop) := (∀ v, why ≠ .violation v) ∧ why ≠ .unsupported

def ReturnedTo (w : Workers) (h : Heap) (ns spent extra : Bank) (row : Row) :
    Outcome → Prop
  | .error why => Allowed why
  | .ok (t,ys) => Reply w.defs h ns spent extra row t ys

def Done (w : Workers) (h : Heap) (ns extra : Bank) (row : Row) : Outcome → Prop
  | .error why => Allowed why
  | .ok (t,ys) => ∃ bs gained, Flow h ns t bs ∧ Backed t (bs ++ extra) ∧
      Tuple (layout w.defs) t.start bs (row.map erased) ys gained ∧ Linear t.entry gained

def Sound (w : Workers) (p : UnpackTable) (ss : Bank) (q : Point) (out : Outcome) :=
  match q with
  | .enter i h vs => ∀ sig ns spent extra, w.Input i h vs sig ns spent extra → ss ⊆ ns →
      w.ReturnedTo h ns spent extra sig.result out
  | .run i s k => ∀ sig a ns extra, w.Inside p i s k sig a ns extra → ss ⊆ ns →
      w.Done s.heap ns extra sig.result out

variable {row : Row} {out : Outcome}

theorem Done.prepend (first : Flow h ns t bs) (rest : w.Done t bs extra row out) :
    w.Done h ns extra row out := by
  cases out with
  | error => exact rest
  | ok pair =>
    obtain ⟨u,zs⟩ := pair
    obtain ⟨_,_,flow,back,output,lin⟩ := rest
    exact ⟨_,_,first.trans flow,back,output,lin⟩

theorem ReturnedTo.done (reply : w.ReturnedTo h ns spent extra row out) :
    w.Done h ns extra row out := by
  cases out with
  | error => exact reply
  | ok pair =>
    obtain ⟨u,zs⟩ := pair
    obtain ⟨_,_,flow,back,output,ex⟩ := Reply.witness reply
    exact ⟨_,_,flow,back,output,by rw [flow.frame.entry]; exact ex.linear⟩

theorem start_heap : (w.start i h vs).heap = h := (assign_eq _ _ _).1

theorem CheckedFor.prepare {env ss} (table : w.CheckedFor env)
    (pub : ∀ x ∈ ss, Cell.privateCell x = false)
    (locals : Locals w.dataLayout (view (w.start i h vs)) ss (env i)) (input : w.Input i h vs sig ns spent extra)
    (inc : ss ⊆ ns) :
    ∃ a bank rest, w.Inside p i (w.start i h vs) (tasks ((w.body i).code,(w.body i).last))
        sig a bank (rest ++ extra) ∧ ss ⊆ bank ∧ (bank ++ rest).Perm ns ∧
        (∀ x ∈ bank, x ∈ spent ∨ x.privateCell = false) := by
  obtain ⟨decl,g,reg,small,back,args,lin⟩ := input
  obtain ⟨_,a,_,_,_,bind,dest,code⟩ := table.code i sig decl
  obtain ⟨bank,rest,perm,only,sub,publicBank,placed⟩ := protect back args.present
  have zero : Bounds ({heap := h} : State) := fun _ => show 0 < modulus by decide
  obtain ⟨bound,forest⟩ := install (defs := w.defs) zero dest (rebase args sub) (.nil)
    (by simp) (by simpa using lin)
  have ent : (view (w.start i h vs)).entry = h.entry := congrArg Heap.entry start_heap
  have fs : Forest w.defs (view (w.start i h vs)) a bank := by
    unfold Forest; rw [ent]; exact forest
  have clean : (w.start i h vs).tickets = [] := (assign_eq _ _ _).2
  have shared : ss ⊆ bank := fun x m => publicBank x (inc m) (pub x m)
  have entry : w.Inside p i (w.start i h vs) (tasks ((w.body i).code,(w.body i).last))
      sig a bank (rest ++ extra) :=
    ⟨decl,⟨by rw [start_heap]; exact g,by simp [Ready,clean]⟩,by rw [start_heap]; exact reg,
      by rw [start_heap]; exact placed,.start bind,
      by simp only [view,start_heap]; exact small,bound,env i,[],code,ss,[],locals,
      .nil,shared,pub,by simp,fs⟩
  exact ⟨a,bank,rest,entry,shared,perm,only⟩

theorem CheckedFor.enter {env ss} (table : w.CheckedFor env)
    (pub : ∀ x ∈ ss, Cell.privateCell x = false)
    (locals : Locals w.dataLayout (view (w.start i h vs)) ss (env i)) (input : w.Input i h vs sig ns spent extra)
    (inc : ss ⊆ ns) (body : w.Sound p ss (.run i (w.start i h vs) (tasks ((w.body i).code,(w.body i).last))) out) :
    w.ReturnedTo h ns spent extra sig.result out := by
  obtain ⟨a,bank,rest,entry,shared,perm,only⟩ := table.prepare (p := p) pub locals input inc
  have done := body sig a bank _ entry shared
  rw [start_heap] at done
  cases out with
  | error => exact done
  | ok pair =>
    obtain ⟨u,zs⟩ := pair
    obtain ⟨_,_,flow,full,output,linear⟩ := done
    exact restore perm only flow full output linear

end Workers

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
