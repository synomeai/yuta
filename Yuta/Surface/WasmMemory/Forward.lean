import Yuta.Surface.WasmMemory.BorrowShared

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Workers
open Pool

variable {w : Workers} {env : Nat → Env} {i j n : Nat} {s t : State}
  {ss ns extra : Bank} {k l : List Task} {args : List Operand} {ds : List Nat}
  {p : UnpackTable} {sig : Signature} {a : Facts} {h : Heap}

-- Only shared inputs used for reads are threaded. Positions can change.
def passes (w : Workers) (env : Nat → Env) (i j : Nat) (args : List Operand) :=
  (env j).all fun (d,key) => d < (w.body j).params && match args[d]? with
    | some (.var r) => (env i).contains (r,key)
    | _ => false

def apart (env : Nat → Env) (i : Nat) (ds : List Nat) :=
  (env i).all fun x => !ds.contains x.1

def checkFlow (w : Workers) (env : Nat → Env) (i : Nat) : Nat → List Task → Bool
  | 0,_ => false
  | n+1,.ins (.set d _)::l => apart env i [d] && checkFlow w env i n l
  | n+1,.join ds _::l | n+1,.ins (.callPtr ds ..)::l =>
    apart env i ds && checkFlow w env i n l
  | n+1,.ins (.call ds j xs)::l =>
    passes w env i j xs && apart env i ds && checkFlow w env i n l
  | n+1,.ins (.switch _ cs ds)::l =>
    cs.all fun (code,ys) => checkFlow w env i n (code.map Task.ins ++ .join ds ys :: l)
  | _+1,[.last (.give _)] => true
  | _+1,[.last (.again xs)] => passes w env i i xs
  | _+1,[.last (.call j xs)] => passes w env i j xs
  | n+1,[.last (.switch _ cs)] => cs.all fun block => checkFlow w env i n (tasks block)
  | _,_ => false

def Forward (w : Workers) (env : Nat → Env) :=
  ∀ i sig, w.fns[i]?.join = some sig →
    ∃ n, checkFlow w env i n (tasks ((w.body i).code,(w.body i).last)) = true

def Reads (w : Workers) (env : Nat → Env) (ss : Bank) (i : Nat) (s : State) :=
  Locals w.dataLayout (view s) ss (env i)

def Tracked (w : Workers) (env : Nat → Env) (ss : Bank) (i : Nat) (s : State) (k : List Task) :=
  Reads w env ss i s ∧ ∃ n, checkFlow w env i n k = true

theorem Reads.send (read : Reads w env ss i s) (pass : passes w env i j args = true) :
    Reads w env ss j (w.start j s.heap (args.map (eval s))) := by
  intro d key m
  have hit := List.all_eq_true.mp pass (d,key) m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨lt,src⟩ := hit
  cases e : args[d]? with
  | none => simp [e] at src
  | some op =>
    cases op with
    | const => simp [e] at src
    | var r =>
      have mem : (r,key) ∈ env i := by simpa [e] using src
      have eq : eval (w.start j s.heap (args.map (eval s))) (.var d) = eval s (.var r) :=
        Borrow.assigned (i := d) (s := {heap := s.heap}) (ds := List.range (w.body j).params)
          List.nodup_range (by rw [List.getElem?_eq_getElem (by simpa using lt)]; simp) (by simp [e])
      simp only [eval,Prod.ext_iff] at eq
      simp only [view,start_heap,eq.1,eq.2]
      exact read r key mem

theorem off {r key} (ok : apart env i ds = true) (m : (r,key) ∈ env i) : r ∉ ds := by
  simpa using List.all_eq_true.mp ok (r,key) m

theorem set_off {c : Context} {d e r} (ok : setExp c s d e = .ok t) (ne : r ≠ d) :
    eval t (.var r) = eval s (.var r) := by
  cases e with
  | load8 => contradiction
  | bin => simp only [setExp] at ok; split at ok <;> cases ok <;> simp [eval,Path.bind,put_ne ne]
  | make =>
    simp only [setExp,build,next] at ok
    split at ok <;> cases ok <;> simp [eval,Path.bind,barrier,put_ne ne]
  | tag x =>
    cases x with
    | const => contradiction
    | var =>
      simp only [setExp,openTag,next] at ok
      split at ok <;> cases ok <;> simp [eval,afterTag,Path.bind,put_ne ne]
  | load x =>
    cases x with
    | const => contradiction
    | var =>
      simp only [setExp,next] at ok
      split at ok <;> try contradiction
      split at ok <;> cases ok <;> simp [eval,Path.bind,put_ne ne]

theorem call_off {c : Context} {q root r} (ok : call c s ds q root = .ok t) (ne : r ∉ ds) :
    eval t (.var r) = eval s (.var r) := by
  simp only [call,next] at ok
  split at ok <;> try contradiction
  next u ys _ =>
    split at ok <;> cases ok
    exact Borrow.assign_source (s := {barrier s with heap := u}) (vs := ys) ne

theorem Reads.keep (read : Reads w env ss i s) (start : t.heap.start = s.heap.start)
    (same : ∀ r key, (r,key) ∈ env i → eval t (.var r) = eval s (.var r)) :
    Reads w env ss i t :=
  Locals.keep read start fun r k m => Prod.ext_iff.mp (same r k m)

theorem Tracked.step {c : Context} (tr : Tracked w env ss i s k)
    (one : Step c s k t l) (start : t.heap.start = s.heap.start) :
    Tracked w env ss i t l := by
  obtain ⟨read,n,ok⟩ := tr
  cases n with
  | zero => contradiction
  | succ n =>
    cases one with
    | set eq =>
      obtain ⟨ne,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨read.keep start (fun r key m => set_off eq (by simpa using off ne m)),n,rest⟩
    | direct eq =>
      obtain ⟨ne,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨read.keep start (fun r key m => call_off eq (off (Bool.and_eq_true_iff.mp ne).2 m)),n,rest⟩
    | indirect _ eq =>
      obtain ⟨ne,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨read.keep start (fun r key m => call_off eq (off ne m)),n,rest⟩
    | join =>
      obtain ⟨ne,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨read.keep start (fun r key m => Borrow.assign_source (off ne m)),n,rest⟩
    | @choose x cs ds code ys l hit =>
      refine ⟨read.keep start (by intros; cases x <;> rfl),n,?_⟩
      exact List.all_eq_true.mp ok (code,ys) (List.mem_of_getElem? hit)
    | @endCase x cs b hit =>
      refine ⟨read.keep start (by intros; cases x <;> rfl),n,?_⟩
      exact List.all_eq_true.mp ok b (List.mem_of_getElem? hit)

def Sources (w : Workers) (p : UnpackTable) (env : Nat → Env) (ss : Bank) : Point → Prop
  | .enter i h vs => Reads w env ss i (w.start i h vs) ∧
      ∃ sig ns spent extra, w.Input i h vs sig ns spent extra ∧ ss ⊆ ns
  | .run i s k => Tracked w env ss i s k ∧
      ∃ sig a ns extra, w.Inside p i s k sig a ns extra ∧ ss ⊆ ns

theorem Tracked.site (tr : Tracked w env ss i s (.ins (.call ds j args)::l)) :
    Reads w env ss j (w.start j s.heap (args.map (eval s))) ∧
    ∀ (u : Heap) ys, u.start = s.heap.start → Tracked w env ss i (resumeAt s ds u ys) l := by
  obtain ⟨read,n,ok⟩ := tr
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨prev,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pass,ne⟩ := Bool.and_eq_true_iff.mp prev
    refine ⟨read.send pass,fun u ys st => ⟨read.keep (by rw [resume_heap,st]) ?_,n,rest⟩⟩
    intro r key m
    exact Borrow.assign_source (s := {barrier s with heap := u}) (vs := ys) (off ne m)

theorem child (tr : Tracked w env ss i s (.ins (.call ds j args)::l))
    (inv : w.Inside p i s (.ins (.call ds j args)::l) sig a ns extra) (inc : ss ⊆ ns) :
    Sources w p env ss (.enter j s.heap (args.map (eval s))) := by
  obtain ⟨constants,words,_,_,code,res⟩ := inv.assigned
  obtain ⟨_,_,_,hit,_,tuple,linear,_⟩ := Multi.site (extra := extra) code rfl
    constants words res inv.safe.1 (front inv.backed)
  exact ⟨tr.site.1,_,ns,_,extra,⟨hit,inv.safe.1,inv.sizes,constants,inv.backed,tuple,linear⟩,inc⟩

theorem forward {q out} (table : w.CheckedFor env) (route : w.Forward env)
    (valid : p.Valid w.abi) (pub : ∀ x ∈ ss, x.privateCell = false)
    (ev : Eval w p q out) (start : Sources w p env ss q) : SharedArgs env ss ev := by
  induction ev with
  | enter _ ih =>
    obtain ⟨read,_,_,_,_,input,inc⟩ := start
    obtain ⟨_,_,_,inv,shared,_⟩ := table.prepare (p := p) pub read input inc
    exact ⟨read,ih ⟨⟨read,route _ _ input.decl⟩,_,_,_,_,inv,shared⟩⟩
  | step one _ ih =>
    obtain ⟨tr,_,_,_,_,inv,inc⟩ := start
    obtain ⟨_,_,flow,next⟩ := inv.step table valid one
    exact ih ⟨tr.step one flow.start,_,_,_,_,next,flow.shared inc pub⟩
  | stop | give | fuel => trivial
  | again last _ ih =>
    cases last
    obtain ⟨⟨read,n,ok⟩,_,_,_,_,inv,inc⟩ := start
    obtain ⟨xs,tuple,lin⟩ := inv.close table .again
    cases n with
    | zero => contradiction
    | succ => exact ih ⟨read.send ok,_,_,xs,_,⟨inv.decl,inv.safe.1,inv.sizes,inv.assigned.1,
        inv.backed,tuple,lin⟩,inc⟩
  | tail last direct _ ih =>
    cases last with
    | indirect get =>
      unfold request at get; split at get <;> cases get; contradiction
    | tail =>
      obtain ⟨⟨read,n,ok⟩,_,_,_,_,inv,inc⟩ := start
      obtain ⟨_,_,hit,_,xs,tuple,lin⟩ := inv.close table .tail
      cases n with
      | zero => contradiction
      | succ => exact ih ⟨read.send ok,_,_,xs,_,⟨hit,inv.safe.1,inv.sizes,inv.assigned.1,
          inv.backed,tuple,lin⟩,inc⟩
  | call ev _ nested rest =>
    obtain ⟨tr,_,_,_,_,inv,inc⟩ := start
    have reads := nested (child tr inv inc)
    obtain ⟨_,_,flow,next⟩ := inv.nested inc (sound_shared table valid ev pub reads)
    exact ⟨reads,rest ⟨tr.site.2 _ _ flow.start,_,_,_,_,next,flow.shared inc pub⟩⟩
  | propagate _ ih =>
    obtain ⟨tr,_,_,_,_,inv,inc⟩ := start
    exact ih (child tr inv inc)

theorem forwarded {vs out} (table : w.CheckedFor env) (route : w.Forward env)
    (valid : p.Valid w.abi)
    (boundary : w.FromBorrow i h vs sig w.dataLayout (env i) ns ss)
    (ev : Eval w p (.enter i h vs) out) :
    (∀ why, out = .error why → Allowed why) ∧ ∃ spent,
      Tuple (layout w.defs) h.start ns (sig.args.map erased) vs spent ∧
      ∀ t ys, out = .ok (t,ys) → Reply w.defs h ns spent [] sig.result t ys := by
  obtain ⟨xs,args,lin⟩ := boundary.args
  apply boundary.composed table valid ev
  exact forward table route valid boundary.publicCells ev
    ⟨boundary.locals,sig,ns,xs,[],⟨boundary.decl,boundary.good,boundary.sizes,boundary.small,
      by simpa using boundary.backed,args,lin⟩,boundary.shared⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Workers
