import Yuta.Surface.WasmMemory.Derivation
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool
variable {h t u : Heap} {ns bs cs extra spent gained : Bank} {s z : State}
  {ts : Types} {a b : Facts} {abi : Targets} {c : Context} {k l : List Task}
  {p : UnpackTable} {w : Workers} {i : Nat} {sig : Signature} {vs ys : List Value}

namespace Workers
variable {out : Outcome} {env : Nat → Env} {ss : Bank}

theorem Inside.step (table : w.CheckedFor env) (valid : p.Valid w.abi)
    (inv : w.Inside p i s k sig a ns extra) (one : Step (w.localContext p i) s k z l) :
    ∃ b bs, Flow s.heap ns z.heap bs ∧ w.Inside p i z l sig b bs extra := by
  obtain ⟨cert,_,acc,plan,pop,_⟩ := table.code _ _ inv.decl
  have calls := valid.calls w.defs
  have ty := derived (D := w.dataLayout) (c := w.localContext p i) acc plan pop rfl calls
  have atStep := inv.reach
  have assigned : along (w.types i) (w.body i) sig
      (mark w.abi w.dataLayout (w.types i)) a k (view s) ns := ⟨atStep,inv.assigned⟩
  have sh := ty.shape assigned
  obtain ⟨b,auditOk,_⟩ := schedule_next (schedule_at acc atStep) one
  obtain ⟨receipt,ans,_⟩ := transfer_bank calls.toCallEffects inv.safe.1
    (front inv.backed) (by simp [UnpackTable.interface]) sh.operands one auditOk
  have next := ty.transfer assigned inv.safe (front inv.backed) one auditOk ans
  obtain ⟨es,m,sub⟩ := prefix_log pop (schedule_at acc next.1) next.1
  obtain ⟨_,_,_,_,validate⟩ := done_plan acc
  have recd : Recorded (w.ctx i).plan b := by
    rw [plan]
    exact ⟨fun v hit => no_site (cert := cert) (v := v) m (sub hit),
      fun _ hit => (validate_site validate m (sub hit)).2⟩
  obtain ⟨flow,back⟩ := local_flow valid rfl inv.safe inv.backed sh one auditOk recd receipt
  exact ⟨b,_,flow,inv.decl,(step_effect calls.success inv.safe one).1,
    by unfold Registered; rw [flow.sizes]; exact inv.sizes,back,next.1,next.2⟩

theorem Inside.excludes (table : w.CheckedFor env) (valid : p.Valid w.abi)
    (inv : w.Inside p i s k sig a ns extra) {why}
    (fail : Stops (w.localContext p i) s k why)
    (localOnly : ∀ ds j args l, k ≠ .ins (.call ds j args)::l) : Allowed why ∧ why ≠ .fuel := by
  obtain ⟨cert,_,acc,plan,pop,_⟩ := table.code _ _ inv.decl
  have calls := valid.calls w.defs
  have ty := derived (D := w.dataLayout) (c := w.localContext p i) acc plan pop rfl calls
  have reach := inv.reach
  suffices (∀ v, why ≠ .violation v) ∧ (why ≠ .unsupported ∧ why ≠ .fuel) from ⟨⟨this.1,this.2.1⟩,this.2.2⟩
  constructor
  case right =>
    constructor <;> intro eq <;> subst why <;> (
    have sched := schedule_at acc reach
    have sh := ty.shape (show along (w.types i) (w.body i) sig
      (mark w.abi w.dataLayout (w.types i)) a k (view s) ns from ⟨reach,inv.assigned⟩)
    cases fail with
    | @set v e l _ bad =>
      cases sched with
      | atom ok =>
        cases e with
        | load8 => contradiction
        | bin => simp only [setExp] at bad; split at bad <;> cases bad
        | make => simp only [setExp,build,next] at bad; split at bad <;> cases bad
        | tag x =>
          cases x with
          | const => contradiction
          | var => simp only [setExp,openTag,next] at bad; split at bad <;> cases bad
        | load x =>
          cases x with
          | const => contradiction
          | var =>
            simp only [setExp,next] at bad
            split at bad <;> try cases bad
            split at bad <;> cases bad
    | direct => exact localOnly _ _ _ _ rfl
    | header bad | tail bad => unfold request at bad; split at bad <;> cases bad
    | @indirect ds r xs l req _ get bad =>
      cases sched with
      | atom ok =>
        obtain ⟨_,_,_,root,_⟩ := scan_ptr ok
        obtain ⟨_,tree,sub,cur⟩ := sh.forest.get root
        generalize eq : (view s).val r = q at tree
        cases tree with
        | @closure _ x j data children words own ch =>
          have m : x ∈ ns := sub (by simp)
          have ref : Ref (view s) r x := ⟨eq.symm,cur x children rfl⟩
          have rd := header_read inv.safe.1 ((front inv.backed).valid x m) ref words
          have same : req = ptrReq (view s) r xs j := by
            unfold request at get; rw [rd] at get; cases get; rfl
          subst req
          rcases sh.operands x m ref j data words s.heap with no | ⟨y,my,j',ws,arg,d,hit,e⟩
          · contradiction
          simp only [call,localContext] at bad
          rw [e,(valid.project hit _ _ _ arg inv.safe.1 ((front inv.backed).valid y my) d rfl).1] at bad
          simp only [next] at bad
          split at bad <;> cases bad
    )
  intro v eq; subst why
  refine no_stop ty calls.toCallEffects (by simp [UnpackTable.interface]) rfl (by
    change UniformSites _ _ _ (w.ctx i).plan
    rw [plan]; exact uniform_sites acc pop) ?_ pop reach (schedule_at acc reach)
    ⟨inv.safe,⟨reach,inv.assigned⟩,front inv.backed,inv.sizes _ _ inv.decl⟩ fail
  obtain ⟨_,_,_,_,validate⟩ := done_plan acc
  intro es m site h
  change widths (w.ctx i).plan site.tag site.root = site.widths
  rw [plan]
  exact (validate_site validate m h).2

theorem Inside.close (table : w.CheckedFor env) {last exit}
    (inv : w.Inside p i s [.last last] sig a ns extra)
    (fin : Finish s last exit) : Handoff (w.types i) sig s ns exit := by
  obtain ⟨_,_,acc,_⟩ := table.code _ _ inv.decl
  exact handoff inv.decl (schedule_at acc inv.reach) inv.assigned fin

theorem Inside.send {j callee} (inv : w.Inside p i s k sig a ns extra)
    (hit : w.fns[j]?.join = some callee)
    (args : Outgoing (w.types i) s ns callee.args vs)
    (inc : ss ⊆ ns) (ih : w.Sound p ss (.enter j s.heap vs) out) :
    w.Done s.heap ns extra callee.result out := by
  obtain ⟨xs,tuple,lin⟩ := args
  exact ReturnedTo.done (spent := xs) (ih callee ns xs extra
    ⟨hit,inv.safe.1,inv.sizes,inv.assigned.1,inv.backed,tuple,lin⟩ inc)

theorem Inside.nested {ds id args}
    (inv : w.Inside p i s (.ins (.call ds id args)::l) sig a ns extra)
    (inc : ss ⊆ ns) (ih : w.Sound p ss (.enter id s.heap (args.map (eval s))) out) :
    match out with
    | .error why => Allowed why
    | .ok (h,ys) => ∃ b bs, Flow s.heap ns h bs ∧
        w.Inside p i (resumeAt s ds h ys) l sig b bs extra := by
  obtain ⟨constants,words,_,_,code,res⟩ := inv.assigned
  obtain ⟨callee,xs,b,hit,ok,tuple,linear,resume⟩ := site (extra := extra) code rfl
    constants words res inv.safe.1 (front inv.backed)
  have reply := ih callee ns xs extra ⟨hit,inv.safe.1,inv.sizes,constants,inv.backed,tuple,linear⟩ inc
  cases out with
  | error => exact reply
  | ok pair =>
    obtain ⟨u,zs⟩ := pair
    obtain ⟨bs,flow,back,assigned⟩ := resume u zs reply
    have clean : (resumeAt s ds u zs).tickets = [] := (assign_eq _ _ _).2
    exact ⟨b,bs,flow,inv.decl,⟨by rw [resume_heap]; exact flow.good,by simp [Ready,clean]⟩,
      by unfold Registered; rw [resume_heap,flow.sizes]; exact inv.sizes,by rw [resume_heap]; exact back,
      .atom inv.reach ok,assigned⟩

theorem sound_shared (table : w.CheckedFor env) (valid : p.Valid w.abi) {q : Point}
    (ev : Eval w p q out) (pub : ∀ x ∈ ss, x.privateCell = false)
    (reads : SharedArgs env ss ev) : w.Sound p ss q out := by
  induction ev with
  | enter _ ih => exact fun _ _ _ _ input inc => table.enter pub reads.1 input inc (ih reads.2)
  | step one _ ih =>
    intro sig a ns extra inv inc
    obtain ⟨b,bs,flow,next⟩ := Inside.step table valid inv one
    exact Done.prepend flow (ih reads sig b bs extra next (flow.shared inc pub))
  | stop fail loc => exact fun _ _ _ _ inv _ => (Inside.excludes table valid inv fail loc).1
  | give last =>
    intro sig a ns extra inv inc
    obtain ⟨xs,tuple,lin⟩ := Inside.close table inv last
    exact ⟨ns,xs,.refl inv.safe.1,inv.backed,tuple,lin⟩
  | again last _ ih =>
    intro sig a ns extra inv inc
    exact Inside.send inv inv.decl (Inside.close table inv last) inc (ih reads)
  | tail last _ _ ih =>
    intro sig a ns extra inv inc
    obtain ⟨_,callee,hit,eq,args⟩ := Inside.close table inv last
    rw [← eq]
    exact Inside.send inv hit args inc (ih reads)
  | call _ _ nested rest =>
    intro sig a ns extra inv inc
    obtain ⟨b,bs,flow,next⟩ := Inside.nested inv inc (nested reads.1)
    have done := rest reads.2 sig b bs extra next (flow.shared inc pub)
    rw [resume_heap] at done
    exact Done.prepend flow done
  | propagate _ ih => exact fun _ _ _ _ inv inc => Inside.nested inv inc (ih reads)
  | fuel => rename_i q; cases q <;> intro _ _ _ _ _ _ <;> exact ⟨(by intro v e; cases e),(by intro e; cases e)⟩

theorem direct_shared (table : w.CheckedFor env) (valid : p.Valid w.abi)
    (input : w.Input i h vs sig ns spent []) (ev : Eval w p (.enter i h vs) out)
    (inc : ss ⊆ ns) (pub : ∀ x ∈ ss, x.privateCell = false) (reads : SharedArgs env ss ev) :
    (∀ why, out = .error why → Allowed why) ∧
    ∀ t ys, out = .ok (t,ys) → Reply w.defs h ns spent [] sig.result t ys := by
  have result := sound_shared table valid ev pub reads sig ns spent [] input inc
  constructor
  · intro why eq; subst out; exact result
  · intro t ys eq; subst out; exact result

theorem direct (table : w.Checked) (valid : p.Valid w.abi)
    (input : w.Input i h vs sig ns spent [])
    (ev : Eval w p (.enter i h vs) out) :
    (∀ why, out = .error why → Allowed why) ∧
    ∀ t ys, out = .ok (t,ys) → Reply w.defs h ns spent [] sig.result t ys :=
  direct_shared table valid input ev (by simp) (by simp) (shared_nil ev)

-- Entry packages its bank existentially. The same initial bank works
-- for every finite derivation, while each success chooses its own output.
theorem Entry.composed {row} (table : w.Checked) (valid : p.Valid w.abi)
    (entry : w.Entry i h vs row) :
    ∃ (sig : Signature) (ns spent : Bank), sig.result = row ∧ w.Input i h vs sig ns spent [] ∧
      ∀ {out}, Eval w p (.enter i h vs) out →
        (∀ why, out = .error why → Allowed why) ∧
        ∀ t ys, out = .ok (t,ys) → Reply w.defs h ns spent [] row t ys := by
  obtain ⟨good,sizes,constants,sig,ns,hit,rfl,back,xs,args,lin⟩ := entry
  have input : w.Input i h vs sig ns xs [] :=
    ⟨hit,good,sizes,constants,by simpa using back,args,lin⟩
  exact ⟨sig,ns,xs,rfl,input,fun ev => direct table valid input ev⟩

theorem FromBorrow.composed (table : w.CheckedFor env) (valid : p.Valid w.abi)
    (boundary : w.FromBorrow i h vs sig w.dataLayout (env i) ns ss)
    (ev : Eval w p (.enter i h vs) out) (reads : SharedArgs env ss ev) :
    (∀ why, out = .error why → Allowed why) ∧ ∃ spent,
      Tuple (layout w.defs) h.start ns (sig.args.map erased) vs spent ∧
      ∀ t ys, out = .ok (t,ys) → Reply w.defs h ns spent [] sig.result t ys := by
  obtain ⟨xs,args,lin⟩ := boundary.args
  have input : w.Input i h vs sig ns xs [] :=
    ⟨boundary.decl,boundary.good,boundary.sizes,boundary.small,
      by simpa using boundary.backed,args,lin⟩
  have r := direct_shared table valid input ev boundary.shared boundary.publicCells reads
  exact ⟨r.1,xs,args,r.2⟩

end Workers

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
