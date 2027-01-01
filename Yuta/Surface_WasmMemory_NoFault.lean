import Yuta.Surface_WasmMemory_Operands
import Yuta.Surface_WasmMemory_Uniform

namespace Surface.Wasm.Memory.Path
open Pool

variable {p : Policy} {a b : Facts} {c : Context} {mark : Label} {ns : Bank}
  {api : Interface} {s t : State} {k l : List Task} {f : Body} {sig : Signature}
  {fault : Fault} {r v : Nat}

theorem ptr_ok {ds : List Nat} {xs : List Operand}
    (calls : CallEffects api c.invoke) (indexed : Indexed p c.plan) (pop : Populated p.ts f sig)
    (prev : At p.ts f sig a (.ins (.callPtr ds (.var r) xs)::k))
    (ok : scan p.ts a (.callPtr ds (.var r) xs) = .ok b) (tail : Schedule p b k)
    (g : Good s.heap) (back : Backed s.heap ns) (reg : c.plan.sizes ⊆ s.heap.sizes)
    (sh : Shape p.ts api a (.ins (.callPtr ds (.var r) xs)::k) (view s) ns) :
    ∃ req, request s r xs = .ok req ∧
      ∀ e, call c s ds req (some r) ≠ .error (.violation e) := by
  obtain ⟨fields,d,rest,root,rfl,ne,_,logged⟩ := scan_ptr ok
  have hit : widths c.plan d r = [fields.length+1] :=
    prefix_site indexed pop prev ok tail _ logged
  obtain ⟨ys,tree,sub,cur⟩ := sh.forest.get root
  generalize eq : (view s).val r = q at tree
  cases tree with
  | @closure _ x j data children words own ch =>
    have m : x ∈ ns := sub (by simp)
    have ref : Ref (view s) r x := ⟨eq.symm,cur x children rfl⟩
    have live := back.valid x m
    have rd := header_read g live ref words
    refine ⟨ptrReq (view s) r xs j,by unfold request; rw [rd]; rfl,?_⟩
    intro e fail
    have dom := sh.operands x m ref j data words
    unfold call at fail
    cases h : c.invoke s.heap (ptrReq (view s) r xs j) with
    | error why =>
      rw [h] at fail
      cases fail
      exact calls.excludes g back (dom _) h
    | ok pair =>
      obtain ⟨u,z⟩ := pair
      have same := calls.unpack _ _ _ _ rfl h
      subst u
      have w : x.width = fields.length+1 := by simp [Cell.width,words,ch.length]
      have ptr : s.val r = x.ptr := eq
      simp only [h,release,(assign_eq _ _ _).1,assign_other ne,barrier,ptr,hit,callPtr,reclaim] at fail
      split at fail
      · contradiction
      next ge =>
        have registered : x.width ∈ s.heap.sizes := reg (registered_width
          (v := d) (r := r) (by simp [hit,w]) live.live.1)
        have parked := (park_good g ⟨live.live,live.internal own (Nat.le_of_not_lt ge)⟩ registered).1
        rw [w] at parked
        simp [parked,next] at fail

theorem no_stop (typed : Typing p.ts c api mark) (calls : CallEffects api c.invoke)
    (regCalls : api.required ⊆ s.heap.sizes) (info : c.info = p.ts.info) (uniform : UniformSites p.ts f sig c.plan)
    (indexed : Indexed p c.plan) (pop : Populated p.ts f sig)
    (prev : At p.ts f sig a k) (sched : Schedule p a k)
    (inv : Corresponds c mark a k s ns) : ¬ Stops c s k (.violation fault) := by
  have sh := typed.shape inv.assigned
  have needs := sh.operands
  have g := inv.safe.1
  intro stop
  cases stop with
  | @set v e k _ fail =>
    cases sched with
    | atom ok tail =>
      cases e with
      | bin => simp only [setExp] at fail; split at fail <;> cases fail
      | load8 => contradiction
      | make xs layout =>
        have made := make_safe (xs := xs.map fun a => (eval s a).1) g
          (by simpa using needs.1) (by simpa using needs.2) true c.grow
        simp only [setExp,build] at fail
        unfold next at fail
        split at fail
        · cases fail
        · cases fail
        next _ h => rw [h] at made; exact made
      | load op off =>
        cases op with
        | const => contradiction
        | var r =>
          obtain ⟨kind,m⟩ := scan_load ok
          have ready := inv.safe.2
          rw [info] at ready
          obtain ⟨align,u,j,rd⟩ := field_read g ready inv.placed (sh.fields _ _ _ _ m)
          simp [setExp,align,rd,next] at fail
      | tag op =>
        cases op with
        | const => contradiction
        | var r =>
          simp only [setExp] at fail
          rcases scan_tag ok with scalar | ⟨key,rows,root,shape,rfl⟩
          · obtain ⟨u,h⟩ := scalar_tag g inv.placed (needs scalar.1) v
            rw [uniform _ _ _ _ prev scalar.1,h] at fail
            contradiction
          · have hit : widths c.plan v r = rowWidths rows :=
              prefix_site indexed pop prev ok tail ⟨v,r,rowWidths rows⟩
                (by simp [Facts.retire,rowWidths])
            have reg : ∀ n ∈ rowWidths rows, 0 < n → n ∈ s.heap.sizes := by
              intro n m pos
              rw [← hit] at m
              exact inv.registered (registered_width m pos)
            obtain ⟨u,h⟩ := owned_tag (ts := p.ts) g inv.placed sh.forest root shape reg v
            rw [hit,h] at fail
            contradiction
  | @direct ds id xs k _ fail =>
    have dom := needs s.heap rfl rfl g inv.placed regCalls
    change call c s ds (directReq (view s) id xs) none = _ at fail
    unfold call at fail
    split at fail
    · next why h => cases fail; exact calls.excludes g inv.placed dom h
    · simp [release,next] at fail
  | header fail =>
    cases sched with
    | atom ok tail =>
      obtain ⟨_,get,_⟩ := ptr_ok calls indexed pop prev ok tail g inv.placed inv.registered sh
      rw [get] at fail; contradiction
  | indirect get fail =>
    cases sched with
    | atom ok tail =>
      obtain ⟨_,h,none⟩ := ptr_ok calls indexed pop prev ok tail g inv.placed inv.registered sh
      rw [h] at get; cases get; exact none _ fail
  | tail =>
    cases sched with
    | last ok _ => contradiction

theorem walk (typed : Typing p.ts c api mark) (calls : CallEffects api c.invoke)
    (regCalls : api.required ⊆ s.heap.sizes) (steps : Steps c s k t l) (prev : At p.ts f sig a k)
    (sched : Schedule p a k) (inv : Corresponds c mark a k s ns) :
    ∃ b more, t.heap.sizes = s.heap.sizes ∧ At p.ts f sig b l ∧ Schedule p b l ∧ Corresponds c mark b l t more := by
  induction steps generalizing a ns with
  | nil => exact ⟨_,_,rfl,prev,sched,inv⟩
  | cons one _ ih =>
    obtain ⟨b,ok,nextSched⟩ := schedule_next sched one
    obtain ⟨_,sz,nextInv⟩ := corresponds_next typed calls regCalls inv one ok
    obtain ⟨_,_,eq,rest⟩ := ih (by rw [sz]; exact regCalls) (at_next prev one ok) nextSched nextInv
    exact ⟨_,_,eq.trans sz,rest⟩

theorem no_violation {ts : Types} {id : Nat} {cert : Certificate}
    (accepted : localPlan ts id f sig = .ok cert)
    (plan : c.plan = cert.plan) (info : c.info = ts.info)
    (pop : Populated ts f sig)
    (typed : Typing ts c api mark) (calls : CallEffects api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = [])
    (back : Backed s.heap ns) (reg : c.plan.sizes ⊆ s.heap.sizes)
    (regCalls : api.required ⊆ s.heap.sizes) (init : ∀ a, Facts.bindRow {} (List.range f.params) sig.args = .ok a →
      mark a (tasks (f.code,f.last)) (view s) ns) :
    ¬ Fails c f s (.violation fault) := by
  rintro ⟨t,l,steps,stop⟩
  obtain ⟨a,b,sched⟩ := schedule_plan accepted
  have inv : Corresponds c mark a (tasks (f.code,f.last)) s ns :=
    ⟨⟨entry,by simp [Ready,clean]⟩,init a b,back,reg⟩
  obtain ⟨_,_,sz,prev,last,d⟩ := walk (f := f) (sig := sig) typed calls regCalls steps (.start b) sched inv
  exact no_stop typed calls (by rw [sz]; exact regCalls) info (by rw [plan]; exact uniform_sites accepted pop)
    (indexed_plan accepted plan) pop prev last d stop

variable {ts : Types} {id : Nat} {cert : Certificate} {label : Label}

theorem Recorded.cell {plan : PoolPlan} {key : String} {rows : List Row} (record : Recorded plan b.log)
    (ok : scan ts a (.set v (.tag (.var r))) = .ok b)
    (root : a.roots.lookup r = some (.cell key)) (shape : ts.defs.lookup key = some rows) :
    widths plan v r = rowWidths rows := by
  rcases scan_tag ok with ⟨h,_⟩ | ⟨_,_,hit,lookup,e⟩
  · simp [Facts.scalar,root] at h
  rw [root] at hit; cases hit
  rw [shape] at lookup; cases lookup
  exact record.opened ⟨v,r,rowWidths rows⟩ (by simp [e,Facts.retire,rowWidths])

theorem Recorded.ptr {plan : PoolPlan} {ds : List Nat} {xs : List Operand} {row : Row} (record : Recorded plan b.log)
    (ok : scan ts a (.callPtr (v::ds) (.var r) xs) = .ok b)
    (root : a.roots.lookup r = some (.closure row)) :
    widths plan v r = [row.length+1] := by
  obtain ⟨_,_,_,hit,e,_,_,m⟩ := scan_ptr ok
  rw [root] at hit; cases hit; cases e
  exact record.opened _ m

def along (ts : Types) (f : Body) (sig : Signature) (label : Label) : Label :=
  fun a k u ns => At ts f sig a k ∧ label a k u ns

-- Keep the unrestricted Typing interface. Reachability supplies the plan
-- lookup facts, including facts about the new event of this very step.
theorem recorded_typing (accepted : localPlan ts id f sig = .ok cert) (plan : c.plan = cert.plan)
    (pop : Populated ts f sig)
    (shape : ∀ {a k u ns}, label a k u ns → Shape ts api a k u ns)
    (transfer : ∀ {a k s ns b t l ys}, label a k (view s) ns →
      Safe c s → Backed s.heap ns → Step c s k t l → audit ts a s k = .ok b →
      Answer api c s ns ys k → Recorded c.plan b.log →
      label b l (view t) (update c.plan api (view s) ns (view t) ys k)) :
    Typing ts c api (along ts f sig label) := by
  refine ⟨fun h => shape h.2,?_⟩
  intro a k s ns b t l ys h safe back step ok ans
  have next := at_next h.1 step ok
  exact ⟨next,transfer h.2 safe back step ok ans (recorded_at accepted plan pop next)⟩

end Surface.Wasm.Memory.Path
