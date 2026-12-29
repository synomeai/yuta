import Yuta.Surface.WasmMemory.Returns
namespace Surface.Wasm.Memory.Path
open Pool

def ReadLaw (info : IR.Info) (s t : State) (v r i : Nat) :=
  load s.heap (s.val r) i (s.gen r) = .violation .freedRead →
    0 < i ∧ ∃ x ∈ s.tickets, x.root = r ∧ x.ptr = s.val r ∧ x.gen = s.gen r ∧
      x.fields = some (slots info x.tag x.arm) ∧ (v,i) ∈ slots info x.tag x.arm ∧
      t.val v = (x.before (addr x.ptr i)).val

def LocalLaw (info : IR.Info) (a b : Facts) (s t : State) : List Task → Prop
  | .ins (.set _ (.tag (.var r)))::_ | .ins (.callPtr _ (.var r) _)::_ =>
    t.heap ≠ s.heap → (∃ root, a.roots.lookup r = some root) ∧ Dead b r ∧ Returned s t r
  | .ins (.set v (.load (.var r) off))::_ =>
    (∃ kind, a.fields.lookup v = some (r,off,kind)) ∧ ReadLaw info s t v r (off/8)
  | _ => True

variable {a b : Facts} {ts : Types} {v r off : Nat} {s t : State}
  {k l : List Task} {c : Context} {f : Body} {sig : Signature}

theorem scan_load (e : scan ts a (.set v (.load (.var r) off)) = .ok b) :
    ∃ kind, a.fields.lookup v = some (r,off,kind) := by
  simp only [scan] at e
  split at e <;> try contradiction
  next root offset kind eq =>
    split at e <;> try contradiction
    next check =>
      simp at check
      obtain ⟨rfl,rfl⟩ := check
      exact ⟨_,eq⟩

theorem load_law (safe : Safe c s) (e : setExp c s v (.load (.var r) off) = .ok t) :
    ReadLaw c.info s t v r (off/8) := by
  simp only [setExp,next] at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  next h j d =>
    cases e
    intro fail
    obtain ⟨_,pos,x,m,u,w,g,fs,i,val⟩ := read_permitted safe.2 fail d
    exact ⟨pos,x,m,u,w,g,fs,i,by simp [bind,val]⟩

theorem local_law (safe : Safe c s) (unpack : Unpack c.invoke)
    (one : Step c s k t l) (ok : audit ts a s k = .ok b)
    (sites : SiteLaw ts c.plan a b k) : LocalLaw c.info a b s t k := by
  unfold LocalLaw
  split
  · next v r rest =>
      cases one with
      | set eq =>
        intro ch
        obtain ⟨nz,ret⟩ := tag_return safe.1 (v := v) (r := r) (ws := widths c.plan v r) eq ch
        rcases sites with no | ⟨key,_,root,_,dead,_⟩
        · contradiction
        · exact ⟨⟨_,root⟩,dead,ret⟩
  · next ds r xs rest =>
      cases one with
      | indirect get eq =>
        obtain ⟨fields,_,_,root,_,ne,dead,_⟩ := sites
        exact fun ch => ⟨⟨_,root⟩,dead,ptr_return unpack ne get eq ch⟩
  · next v r off rest =>
      cases one with
      | set eq => exact ⟨scan_load (ts := ts) (a := a) (b := b) ok,load_law safe eq⟩
  · trivial

-- Carries each audit state alongside the corresponding concrete step.
inductive CheckedRun (c : Context) (p : Policy) :
    Facts → State → List Task → State → Exit → Prop where
  | stop {a s e x u} (last : Finish s e x) (ok : close p.ts p.id p.result a e = .ok u)
      (empty : u.roots.isEmpty = true) (mem : u.log.reverse ∈ p.logs) :
      CheckedRun c p a s [.last e] s x
  | more {a s k b t l u x} (step : Step c s k t l) (ok : audit p.ts a s k = .ok b)
      (progress : History a b) (seen : SiteLaw p.ts c.plan a b k)
      (law : LocalLaw p.ts.info a b s t k) (frame : Preserves c s t)
      (rest : CheckedRun c p b t l u x) : CheckedRun c p a s k u x

theorem replay_checked {p : Policy} {x : Exit} {boundary : Boundary}
    (spec : CallSpec boundary c.invoke) (unpack : Unpack c.invoke)
    (info : c.info = p.ts.info) (scalar : ∀ es ∈ p.logs, ∀ v, Event.lookAt v ∈ es → ∀ r, widths c.plan v r = [])
    (sites : ∀ es ∈ p.logs, ∀ site, Event.openCell site ∈ es →
      widths c.plan site.tag site.root = site.widths)
    (start : At p.ts f sig a k) (safe : Safe c s)
    (run : Replay c p a s k t x) : CheckedRun c p a s k t x := by
  induction run with
  | stop last ok empty mem => exact .stop last ok empty mem
  | more step ok rest ih =>
    obtain ⟨es,mem,sub⟩ := replay_log rest
    have seen := site_law (fun v h => scalar es mem v (sub _ h)) ok (fun site h => sites es mem site (sub _ h))
    have frame := step_effect spec safe step
    exact .more step ok (audit_history ok) seen (by rw [← info]; exact local_law safe unpack step ok seen) frame
      (ih (at_next start step ok) frame.1)

theorem body_safe {cert : Certificate} {id : Nat} {x : Exit} {boundary : Boundary}
    (accepted : localPlan ts id f sig = .ok cert)
    (plan : c.plan = cert.plan) (info : c.info = ts.info)
    (entry : Good s.heap) (clean : s.tickets = [])
    (spec : CallSpec boundary c.invoke) (unpack : Unpack c.invoke)
    (run : Run c f s t x) :
    Good t.heap ∧ Frame s.heap t.heap ∧
      ∃ a, Facts.bindRow {} (List.range f.params) sig.args = .ok a ∧
        CheckedRun c ⟨ts,id,sig.result,cert.logs⟩ a s (tasks (f.code,f.last)) t x := by
  have safe : Safe c s := ⟨entry,by simp [Ready,clean]⟩
  obtain ⟨a,h,replay⟩ := local_replay accepted run
  have frame := run_effect spec safe run
  obtain ⟨_,_,_,_,valid⟩ := done_plan accepted
  refine ⟨frame.1.1,frame.2,a,h,replay_checked spec unpack info ?_ ?_ (.start h) safe replay⟩
  · intro es m v seen r; rw [plan]; exact no_site m seen r
  intro es m site d
  rw [plan]
  exact (validate_site valid m d).2

end Surface.Wasm.Memory.Path
