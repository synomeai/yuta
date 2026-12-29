import Yuta.Surface.WasmMemory.NoFault

namespace Surface.Wasm.Memory.Path
open Pool

structure Recorded (plan : PoolPlan) (a : Facts) : Prop where
  shared : ∀ v, Event.lookAt v ∈ a.log → ∀ r, widths plan v r = []
  opened : ∀ site, Event.openCell site ∈ a.log → widths plan site.tag site.root = site.widths

variable {ts : Types} {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
  {a b : Facts} {k : List Task} {c : Context} {api : Interface} {label : Label}
  {r v : Nat} {key : String} {rows : List Row}

theorem Recorded.scalar (record : Recorded c.plan b)
    (ok : scan ts a (.set v (.tag (.var r))) = .ok b) (noneRoot : a.roots.lookup r = none) :
    widths c.plan v r = [] := by
  rcases scan_tag ok with ⟨_,e⟩ | ⟨_,_,hit,_⟩
  · exact record.shared v (by simp [e]) r
  · rw [noneRoot] at hit; contradiction

theorem Recorded.cell (record : Recorded c.plan b)
    (ok : scan ts a (.set v (.tag (.var r))) = .ok b)
    (root : a.roots.lookup r = some (.cell key)) (shape : ts.defs.lookup key = some rows) :
    widths c.plan v r = rowWidths rows := by
  rcases scan_tag ok with ⟨h,_⟩ | ⟨_,_,hit,lookup,e⟩
  · simp [Facts.scalar,root] at h
  rw [root] at hit; cases hit
  rw [shape] at lookup; cases lookup
  exact record.opened ⟨v,r,rowWidths rows⟩ (by simp [e,Facts.retire,rowWidths])

theorem Recorded.ptr {ds : List Nat} {xs : List Operand} {row : Row} (record : Recorded c.plan b)
    (ok : scan ts a (.callPtr (v::ds) (.var r) xs) = .ok b)
    (root : a.roots.lookup r = some (.closure row)) :
    widths c.plan v r = [row.length+1] := by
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
      Answer api c s ns ys k → Recorded c.plan b →
      label b l (view t) (update c.plan api (view s) ns (view t) ys k)) :
    Typing ts c api (along ts f sig label) := by
  refine ⟨fun h => shape h.2,?_⟩
  intro a k s ns b t l ys h safe back step ok ans
  have next := at_next h.1 step ok
  refine ⟨next,transfer h.2 safe back step ok ans ?_⟩
  obtain ⟨es,m,sub⟩ := prefix_log pop (schedule_at accepted next) next
  obtain ⟨_,_,_,_,valid⟩ := done_plan accepted
  rw [plan]
  exact ⟨fun v hit => no_site (cert := cert) (v := v) m (sub hit),
    fun _ hit => (validate_site valid m (sub hit)).2⟩

end Surface.Wasm.Memory.Path
