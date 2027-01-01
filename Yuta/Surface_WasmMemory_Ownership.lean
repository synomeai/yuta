import Yuta.Surface_WasmMemory_Audit
namespace Surface.Wasm.Memory.Path
open Pool

-- Static prefixes forget values and allow every switch arm.
inductive At (ts : Types) (f : Body) (sig : Signature) : Facts → List Task → Prop where
  | start {a} (e : Facts.bindRow {} (List.range f.params) sig.args = .ok a) :
      At ts f sig a (tasks (f.code,f.last))
  | atom {a k i b} (prev : At ts f sig a (.ins i::k)) (d : scan ts a i = .ok b) :
      At ts f sig b k
  | choose {a k w cs ds j code ys b} (prev : At ts f sig a (.ins (.switch w cs ds)::k))
      (hit : cs[j]? = some (code,ys)) (d : Pool.arm ts a w cs.length j = .ok b) :
      At ts f sig b (code.map Task.ins ++ .join ds ys :: k)
  | join {a k ds xs b} (prev : At ts f sig a (.join ds xs::k)) (d : rename ts a ds xs = .ok b) :
      At ts f sig b k
  | endCase {a w cs j block b} (prev : At ts f sig a [.last (.switch w cs)])
      (hit : cs[j]? = some block) (d : Pool.arm ts a w cs.length j = .ok b) :
      At ts f sig b (tasks block)

def UniformSites (ts : Types) (f : Body) (sig : Signature) (plan : PoolPlan) :=
  ∀ a v r k, At ts f sig a (.ins (.set v (.tag (.var r)))::k) →
    a.scalar (.var r) = true → widths plan v r = []

variable {a b : Facts} {ts : Types} {v r : Nat} {s t : State} {k l : List Task}
  {c : Context} {f : Body} {sig : Signature}

theorem at_next (prev : At ts f sig a k) (step : Step c s k t l)
    (d : audit ts a s k = .ok b) : At ts f sig b l := by
  cases step with
  | set | direct | indirect => exact .atom prev d
  | choose hit => exact .choose prev hit d
  | join => exact .join prev d
  | endCase hit => exact .endCase prev hit d

theorem scan_ptr {ds : List Nat} {xs : List Operand}
    (e : scan ts a (.callPtr ds (.var r) xs) = .ok b) :
    ∃ fields d rest, a.roots.lookup r = some (.closure fields) ∧ ds = d::rest ∧
      r ∉ ds ∧ Dead b r ∧ Event.openCell ⟨d,r,[fields.length+1]⟩ ∈ b.log := by
  unfold scan at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  next fields root =>
    split at e <;> try contradiction
    next d rest eq =>
      split at e <;> try contradiction
      next check =>
        cases eq
        simp at check
        have h := (barrier_history _).trans (row_history e)
        exact ⟨fields,d,rest,root,rfl,by simpa using check.2,h.dead _ (removed _ _ _),h.log (by simp [Facts.retire])⟩

-- The two sources of a generated park. A scalar tag is included in the
-- test even if the entry guard would have skipped the write.
def SiteLaw (ts : Types) (plan : PoolPlan) (a b : Facts) : List Task → Prop
  | .ins (.set v (.tag (.var r)))::_ =>
    widths plan v r = [] ∨ ∃ key rows,
      a.roots.lookup r = some (.cell key) ∧ ts.defs.lookup key = some rows ∧
      Dead b r ∧ widths plan v r = rows.map fun row => if row.isEmpty then 0 else row.length+1
  | .ins (.callPtr ds (.var r) _)::_ =>
    ∃ fields d rest, a.roots.lookup r = some (.closure fields) ∧ ds = d::rest ∧
      r ∉ ds ∧ Dead b r ∧ widths plan d r = [fields.length+1]
  | _ => True

theorem no_site {cert : Certificate} {es : List Event}
    (m : es ∈ cert.logs) (read : Event.lookAt v ∈ es) (root : Nat) :
    widths cert.plan v root = [] := by
  have absent : cert.plan.sites.find? (fun x => x.tag == v && x.root == root) = none := by
    apply List.find?_eq_none.mpr
    intro x mem hit
    simp at hit
    exact cert.owned x mem es m (by rwa [hit.1])
  simp [widths,absent]

-- Both static prefixes and concrete replays use the same facts about a
-- log. They depend only on event membership, not on the rest of Facts.
structure Recorded (plan : PoolPlan) (log : List Event) : Prop where
  shared : ∀ v, Event.lookAt v ∈ log → ∀ r, widths plan v r = []
  opened : ∀ site, Event.openCell site ∈ log → widths plan site.tag site.root = site.widths

theorem Recorded.restrict {plan : PoolPlan} {es xs : List Event}
    (record : Recorded plan es) (sub : xs ⊆ es) : Recorded plan xs :=
  ⟨fun v m => record.shared v (sub m),fun x m => record.opened x (sub m)⟩

theorem recorded_plan {id : Nat} {cert : Certificate} {plan : PoolPlan}
    (ok : localPlan ts id f sig = .ok cert) (eq : plan = cert.plan)
    (es : List Event) (m : es ∈ cert.logs) : Recorded plan es := by
  obtain ⟨_,_,_,_,valid⟩ := done_plan ok
  subst plan
  exact ⟨fun _ h => no_site m h,fun _ h => (validate_site valid m h).2⟩

theorem Recorded.site_law {plan : PoolPlan} (record : Recorded plan b.log)
    (d : audit ts a s k = .ok b) : SiteLaw ts plan a b k := by
  unfold SiteLaw
  split
  · next v r rest =>
      rcases scan_tag (v := v) (r := r) (a := a) (ts := ts) (b := b) d with m | m
      · exact .inl (record.shared v (by simp [m.2]) r)
      obtain ⟨key,rows,root,defs,rfl⟩ := m
      let site : ParkSite := ⟨v,r,rows.map fun row => if row.isEmpty then 0 else row.length+1⟩
      exact .inr ⟨key,rows,root,defs,removed a r (.openCell site),
        record.opened site (by simp [Facts.retire,site])⟩
  · next ds r xs rest =>
      obtain ⟨fields,u,ys,root,eq,ne,dead,mem⟩ :=
        scan_ptr (ts := ts) (a := a) (b := b) (ds := ds) (r := r) (xs := xs) d
      exact ⟨_,_,_,root,eq,ne,dead,record.opened _ mem⟩
  · trivial

theorem immediate_small {defs : Shapes} {key : String} {j count : Nat}
    (ok : Pool.immediate defs key j = true)
    (bounded : ∀ rows, defs.lookup key = some rows → rows.length ≤ count) :
    j < dataStart count := by
  unfold Pool.immediate at ok
  cases e : defs.lookup key with
  | none => simp [e] at ok
  | some rows =>
    simp [e] at ok
    exact small_tag (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ok).choose (bounded rows e))

end Surface.Wasm.Memory.Path
