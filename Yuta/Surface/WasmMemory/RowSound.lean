import Yuta.Surface.WasmMemory.RowRules
import Yuta.Surface.WasmMemory.Derived

namespace Surface.Wasm.Memory.Path.LinearIR.Rows
open Pool

variable {ts : Types} {a b : Facts} {s t : State} {ns : Bank}
    {c : Context} {api : Interface} {r v i j d : Nat} {k : Option String}

theorem scan_read (field : a.fields.lookup d = some (r,8*(i+1),k))
    (ok : scan ts a (.set d (.load (.var r) (8*(i+1)))) = .ok b) :
    b.roots = addField a.roots d k := by
  simp only [scan,field] at ok
  cases k <;> simp [Facts.bind] at ok
  · cases ok; rfl
  · split at ok <;> cases ok
    rfl

theorem scan_open {key : String} (root : a.roots.lookup r = some (.cell key))
    (ok : scan ts a (.set v (.tag (.var r))) = .ok b) :
    b.roots = a.roots.filter (·.1 != r) := by
  rcases scan_tag ok with h | ⟨_,_,_,_,rfl⟩
  · simp [Facts.scalar,root] at h
  · rfl

def Bounds (s : State) := ∀ q, s.val q < modulus

theorem assign_bounds {ds : List Nat} {xs : List Operand} (small : Bounds s) :
    Bounds (assign s ds (xs.map (eval s))) := by
  have words : ∀ y ∈ xs.map (eval s), y.1 < modulus := by
    intro y m
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp m
    cases op with
    | var => exact small _
    | const n => exact (word n).isLt
  generalize xs.map (eval s) = vals at *
  induction ds generalizing s vals with
  | nil => exact small
  | cons v ds ih =>
    cases vals with
    | nil => exact small
    | cons y ys =>
      refine ih (s := Path.bind s v y.1 y.2) (vals := ys) ?_ (fun _ m => words _ (by simp [m]))
      intro q
      by_cases e : q = v
      · subst q; simpa [Path.bind,put_at] using words y (by simp)
      · simpa [Path.bind,put_ne e] using small q

theorem make_bounds {args : List Operand} {key : Option String}
    (g : Good s.heap) (small : Bounds s) (pos : 0 < args.length) (size : args.length < limit)
    (ok : setExp c s d (.make args key) = .ok t) :
    t.heap.start = s.heap.start ∧ Bounds t := by
  simp only [setExp,build,next] at ok
  split at ok <;> try contradiction
  next h p e =>
    cases ok
    refine ⟨(make_layout e).2,?_⟩
    intro q
    by_cases eq : q = d
    · subst q
      have live := (make_frame g e).1
      have valid : 0 < h.width p := by
        have effect := make_safe (xs := args.map fun op => (eval s op).1) g
          (by simpa using pos) (by simpa using size) true c.grow
        rw [e] at effect
        rw [effect.1.2.1.1.2.1]
        exact effect.1.2.1.1.1
      simp only [Path.bind,put_at]
      exact Nat.lt_trans (live.range valid).2 (by decide)
    · simpa [Path.bind,put_ne eq,barrier] using small q

theorem arm_roots {count : Nat} {w : Operand} (e : Pool.arm ts a w count j = .ok b) :
    b.roots = a.roots := by
  unfold Pool.arm at e
  split at e
  · split at e
    · dsimp only at e
      split at e <;> try contradiction
      split at e <;> try contradiction
      obtain ⟨_,_,u⟩ := test_bind e
      cases u; rfl
    · cases e; rfl
  · cases e; rfl

theorem actual_arm {α : Type} {cs : List α} {rows : List Row} {row : Row}
    (size : cs.length = rows.length) (hit : rows[s.val v]? = some row) :
    branch cs.length (eval s (.var v)).1 = s.val v := by
  have h := (List.getElem?_eq_some_iff.mp hit).choose
  change min (s.val v) (cs.length-1) = s.val v
  omega

theorem derived {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
    (accepted : localPlan ts id f sig = .ok cert) (planEq : c.plan = cert.plan)
    (pop : Populated ts f sig) (info : c.info = ts.info) :
    Typing ts c api (along ts f sig (mark ts)) := by
  refine recorded_typing accepted planEq pop (fun h => shape h) ?_
  intro a k s ns b t l ys assigned safe back step auditOk _ observed
  obtain ⟨constants,words,m,code,res⟩ := assigned
  cases code with
  | make _ nd tag size ok next =>
    cases step with
    | set e =>
      simp only [audit,ok] at auditOk
      cases auditOk
      obtain ⟨st,small⟩ := make_bounds safe.1 words (by simp) (by simpa using size) e
      exact ⟨by simpa [view,st] using constants,small,_,next,
        make_forest constants words tag size nd ok res.forest safe.1 back e⟩
  | tag _ nd root decl fresh ne ok next =>
    cases step with
    | set e =>
      simp only [audit,ok] at auditOk
      cases auditOk
      obtain ⟨pending,st,bound⟩ := unbox (api := api) (ys := ys) (tail := l)
        nd root decl (observed.cell ok root decl) fresh ne (ss := []) (extra := [])
        ⟨by simp,by simp,by simp,res.forest⟩ safe.1 back e
      refine ⟨by simpa [view,st] using constants,?_,_,next,?_⟩
      · intro q; exact (bound q).elim (fun x => x) (fun h => Nat.lt_of_le_of_lt (Nat.le_of_eq h) (words q))
      · simp only [Resource,scan_open root ok]; exact pending
  | choose _ size arms =>
    obtain ⟨row,hit,payload⟩ := res
    have eq := actual_arm (s := s) size hit
    cases step with
    | choose picked =>
      simp only [audit,eq] at auditOk
      rw [eq] at picked
      rw [eq,info]
      exact ⟨constants,words,_,arms _ _ _ _ _ hit picked auditOk,by
        simp only [Resource,arm_roots auditOk]; exact payload.activate ts.info⟩
  | branch _ size arms =>
    obtain ⟨row,hit,payload⟩ := res
    have eq := actual_arm (s := s) size hit
    cases step with
    | endCase picked =>
      simp only [audit,eq] at auditOk
      rw [eq] at picked
      rw [eq,info]
      exact ⟨constants,words,_,arms _ _ _ _ hit picked auditOk,by
        simp only [Resource,arm_roots auditOk]; exact payload.activate ts.info⟩
  | load _ field kind decl fresh ne ok next =>
    cases step with
    | set e =>
      simp only [audit,ok] at auditOk
      cases auditOk
      obtain ⟨payload,bound⟩ := Payload.load res kind decl fresh ne safe.1 (info ▸ safe.2) back e
      have heap : t.heap = s.heap := by
        simp only [setExp,Path.next] at e
        split at e <;> try contradiction
        split at e <;> cases e
        rfl
      refine ⟨by simpa [view,heap] using constants,?_,_,next,?_⟩
      · intro q; exact (bound q).elim (fun x => x) (fun h => Nat.lt_of_le_of_lt (Nat.le_of_eq h) (words q))
      · simp only [Resource,scan_read field ok]; exact payload
  | join _ fresh apart nd ok next =>
    cases step
    simp only [audit,ok] at auditOk
    cases auditOk
    exact ⟨by simp only [view,(assign_eq _ _ _).1]; exact constants,assign_bounds words,_,next,
      rename_forest constants fresh apart nd ok res.forest⟩
  | done => cases step

theorem safe_body {id : Nat} {f : Body} {sig : Signature} {cert : Certificate} {fault : Fault}
    (accepted : localPlan ts id f sig = .ok cert)
    (planEq : c.plan = cert.plan) (info : c.info = ts.info)
    (pop : Populated ts f sig)
    (calls : CallEffects api c.invoke) (entry : Good s.heap) (clean : s.tickets = [])
    (back : Backed s.heap ns) (reg : c.plan.sizes ⊆ s.heap.sizes)
    (constants : BoundedConstants ts.defs s.heap.start) (words : Bounds s)
    (bindRow : Facts.bindRow {} (List.range f.params) sig.args = .ok a)
    (code : Program ts a .free (tasks (f.code,f.last)))
    (input : Forest ts.defs (view s) a ns) : ¬ Fails c f s (.violation fault) := by
  refine no_violation accepted planEq info pop (derived accepted planEq pop info) calls entry clean back reg ?_
  intro b e
  rw [bindRow] at e
  cases e
  exact ⟨.start bindRow,constants,words,_,code,input⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows
