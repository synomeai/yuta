import Yuta.Surface.WasmMemory.Execute

namespace Surface.Wasm.Memory.Path

-- A callee may consume the footprint it receives. Its returned ownership
-- must be disjoint from the caller's retained roots. An input may be moved
-- straight back, so a new owner need not mean a new allocation.
structure Boundary where
  inputs : Heap → Request → List Value
  outputs : Request → List Value → List Value
  footprint : Heap → Request → Nat → Prop

def Current (h : Heap) (x : Value) :=
  Live h x.1 (h.width x.1) ∧ x.2 = h.epoch x.1

structure CallSpec (b : Boundary) (invoke : Invoke) : Prop where
  effect : ∀ {s req t ys}, Good s → invoke s req = .ok (t,ys) → Good t ∧ Frame s t
  transfer : ∀ {s req t ys}, Good s → invoke s req = .ok (t,ys) →
    (b.inputs s req).Nodup ∧ (∀ x ∈ b.inputs s req, Current s x ∧ b.footprint s req x.1) ∧
    (b.outputs req ys).Nodup ∧ (∀ x ∈ b.outputs req ys, Current t x ∧
      (b.footprint s req x.1 ∨ ¬ Current s x))
  retain : ∀ {s req t ys p n}, Good s → invoke s req = .ok (t,ys) →
    Live s p n → ¬ b.footprint s req p →
    Live t p n ∧ t.epoch p = s.epoch p ∧ ∀ i < n, t.mem (addr p i) = s.mem (addr p i)

variable {c : Context} {s t u : State} {b : Boundary} {k l : List Task}
  {v r j : Nat} {h : Heap} {ws : List Nat}

def Safe (c : Context) (s : State) := Good s.heap ∧ Ready c.info s
def Preserves (c : Context) (s t : State) := Safe c t ∧ Frame s.heap t.heap

theorem assign_eq (ds : List Nat) (ys : List Value) (a : State) :
    (assign a ds ys).heap = a.heap ∧ (assign a ds ys).tickets = a.tickets := by
  unfold assign
  generalize ds.zip ys = zs
  induction zs generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih => exact ih (bind a z.1 z.2.1 z.2.2)

theorem unchanged (a : Safe c s) (e : t.heap = s.heap) (d : t.tickets = s.tickets) :
    Preserves c s t := by
  unfold Preserves Safe Ready
  rw [e,d]
  exact ⟨a,Frame.refl _⟩

theorem tag_effect (a : Safe c s)
    (e : tag s.heap (s.val r) (s.gen r) ws = .ok h j) :
    Preserves c s (afterTag s h v r j ws) := by
  by_cases lt : s.val r < s.heap.entry
  · have eq := tag_old lt e
    subst h
    refine unchanged a rfl ?_
    simp [afterTag,bind,Nat.not_le_of_lt lt]
  have ge := Nat.le_of_not_lt lt
  have ns := Nat.not_lt_of_ge (Nat.le_trans a.1.table (Nat.le_trans a.1.entry ge))
  have q : ∃ z, load s.heap (s.val r) 0 (s.gen r) = .ok s.heap z := by
    unfold tag at e
    simp only [ns,↓reduceIte] at e
    cases d : load s.heap (s.val r) 0 (s.gen r) with
    | ok t z => exact ⟨z,by rw [(load_range a.1 d).1]⟩
    | violation => simp [d] at e
    | trap => simp [d] at e
  obtain ⟨z,d⟩ := q
  have gen : s.gen r = s.heap.epoch (s.val r) := by
    unfold load at d
    dsimp only at d
    split at d <;> try contradiction
    split at d <;> try contradiction
    split at d <;> simp_all
  simp only [tag,ns,↓reduceIte,d,reclaim,lt] at e
  cases w : tagWidth ws z with
  | none =>
    simp [w] at e
    obtain ⟨rfl,rfl⟩ := e
    refine unchanged a rfl ?_
    simp [afterTag,bind,w]
  | some n =>
    rw [w] at e
    cases m : park s.heap (s.val r) n with
    | ok t p =>
      simp only [m,Result.ok.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨own,reg,eq,_⟩ := park_inv m
      subst t
      exact ⟨⟨(park_local a.1 m).1,issue_ready a.1 a.2 own reg gen ws⟩,park_frame a.1 m⟩
    | violation => simp [m] at e
    | trap => simp [m] at e

theorem set_effect (a : Safe c s) {e : Exp} (ok : setExp c s v e = .ok t) :
    Preserves c s t := by
  cases e with
  | bin op x y =>
    simp only [setExp] at ok
    split at ok <;> cases ok
    exact unchanged a rfl rfl
  | tag p =>
    cases p with
    | const => contradiction
    | var r =>
      simp only [setExp,openTag,next] at ok
      split at ok <;> cases ok
      exact tag_effect a (by assumption)
  | make xs key =>
    simp only [setExp,build,next] at ok
    split at ok
    · next h p d =>
        cases ok
        obtain ⟨g,f⟩ := make_frame a.1 d
        exact ⟨⟨g,by simp [Ready,bind,barrier]⟩,f⟩
    · contradiction
    · contradiction
  | load p off =>
    cases p with
    | const => contradiction
    | var =>
      simp only [setExp,next] at ok
      split at ok
      · contradiction
      split at ok <;> cases ok
      exact unchanged a rfl rfl
  | load8 => contradiction

theorem release_effect {ds : List Nat} {root : Option Nat} (a : Good s.heap)
    (e : release c s ds root = .ok h j) : Good h ∧ Frame s.heap h := by
  unfold release at e
  split at e
  · unfold callPtr reclaim at e
    split at e
    · cases e; exact ⟨a,Frame.refl _⟩
    split at e
    · exact ⟨(park_local a e).1,park_frame a e⟩
    · cases e; exact ⟨a,Frame.refl _⟩
  · cases e; exact ⟨a,Frame.refl _⟩

theorem call_effect (spec : CallSpec b c.invoke) (a : Safe c s)
    {ds : List Nat} {req : Request} {root : Option Nat}
    (e : call c s ds req root = .ok t) : Preserves c s t ∧ t.tickets = [] := by
  unfold call at e
  split at e
  · contradiction
  next h ys eq =>
    obtain ⟨g,f⟩ := spec.effect a.1 eq
    have d := assign_eq ds ys {barrier s with heap := h}
    simp only [next] at e
    split at e
    · next u p m =>
        cases e
        have z := release_effect (by rw [d.1]; exact g) m
        rw [d.1] at z
        refine ⟨⟨⟨z.1,?_⟩,f.trans z.2⟩,d.2⟩
        intro x hx
        rw [show _ = [] from d.2] at hx
        contradiction
    · contradiction
    · contradiction

theorem step_effect (spec : CallSpec b c.invoke) (a : Safe c s)
    (e : Step c s k t l) : Preserves c s t := by
  cases e with
  | set ok => exact set_effect a ok
  | direct ok => exact (call_effect spec a ok).1
  | indirect _ ok => exact (call_effect spec a ok).1
  | join =>
    apply unchanged a
    · exact (assign_eq _ _ _).1
    · exact (assign_eq _ _ _).2
  | choose | endCase =>
    have eq : ∀ w j, (arm c.info s w j).heap = s.heap := by intro w j; cases w <;> rfl
    refine ⟨⟨?_,arm_ready a.2 _ _⟩,?_⟩
    · rw [eq]; exact a.1
    · rw [eq]; exact Frame.refl _

theorem steps_effect (spec : CallSpec b c.invoke) (a : Safe c s)
    (e : Steps c s k t l) : Preserves c s t := by
  induction e with
  | nil => exact ⟨a,Frame.refl _⟩
  | cons one _ ih =>
    have m := step_effect spec a one
    have d := ih m.1
    exact ⟨d.1,m.2.trans d.2⟩

theorem run_effect (spec : CallSpec b c.invoke) (a : Safe c s)
    {f : Body} {out : Exit} (e : Run c f s t out) : Preserves c s t := by
  obtain ⟨_,path,_⟩ := e
  exact steps_effect spec a path

end Surface.Wasm.Memory.Path
