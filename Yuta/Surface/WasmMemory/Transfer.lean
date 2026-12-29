import Yuta.Surface.WasmMemory.Typing
namespace Surface.Wasm.Memory.Path
open Pool

variable {h t : Heap} {g : Grow} {xs : List Nat} {p : Nat}

theorem make_layout {eligible : Bool} (e : make h eligible xs g = .ok t p) : t.sizes = h.sizes ∧ t.start = h.start := by
  have fresh : ∀ u q, alloc h xs.length g = .ok u q → u.sizes = h.sizes ∧ u.start = h.start := by
    intro u q d
    unfold alloc at d
    dsimp only at d
    split at d <;> try contradiction
    split at d <;> try contradiction
    split at d <;> cases d
    exact ⟨rfl,rfl⟩
  unfold make at e
  split at e
  · next u q d =>
      have eq : u.sizes = h.sizes ∧ u.start = h.start := by
        split at d
        · unfold spend at d
          split at d
          · contradiction
          split at d
          · exact fresh _ _ d
          unfold pop at d
          dsimp only at d
          repeat first | contradiction | split at d
          cases d; exact ⟨rfl,rfl⟩
        · exact fresh _ _ d
      unfold write at e
      repeat first | contradiction | split at e
      cases e; exact eq
  · next _ bad => exact False.elim (bad t p e)

theorem make_sizes (e : make h true xs g = .ok t p) : t.sizes = h.sizes := (make_layout e).1

variable {s u : State} {ns : Bank} {c : Context} {api : Interface} {k l : List Task}
    {a b : Facts} {ts : Types} {mark : Label}

theorem drop_backed {r : Nat} (good : Good s.heap) (back : Backed s.heap ns)
    (ret : Returned s u r) :
    Backed u.heap (removeAt ns (s.val r)) ∧ u.heap.sizes = s.heap.sizes := by
  obtain ⟨_,own,_,e,_⟩ := ret
  rw [e]
  exact ⟨back.park good own,rfl⟩

def Transferred (c : Context) (api : Interface) (s : State) (ns : Bank)
    (k : List Task) (u : State) :=
  ∃ ys, Answer api c s ns ys k ∧ Backed u.heap (update c.plan api (view s) ns (view u) ys k) ∧
    u.heap.sizes = s.heap.sizes

theorem transfer_set {v : Nat} {e : Exp} {rest : List Task}
    (good : Good s.heap) (back : Backed s.heap ns)
    (need : Needs api (view s) ns a (.ins (.set v e)::rest))
    (ok : setExp c s v e = .ok u) :
    Transferred c api s ns (.ins (.set v e)::rest) u := by
  refine ⟨{},rfl,?_⟩
  cases e with
  | bin =>
    simp only [setExp] at ok
    split at ok <;> cases ok
    exact ⟨back,rfl⟩
  | load8 => contradiction
  | load x off =>
    cases x with
    | const => contradiction
    | var =>
      simp only [setExp,next] at ok
      split at ok <;> try contradiction
      split at ok <;> cases ok
      exact ⟨back,rfl⟩
  | tag x =>
    cases x with
    | const => contradiction
    | var r =>
      by_cases eq : u.heap = s.heap
      · simp only [update,eq]
        refine ⟨?_,trivial⟩
        by_cases h : (view s).entry ≤ (view s).val r ∧ widths c.plan v r ≠ []
        · rw [ite_eq_left h]; exact back.filter _
        · rw [ite_eq_right h]; exact back
      · have d := tag_return (v := v) (r := r) (ws := widths c.plan v r) good ok eq
        have ge : s.heap.entry ≤ s.val r := by
          apply Nat.le_of_not_lt
          intro lt
          simp only [setExp,openTag,next] at ok
          split at ok <;> try contradiction
          next _ _ m =>
            cases ok
            exact eq (tag_old lt m)
        simp only [update]
        rw [ite_eq_left (show (view s).entry ≤ (view s).val r ∧ widths c.plan v r ≠ [] from ⟨ge,d.1⟩)]
        exact drop_backed good back d.2
  | make ops key =>
    simp only [setExp,build,next] at ok
    split at ok <;> try contradiction
    next h p d =>
      cases ok
      have pos : 0 < ops.length ∧ ops.length < limit := need
      have valid := make_safe (xs := ops.map fun x => (eval s x).1) good
        (by simpa using pos.1) (by simpa using pos.2) true c.grow
      rw [d] at valid
      simp only [update,view,Path.bind,put_at]
      exact ⟨back.make good d valid,make_sizes d⟩

theorem transfer_bank (calls : CallEffects api c.invoke) (good : Good s.heap)
    (back : Backed s.heap ns) (reg : api.required ⊆ s.heap.sizes) (need : Needs api (view s) ns a k)
    (one : Step c s k u l) (auditOK : audit ts a s k = .ok b) :
    Transferred c api s ns k u := by
  cases one with
  | set ok => exact transfer_set good back need ok
  | direct ok =>
    unfold call at ok
    split at ok
    · contradiction
    next t ys d =>
      rename_i ds id args rest
      obtain ⟨bs,b,post⟩ := calls.returned good back (req := directReq (view s) id args)
        (need s.heap rfl rfl good back reg) rfl d
      have sz := calls.sizes d
      simp only [next,release] at ok
      cases ok
      refine ⟨⟨ys,bs⟩,⟨t,d,reg,b,post⟩,?_⟩
      simp only [update,assign_eq]
      exact ⟨b,sz⟩
  | indirect get ok =>
    rename_i ds r args req
    obtain ⟨_,_,_,_,_,ne,_⟩ := scan_ptr (a := a) (b := b) (ts := ts)
      (ds := ds) (r := r) (xs := args) auditOK
    refine ⟨{},rfl,?_⟩
    by_cases eq : u.heap = s.heap
    · rw [eq]
      simp only [update]
      split
      · exact ⟨back.filter _,trivial⟩
      · exact ⟨back,trivial⟩
    · have ret := ptr_return calls.unpack ne get ok eq
      have ge : s.heap.entry ≤ s.val r := by
        apply Nat.le_of_not_lt
        intro lt
        unfold call at ok
        split at ok <;> try contradiction
        next h ys e =>
          have indirect : req.indirect = true := by
            unfold request at get
            split at get <;> cases get
            rfl
          have same := calls.unpack _ _ _ _ indirect e
          subst h
          cases ds with
          | nil => contradiction
          | cons d rest =>
            simp only [release,assign_other ne,(assign_eq _ _ _).1,barrier,callPtr,reclaim,
              lt,↓reduceIte,next] at ok
            cases ok; contradiction
      simp only [update,view,ge,↓reduceIte]
      exact drop_backed good back ret
  | choose | endCase =>
    have same : ∀ w j, (arm c.info s w j).heap = s.heap := by intro w j; cases w <;> rfl
    refine ⟨{},rfl,?_⟩
    rw [same]; exact ⟨back,rfl⟩
  | join =>
    refine ⟨{},rfl,?_⟩
    rw [(assign_eq _ _ _).1]
    exact ⟨back,rfl⟩

theorem corresponds_next (typed : Typing ts c api mark) (calls : CallEffects api c.invoke)
    (reg : api.required ⊆ s.heap.sizes) (inv : Corresponds c mark a k s ns)
    (one : Step c s k u l) (ok : audit ts a s k = .ok b) :
    ∃ more, u.heap.sizes = s.heap.sizes ∧ Corresponds c mark b l u more := by
  obtain ⟨ys,d,back,sz⟩ := transfer_bank calls inv.safe.1 inv.placed reg
    (typed.shape inv.assigned).operands one ok
  exact ⟨_,sz,(step_effect calls.success inv.safe one).1,typed.transfer inv.assigned inv.safe inv.placed one ok d,
    back,by rw [sz]; exact inv.registered⟩
end Surface.Wasm.Memory.Path
