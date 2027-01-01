import Yuta.Ownership_Memory_Acceptance

namespace Yuta.Memory.Transfer
open Model

/-- Distinct parents contribute distinct edges, even for identical boxes. -/
theorem twoParents {h : Heap} {i j : Nat} {b c : Box} {v : Value}
    (left : cell h i = some b) (right : cell h j = some c)
    (x : v ∈ vals b.fields) (y : v ∈ vals c.fields)
    (ne : i ≠ j) : 2 ≤ (edges h).count v := by
  have still : cell (h.set i none) j = some c := by rw [setOther ne, right]
  have pos := List.count_pos_iff.mpr (fieldEdge still y)
  have first := List.count_pos_iff.mpr x
  have eq := updateEdges (getCell left) none v
  change (edges (h.set i none)).count v + (vals b.fields).count v =
    (edges h).count v + 0 at eq
  omega

/-- A root with a single incoming reference is unreachable from the other roots. -/
theorem exclusiveRoot {h : Heap} {left right : List Value} {i : Nat}
    (mem : Value.ptr i ∈ left) (one : incoming h (left ++ right) i = 1) :
    ¬ Reach h right i := by
  simp only [incoming,List.count_append] at one
  have := List.count_pos_iff.mpr mem
  intro path
  cases path with
  | root hit =>
    have := List.count_pos_iff.mpr hit
    omega
  | field _ get hit =>
    have := List.count_pos_iff.mpr (fieldEdge get hit)
    omega

/-- Each private node has a unique incoming edge, so two paths from disjoint
    root positions can meet only at shareable nodes. -/
theorem separate {h : Heap} {share : Nat → Prop} {left right : List Value}
    (unique : ∀ j b, cell h j = some b → ¬ share j → incoming h (left ++ right) j = 1)
    (children : Children share h)
    (live : ∀ j, Reach h left j → ∃ b, cell h j = some b) :
    ∀ j, Reach h left j → Reach h right j → share j := by
  intro j path
  induction path with
  | @root j mem =>
    intro other
    apply Classical.byContradiction; intro no
    obtain ⟨b,e⟩ := live j (.root mem)
    exact exclusiveRoot mem (unique j b e no) other
  | @field j k b path get hit ih =>
    intro other
    apply Classical.byContradiction; intro no
    obtain ⟨c,e⟩ := live j (.field path get hit)
    have one := unique j c e no
    simp only [incoming,List.count_append] at one
    cases other with
    | root inRest =>
      have := List.count_pos_iff.mpr inRest
      have := List.count_pos_iff.mpr (fieldEdge get hit)
      omega
    | @field _ k' b' path' get' hit' =>
      by_cases eq : k = k'
      · subst k'
        exact no (children k b get (ih path') j hit)
      · have := twoParents get get' hit hit' eq
        omega

#print axioms separate

theorem widen {h r s j} (p : Reach h r j) (inc : ∀ v ∈ r, v ∈ s) : Reach h s j := by
  induction p with
  | root hit => exact .root (inc _ hit)
  | field _ e m ih => exact .field ih e m

def Policy (share : Nat → Prop) (s : State) :=
  Permitted share s ∧ ∀ i b, cell (heapOf s) i = some b → ¬ share i →
    b.refs = none ∧ incoming (heapOf s) (roots s) i = 1

/-- Only copyable cells may be reached from both sides of the call. -/
def Isolated (share : Nat → Prop) (h : Heap) (i : Nat) (r : List Value) :=
  ∀ j, Reach h [.ptr i] j → Reach h r j → share j

theorem reachable {h i j a r} (l : Ledger a h (.ptr i :: r))
    (q : Reach h [.ptr i] j) : ∃ b, cell h j = some b := by
  exact l.reachLive (widen q (fun _ m => by simp at m; simp [m]))

/-- The same allocation history and a live root on each side suffice to
    transport every field path, even when counts on shared boxes change. -/
theorem preserveReach {a h t i j r s}
    (l : Ledger a h (.ptr i :: r)) (q : Ledger a t (.ptr i :: s))
    (reach : Reach h [.ptr i] j) : Reach t [.ptr i] j := by
  induction reach with
  | root hit => exact .root hit
  | field _ e member ih =>
    obtain ⟨b,get⟩ := reachable q ih
    have same := (l.matchBox _ _ e).1.symm.trans (q.matchBox _ _ get).1
    have eq := (Prod.mk.inj (Option.some.inj same)).2
    exact .field ih get (eq ▸ member)

def Stable (share : Nat → Prop) (h t : Heap) (i : Nat) :=
  ∀ j, (Reach h [.ptr i] j ↔ Reach t [.ptr i] j) ∧
    (Reach h [.ptr i] j → ¬ share j → ∃ b, cell h j = some b ∧ cell t j = some b ∧ b.refs = none)

theorem stable {share h t i r s a}
    (l : Ledger a h (.ptr i :: r)) (q : Ledger a t (.ptr i :: s))
    (before : Private share h) (after : Private share t) : Stable share h t i := by
  intro j
  refine ⟨⟨preserveReach l q,preserveReach q l⟩,?_⟩
  intro reach no
  obtain ⟨⟨k,fs,refs⟩,e⟩ := reachable l reach
  obtain ⟨⟨k',fs',refs'⟩,e'⟩ := reachable q (preserveReach l q reach)
  have same := (l.matchBox _ _ e).1.symm.trans (q.matchBox _ _ e').1
  cases same
  have old : refs = none := before _ _ e no
  have new : refs' = none := after _ _ e' no
  subst refs refs'
  exact ⟨_,e,e',rfl⟩

def Movement (share : Nat → Prop) (h t : Heap) (f : Nat) (fs xs : List Slot)
    (m : YutaUsage.Grant) (v : Value) :=
  ∀ i, v = .ptr i →
    Stable share h t i ∧ Isolated share h i (.ptr f :: vals xs) ∧ Isolated share t i (vals (fs ++ xs)) ∧
    (¬ share i → m.runtime = .once ∧
      (∃ b, cell h i = some b ∧ cell t i = some b ∧ b.refs = none) ∧
      ¬ Reach h (.ptr f :: vals xs) i ∧ ¬ Reach t (vals (fs ++ xs)) i)

def Boundary (share : Nat → Prop) (bs : List (List Op)) (ops : List Op)
    (stack : List Slot) (h : Heap) (next : State) :=
  ∃ f m idx fs refs body t, cell h f = some ⟨.fn m idx,fs,refs⟩ ∧
    bs[idx]? = some body ∧ unpack h (.ptr f) = .ok (t,⟨.fn m idx,fs,refs⟩) ∧
    ((m.live = false ∧ ∃ xs, stack = ⟨linear,.ptr f⟩ :: xs ∧
      next = .active ⟨bs,body ++ ops,fs ++ xs,t,[]⟩) ∨
     (m.live = true ∧ ∃ v xs, stack = ⟨linear,.ptr f⟩ :: ⟨linear,v⟩ :: xs ∧
      next = .active ⟨bs,body ++ ops,⟨m,v⟩ :: (fs ++ xs),t,[]⟩ ∧
      Movement share h t f fs xs m v))

theorem ahead {s n} (ok : Sound (n+1) s) : Sound 1 (run n s) := by
  induction n generalizing s with
  | zero => exact ok
  | succ n ih => exact ih (preserve ok)

theorem prepare {bs ops xs h} (ok : Sound 1 (.active ⟨bs,.app::ops,xs,h,[]⟩)) :
    ∃ a f m idx fs refs body rest t ys, xs = ⟨linear,.ptr f⟩ :: rest ∧
      cell h f = some ⟨.fn m idx,fs,refs⟩ ∧
      Use bs .app (.fn m idx) fs rest ys body ∧
      unpack h (.ptr f) = .ok (t,⟨.fn m idx,fs,refs⟩) ∧
      Ledger a h (.ptr f :: vals rest) ∧ Ledger a t (vals fs ++ vals rest) := by
  obtain ⟨⟨a,stack,code⟩,⟨_,eq,st,l⟩,plan⟩ := ok
  dsimp only at eq st l plan
  subst code stack
  cases plan with
  | next rule _ =>
    cases rule with
    | new build _ _ => cases build
    | openBox found use =>
      simp only [List.nil_append,vals,List.map_cons] at l
      obtain ⟨⟨kind,slots,refs⟩,e⟩ := l.live (.head _)
      have same := (l.matchBox _ _ e).1
      rw [found] at same
      cases same
      obtain ⟨t,un,led⟩ := l.openBox e
      cases use with
      | erased off hit => exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,e,.erased off hit,un,l,led⟩
      | call on hit => exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,e,.call on hit,un,l,led⟩

theorem transfer {share bs ops f v xs h m fs t body a}
    (on : YutaUsage.Grant.live m = true)
    (before : Policy share (.active ⟨bs,.app::ops,⟨linear,.ptr f⟩::⟨linear,v⟩::xs,h,[]⟩))
    (after : Policy share (.active ⟨bs,body ++ ops,⟨m,v⟩::(fs ++ xs),t,[]⟩))
    (l : Ledger a h (.ptr f :: v :: vals xs))
    (q : Ledger a t (vals fs ++ v :: vals xs)) :
    Movement share h t f fs xs m v := by
  rintro i rfl
  have left : Ledger a h (.ptr i :: .ptr f :: vals xs) :=
    l.change (by intro j; simp only [List.count_cons]; omega)
  have right : Ledger a t (.ptr i :: vals (fs ++ xs)) :=
    q.change (by intro j; simp [vals,List.count_cons]; omega)
  have sep : Isolated share h i (.ptr f :: vals xs) := by
    apply separate _ before.1.2 (fun _ => reachable left)
    intro j b get no
    have one := (before.2 j b get no).2
    change incoming h (.ptr f :: .ptr i :: vals xs) j = 1 at one
    unfold incoming at one ⊢
    simp only [List.singleton_append,List.count_cons] at one ⊢
    omega
  have sep' : Isolated share t i (vals (fs ++ xs)) :=
    separate (fun j b e no => (after.2 j b e no).2) after.1.2 (fun _ => reachable right)
  have keep := stable (share := share) left right (fun j b e no => (before.2 j b e no).1)
    (fun j b e no => (after.2 j b e no).1)
  refine ⟨keep,sep,sep',?_⟩
  intro no
  have nr : m ≠ reuse := fun eq =>
    no (after.1.1 ⟨m,.ptr i⟩ (.head _) eq i rfl)
  have lin : m.runtime = .once := by
    rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  exact ⟨lin,(keep i).2 (.root (.head _)) no,fun z => no (sep i (.root (.head _)) z),
    fun z => no (sep' i (.root (.head _)) z)⟩

theorem boundary {share bs ops xs h}
    (ok : Sound 1 (.active ⟨bs,.app::ops,xs,h,[]⟩))
    (pre : Policy share (.active ⟨bs,.app::ops,xs,h,[]⟩))
    (post : Policy share (step (.active ⟨bs,.app::ops,xs,h,[]⟩))) :
    Boundary share bs ops xs h (step (.active ⟨bs,.app::ops,xs,h,[]⟩)) := by
  obtain ⟨a,f,m,idx,fs,refs,body,rest,t,ys,rfl,get,use,un,l,q⟩ := prepare ok
  refine ⟨f,m,idx,fs,refs,body,t,get,?_,un,?_⟩
  · cases use <;> assumption
  cases use with
  | erased off found =>
    refine .inl ⟨off,_,rfl,?_⟩
    simp [step,advance,advanceWith,execute,executeWith,un,bind,Except.bind,off,enter,found,pure,Except.pure]
  | @call _ _ _ _ v tail on found =>
    right
    refine ⟨on,_,_,rfl,?_⟩
    simp only [step,advance,advanceWith,execute,executeWith,un,bind,Except.bind,on,enter,found,
      pure,Except.pure,Bool.not_true,Bool.false_eq_true,↓reduceIte] at post ⊢
    exact ⟨trivial,transfer on pre post l q⟩


/-- At every active step, any split of the roots separates the private
    subgraphs. Roots include the release queue, not just the operand stack. -/
def Separated (share : Nat → Prop) (s : State) :=
  ∀ f, s = .active f → ∀ left right, roots s = left ++ right →
    ∀ j, Reach f.heap left j → Reach f.heap right j → share j

theorem oneRoot {h r j} (p : Reach h r j) :
    ∃ i, Value.ptr i ∈ r ∧ Reach h [.ptr i] j := by
  induction p with
  | root mem => exact ⟨_,mem,.root (.head _)⟩
  | field _ get mem ih =>
    obtain ⟨i,m,q⟩ := ih
    exact ⟨i,m,.field q get mem⟩

theorem partition {share s a} (pol : Policy share s) (acc : Ledger a (heapOf s) (roots s)) :
    Separated share s := by
  rintro f rfl left right eq
  rw [eq] at acc
  refine separate (fun j b e no => ?_) pol.1.2 (fun _ p =>
    acc.reachLive (widen p (fun _ m => List.mem_append_left _ m)))
  rw [← eq]
  exact (pol.2 j b e no).2

/-- No call site, argument evidence, runtime ledger or initial ownership
    certificate is supplied by the user. The same type map covers all steps. -/
theorem automatically {sig t p} (g : Guarantees sig t p) :
  ∃ names ty, Origin sig t p names ty ∧
    (∀ n, Policy (shareAt sig ty) (run n (init p))) ∧
    (∀ n, Separated (shareAt sig ty) (run n (init p))) ∧
    ∀ n bs ops stack h,
      run n (init p) = .active ⟨bs,.app::ops,stack,h,[]⟩ →
      Boundary (shareAt sig ty) bs ops stack h (run (n+1) (init p)) := by
  have plan := g.2.2.2.1
  obtain ⟨names,ty,origin,valid⟩ := g.2.2.2.2
  have pol : ∀ n, Policy (shareAt sig ty) (run n (init p)) := fun n => (valid n).2
  refine ⟨names,ty,origin,pol,?_,?_⟩
  · intro n
    obtain ⟨_,ledger⟩ := accounts plan n
    exact partition (pol n) ledger
  intro n bs ops stack h eq
  have ok : Sound 1 (run n (init p)) :=
    ahead (s := init p) ⟨_,⟨rfl,rfl,rfl,empty⟩,plan (n+1)⟩
  have pre := pol n
  have post := pol (n+1)
  rw [Model.run_add,eq] at post ⊢
  rw [eq] at ok pre
  exact boundary ok pre post

#print axioms automatically
end Yuta.Memory.Transfer
