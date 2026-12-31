import research.MemoryReuse.LinkedOwnership
import research.MemoryReuse.PrivateReach
namespace Yuta.Memory.Transfer
open Model Fundamental
open YutaUsage (Mode)

def Policy (share : Nat → Prop) (s : State) :=
  Permitted share s ∧ ∀ i b, cell (heapOf s) i = some b → ¬ share i →
    b.refs = none ∧ incoming (heapOf s) (roots s) i = 1

/-- Only copyable cells may be reached from both sides of the call. -/
def Isolated (share : Nat → Prop) (h : Heap) (i : Nat) (r : List Value) :=
  ∀ j, Reach h [.ptr i] j → Reach h r j → share j

theorem reachable {h i j a r} (l : Ledger a h (.ptr i :: r))
    (q : Reach h [.ptr i] j) : ∃ b, cell h j = some b := by
  cases q with
  | root hit =>
    simp at hit
    subst j
    exact l.live (.head _)
  | field _ get hit => exact l.target (List.mem_append_right _ (fieldEdge get hit))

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
    (m : Mode) (v : Value) :=
  ∀ i, v = .ptr i →
    Stable share h t i ∧ Isolated share h i (.ptr f :: vals xs) ∧ Isolated share t i (vals (fs ++ xs)) ∧
    (¬ share i → m = linear ∧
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
    (on : Mode.live m = true)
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
    simp only [List.count_cons] at one ⊢
    omega
  have sep' : Isolated share t i (vals (fs ++ xs)) :=
    separate (fun j b e no => (after.2 j b e no).2) after.1.2 (fun _ => reachable right)
  have keep := stable (share := share) left right (fun j b e no => (before.2 j b e no).1)
    (fun j b e no => (after.2 j b e no).1)
  refine ⟨keep,sep,sep',?_⟩
  intro no
  have nr : m ≠ reuse := fun eq =>
    no (after.1.1 ⟨m,.ptr i⟩ (.head _) eq i rfl)
  have lin : m = linear := by
    cases m with
    | pass d => cases d <;> first | rfl | contradiction
    | _ => contradiction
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

theorem widen {h r s j} (p : Reach h r j) (inc : ∀ v ∈ r, v ∈ s) : Reach h s j := by
  induction p with
  | root hit => exact .root (inc _ hit)
  | field _ e m ih => exact .field ih e m

theorem partition {share s a} (pol : Policy share s) (acc : Ledger a (heapOf s) (roots s)) :
    Separated share s := by
  rintro f rfl left right eq j l r
  obtain ⟨i,mem,p⟩ := oneRoot l
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  let rest := pre ++ post ++ right
  have counts : ∀ k, (roots (.active f)).count (.ptr k) =
      (Value.ptr i :: rest).count (.ptr k) := by
    intro k
    rw [eq]
    simp only [rest,List.count_append,List.count_cons]
    omega
  have ledger : Ledger a f.heap (.ptr i :: rest) := acc.change counts
  have one : ∀ k b, cell f.heap k = some b → ¬ share k →
      incoming f.heap (.ptr i :: rest) k = 1 := by
    intro k b e no
    have z := (pol.2 k b e no).2
    unfold incoming at z ⊢
    rw [counts] at z
    exact z
  exact separate one pol.1.2 (fun _ => reachable ledger) j p
    (widen r (fun _ hit => List.mem_append_right _ hit))

/-- No call site, argument evidence, runtime ledger or initial ownership
    certificate is supplied by the user. The same type map covers all steps. -/
def Safe (sig : _root_.Yuta.Typing.Sig) (t : Yuta.Term.Expr) (p : Program) :=
  Guarantees sig t p ∧
  ∃ names ty, Origin sig t p names ty ∧
    (∀ n, Policy (shareAt sig ty) (run n (init p))) ∧
    (∀ n, Separated (shareAt sig ty) (run n (init p))) ∧
    ∀ n bs ops stack h,
      run n (init p) = .active ⟨bs,.app::ops,stack,h,[]⟩ →
      Boundary (shareAt sig ty) bs ops stack h (run (n+1) (init p))

theorem automatically {sig t p} (g : Guarantees sig t p) : Safe sig t p := by
  have plan := g.2.2.2.1
  obtain ⟨names,ty,origin,valid⟩ := g.2.2.2.2
  have pol : ∀ n, Policy (shareAt sig ty) (run n (init p)) := fun n => (valid n).2
  refine ⟨g,names,ty,origin,pol,?_,?_⟩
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

open Yuta.Term Yuta.Admission
open Surface (Kernel)

def AllCalls (d : Kernel) (t : Expr) :=
  AllResults d.fams.sig ((scope d.module.items).at_ t)
    (Safe d.fams.sig ((scope d.module.items).at_ t))

theorem accepted {d : Kernel} {t A : Expr}
    (check : d.accepts t A = true) (full : Whole d.module.items) :
    AllCalls d (d.entry t) :=
  (Surface.Kernel.memory check full).map fun _ g => automatically g

theorem linked {d p out : Kernel} {fills rename act}
    (made : d.link p fills rename act = some out) (whole : Whole out.module.items) :
    ∃ r, Link.Route d p out fills r ∧ ∀ t A, p.accepts t A = true →
      AllCalls out (Yuta.Metatheory.run r.sub (p.entry t)) := by
  obtain ⟨r,path,all⟩ := Link.linked made whole
  exact ⟨r,path,fun t A ok => AllResults.map (all t A ok) fun _ closed => automatically closed.1⟩

theorem chain {p out : Kernel} {f g t A}
    (path : Link.Chain p out f g) (whole : Whole out.module.items) (ok : p.accepts t A = true) :
    AllCalls out (f (p.entry t)) :=
  AllResults.map (path.finish whole ok) fun _ closed => automatically closed.1

#print axioms accepted
#print axioms linked
#print axioms chain
end Yuta.Memory.Transfer
