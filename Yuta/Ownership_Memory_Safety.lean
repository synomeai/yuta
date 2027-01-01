import Yuta.Ownership_Memory_Rules

/-! Model theorems about scheduled erased programs. Scheduling is a
separate obligation for the translation from the kernel. -/
namespace Yuta.Memory.Model

def Sound (n : Nat) : State → Prop
  | .active s => ∃ c, Realizes s.blocks c s ∧ Plan s.blocks n c
  | .done h v => ∃ a, Ledger a h [v]
  | .failed _ => False

variable {n : Nat} {p : Program} {s : State} {h : Heap} {a : History}
  {r : List Value} {v : Value} {i : Nat} {b : Box}

theorem pending {bs c x xs}
    (l : Ledger c.history h ((x::xs) ++ vals c.stack)) (q : Plan bs n c) :
    Sound n (step (.active (frame bs c h (x::xs)))) := by
  cases x with
  | unit | moved =>
    exact ⟨c,⟨rfl,rfl,rfl,l.change (by simp)⟩,q⟩
  | ptr i =>
    obtain ⟨b,e⟩ := l.live (List.mem_cons_self ..)
    obtain ⟨t,last,f,g,_⟩ := l.remove e
    have z : step (.active (frame bs c h (.ptr i::xs))) =
        .active (frame bs c t ((if last then vals b.fields else []) ++ xs)) := by
      cases last <;> simp [frame,step,advance,advanceWith,f,read,getCell e,bind,Except.bind,
        pure,Except.pure,vals] <;> rfl
    rw [z]
    exact ⟨c,⟨rfl,rfl,rfl,by simp only [frame,List.append_assoc]; exact g⟩,q⟩

theorem preserve (ok : Sound (n+1) s) : Sound n (step s) := by
  cases s with
  | failed => exact False.elim ok
  | done => exact ok
  | active s =>
    obtain ⟨c,⟨_,eq,st,l⟩,plan⟩ := ok
    obtain ⟨bs,ops,stack,h,ps⟩ := s
    dsimp only at eq st l plan
    subst ops stack
    cases ps with
    | cons x xs => exact pending l plan.short
    | nil =>
      cases plan with
      | done => exact ⟨_,l⟩
      | next rule rest =>
        obtain ⟨t,z,m⟩ := rule.run l
        change Sound n (step (.active (frame bs c h)))
        rw [z]
        exact ⟨_,by rw [m.1]; exact m,by rw [m.1]; exact rest⟩

theorem many (ok : Sound n s) : Sound 0 (run n s) := by
  induction n generalizing s with
  | zero => exact ok
  | succ n ih => exact ih (preserve ok)

theorem invariant (plan : Scheduled p) (n : Nat) : Sound 0 (run n (init p)) :=
  many (s := init p) ⟨_,⟨rfl,rfl,rfl,empty⟩,plan n⟩

theorem safe (plan : Scheduled p) (n : Nat) (e : Fault) :
    run n (init p) ≠ .failed e := by
  intro fail
  have ok := invariant plan n
  rw [fail] at ok
  exact ok

inductive Reach (h : Heap) (r : List Value) : Nat → Prop where
  | root {i : Nat} : Value.ptr i ∈ r → Reach h r i
  | field {i j : Nat} {b : Box} : Reach h r j → cell h j = some b → Value.ptr i ∈ vals b.fields → Reach h r i

theorem Ledger.reached {i : Nat} {b : Box} (l : Ledger a h r) (e : cell h i = some b) : Reach h r i := by
  have pos := (l.matchBox _ _ e).2.1
  have bal := l.balance i
  simp only [rc,e,Option.map_some,Option.getD_some,incoming] at bal
  by_cases z : Value.ptr i ∈ r
  · exact .root z
  have n := List.count_eq_zero_of_not_mem z
  have m : Value.ptr i ∈ edges h := List.count_pos_iff.mp (by omega)
  obtain ⟨x,mem,w⟩ := List.mem_flatMap.mp m
  cases x with
  | none => simp [fields] at w
  | some c =>
    obtain ⟨j,lt,f⟩ := List.getElem_of_mem mem
    have g : cell h j = some c := by simp [cell,List.getElem?_eq_getElem lt,f]
    have older := (l.matchBox _ _ g).2.2 i w
    exact .field (l.reached g) g w
termination_by h.length - i
decreasing_by omega

theorem Ledger.reachLive (l : Ledger a h r) (m : Reach h r i) :
    ∃ b, cell h i = some b := by
  cases m with
  | root z => exact l.live z
  | field _ e w => exact l.target (List.mem_append_right _ (fieldEdge e w))

theorem noLeaks (plan : Scheduled p) (stop : run n (init p) = .done h v) (i : Nat) :
    (∃ b, cell h i = some b) ↔ Reach h [v] i := by
  have ok := invariant plan n
  rw [stop] at ok
  obtain ⟨_,l⟩ := ok
  exact ⟨fun ⟨_,e⟩ => l.reached e,l.reachLive⟩

def heapOf : State → Heap
  | .active f => f.heap
  | .done h _ => h
  | .failed _ => []

def roots : State → List Value
  | .active f => f.pending ++ vals f.stack
  | .done _ v => [v]
  | .failed _ => []

theorem accounts (plan : Scheduled p) (n : Nat) :
    ∃ a, Ledger a (heapOf (run n (init p))) (roots (run n (init p))) := by
  have ok := invariant plan n
  cases z : run n (init p) with
  | failed => rw [z] at ok; exact False.elim ok
  | done => rw [z] at ok; exact ok
  | active =>
    rw [z] at ok
    obtain ⟨c,⟨_,_,st,l⟩,_⟩ := ok
    exact ⟨_,by simp only [heapOf,roots,st]; exact l⟩

theorem ownership (plan : Scheduled p) (atStep : run n (init p) = s)
    (e : cell (heapOf s) i = some b) (exclusive : b.refs = none) :
    incoming (heapOf s) (roots s) i = 1 := by
  subst s
  obtain ⟨_,l⟩ := accounts plan n
  rw [← l.balance]
  simp [rc,e,count,exclusive]

end Yuta.Memory.Model
