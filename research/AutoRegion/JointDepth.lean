import JointInput
import Yuta.Surface.Direct

/-! A depth limit is an observation bound. Increasing it preserves the
interpreted heap, including all captured environments and addresses. -/
namespace AutoRegion.Joint.Depth
open Yuta.Term Surface.Machine
variable {α β : Type}

def Ext (x y : Run α) := ∀ s, x s = .error tooDeep ∨ x s = y s

theorem Ext.same (x : Run α) : Ext x x := fun _ => .inr rfl

theorem Ext.bind {x y : Run α} {f g : α → Run β} (e : Ext x y)
    (k : ∀ a, Ext (f a) (g a)) : Ext (x >>= f) (y >>= g) := by
  intro s
  change (x s >>= fun z => f z.1 z.2) = _ ∨
    (x s >>= fun z => f z.1 z.2) = (y s >>= fun z => g z.1 z.2)
  rcases e s with h|h
  · rw [h]; exact .inl rfl
  rw [← h]
  cases x s with
  | error => exact .inr rfl
  | ok z => exact k z.1 z.2

private theorem args {x y : Code → Run Ptr} (ih : ∀ c, Ext (x c) (y c)) (xs : List Code) :
    Ext (xs.mapM x) (xs.mapM y) := by
  induction xs with
  | nil => exact .same _
  | cons a _ h =>
    rw [List.mapM_cons,List.mapM_cons]
    exact (ih a).bind fun _ => h.bind fun _ => .same _

variable {n m : Nat}
private theorem enter (ih : ∀ g c, Ext (eval n g c) (eval m g c)) (p x : Ptr) :
    Ext (applyFn (eval n) p x) (applyFn (eval m) p x) := by
  unfold applyFn
  refine (Ext.same (load p)).bind ?_
  rintro (_|(_|_|_)) <;> first | exact .same _ | exact ih _ _

private theorem fields (ih : ∀ g c, Ext (eval n g c) (eval m g c))
    {f g : Ptr → Run Ptr} (again : ∀ p, Ext (f p) (g p)) (p : Ptr) (xs : List (Ptr × Bool)) :
    Ext (feed (applyFn (eval n)) f p xs) (feed (applyFn (eval m)) g p xs) := by
  induction xs generalizing p with
  | nil => exact .same _
  | cons x xs h =>
    obtain ⟨x,b⟩ := x
    rw [feed,feed]
    refine (enter ih p x).bind fun u => ?_
    cases b
    · exact h _
    · exact (again x).bind fun r => (enter ih u r).bind h

theorem extend (n d : Nat) :
    (∀ g c, Ext (eval n g c) (eval (n+d) g c)) ∧
    ∀ g rs bs p, Ext (dispatch n g rs bs p) (dispatch (n+d) g rs bs p) := by
  induction n with
  | zero =>
    constructor
    · intro g c s; rw [eval]; exact .inl rfl
    · intro g rs bs p s; rw [dispatch]; exact .inl rfl
  | succ n h =>
    obtain ⟨ih,again⟩ := h
    rw [Nat.succ_add]
    constructor
    · intro g c
      rw [eval,eval]
      cases c <;> simp only [Code.layer,Eval.binary,Eval.split]
      case call f x => exact (ih g f).bind fun p => (ih g x).bind fun q => enter ih p q
      case pair _ _ x y => exact (ih g x).bind fun _ => (ih g y).bind fun _ => .same _
      case node _ _ xs => exact (args (ih g) xs).bind fun _ => .same _
      case elim rs bs x => exact (ih g x).bind (again g rs bs)
      case split x body =>
        refine (ih g x).bind fun p => (Ext.same (load p)).bind ?_
        rintro (_|(_|_|_)) <;> first | exact .same _ | exact ih _ _
      all_goals exact .same _
    · intro g rs bs p
      rw [dispatch,dispatch]
      refine (Ext.same (load p)).bind ?_
      rintro (_|(⟨_,j,xs⟩|_|_)) <;> try exact .same _
      simp only [withArm,Eval.select]
      cases rs[j]? <;> cases bs[j]? <;> try exact .same _
      exact (ih g _).bind fun f => fields ih (again g rs bs) f _


open Yuta.Admission
variable {D : Fams} {t : Expr}

private theorem noGrant (t : Expr) : ({} : Scope).consume t = none := by
  cases e : ({} : Scope).consume t with
  | none => rfl
  | some i => have h := (Scope.consume_iff.mp e).2; simp at h

theorem ordinary (q : Issued D {} t) (n : Nat) :
    runIssued {} q [] [] n #[] =
      Joint.run n (project none (plan 0 q.cost.den) []) (q.output.code []) #[] := by
  unfold runIssued execute
  rw [noGrant]
  cases e : destination none (q.output.code []) with
  | none => rfl
  | some i => cases (selected e).1

abbrev reference (q : Issued D {} t) (n : Nat) := runIssued {} q [] [] n #[]

theorem deeper (q : Issued D {} t) {i j : Nat} (le : i ≤ j) :
    reference q i = .error tooDeep ∨ reference q i = reference q j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold reference
  rw [ordinary,ordinary]
  unfold Joint.run
  simp only [StateT.run]
  rcases (extend i d).1 (project none (plan 0 q.cost.den) []) (q.output.code []) #[] with h|h
  · rw [h]; exact .inl rfl
  · rw [h]; exact .inr rfl

open Research.Ownership (noneHeld)

theorem reference_eq (q : Issued D {} t) (i : Nat) :
    reference q i = (eval i [] (q.output.code []) #[]).map trimResult := by
  rw [reference,ordinary,Joint.run]
  simp only [StateT.run,trim,Array.size_empty,Nat.zero_max,project,plan,List.ofFn_zero,List.map_nil]
  cases eval i [] (q.output.code []) #[] <;> rfl

def Safe (q : Issued D {} t) (x : Value) (answer : E (Ptr × Store)) :=
  Returned (receive {} (({} : Scope).consume t) (q.output.code []) (Root.of t)
    ⟨.pass .linear,q.ty⟩) [] [] Yuta.Metatheory.zero #[] Research.Ownership.empty
    noneHeld noneHeld 1 x answer

theorem eventually (ready : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    ∃ x n, Holds D true x (({} : Scope).at_ t) ∧
      ∀ k ≥ n, Safe q x (reference q k) := by
  have seed : DirectHeap.Input D {} {} q.cost.den [] [] #[] Research.Ownership.empty
      noneHeld noneHeld := .empty fun i e => e (by
        rw [DirectHeap.outsideCost q.admit i (Nat.zero_le _)]; rfl)
  have ev := issuedLayout ready q (live := []) (ρ := Expr.var)
    (seed.fr.use id (fun _ _ ask => ask.1)) seed.perm seed.env seed.fit seed.back
    (mode := .pass .linear) (d := 1) (by decide)
  obtain ⟨_,x,_,_,_,holds,_,_,_,_,_,n,large⟩ := ev
  exact ⟨x,n,by simpa only [Yuta.Metatheory.idRun,id] using holds,fun k hk => (large k hk).2.2.2⟩


/-- One successful reference run witnesses both termination and preservation. -/
theorem witness (ready : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    ∃ n p s, reference q n = .ok (p,s) ∧
      ∃ x, Holds D true x (({} : Scope).at_ t) ∧ Safe q x (.ok (p,s)) := by
  obtain ⟨x,n,h,steps⟩ := eventually ready q
  have safe := steps n (Nat.le_refl _)
  obtain ⟨p,s,_,_,_,_,_,hit,_⟩ := safe
  exact ⟨n,p,s,hit,x,h,hit ▸ steps n (Nat.le_refl _)⟩

private theorem leastNat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ i < n, ¬ P i := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ i, i < n ∧ P i
    · obtain ⟨i,l,p⟩ := earlier
      exact ih i l p
    exact ⟨n,hn,fun i l p => earlier ⟨i,l,p⟩⟩

/-- Every successful bound gives the same pointer and entire store. -/
theorem cutoff (ready : Yuta.Typing.Ready D.sig) (q : Issued D {} t) :
    ∃ n > 0, ∃ r, ∀ i, reference q i = if i < n then .error tooDeep else .ok r := by
  obtain ⟨k,p,s,hit,_⟩ := witness ready q
  obtain ⟨n,⟨r,atN⟩,first⟩ := leastNat (P := fun i => ∃ a, reference q i = .ok a)
    ⟨k,(p,s),hit⟩
  have pos : 0 < n := by
    cases n with
    | zero => rw [reference_eq,eval] at atN; contradiction
    | succ => exact Nat.zero_lt_succ _
  refine ⟨n,pos,r,fun i => ?_⟩
  split
  next lt =>
    rcases deeper q (Nat.le_of_lt lt) with fail|eq
    · exact fail
    exact (first i lt ⟨r,eq.trans atN⟩).elim
  next ge =>
    rcases deeper q (Nat.le_of_not_lt ge) with fail|eq
    · rw [atN] at fail; contradiction
    exact eq.symm.trans atN

/-- From an empty input a transition already fixes all live rights. -/
def Memory (s : Store) (x : Value) (p : Ptr) : Prop :=
  Rep s x p ∧ ∃ m b, Transition #[] Research.Ownership.empty noneHeld s m b

theorem Memory.closed {s : Store} {x : Value} {p : Ptr} (h : Memory s x p) : Closed s := by
  obtain ⟨_,_,_,tr⟩ := h
  exact tr.closed

theorem Memory.valid {s : Store} {x : Value} {p : Ptr} (h : Memory s x p) :
    ∃ m b, Transition #[] Research.Ownership.empty noneHeld s m b ∧
      Research.Ownership.Valid m b noneHeld ∧ Backed s m := by
  obtain ⟨_,m,b,tr⟩ := h
  exact ⟨m,b,tr,(Research.Ownership.traceValid tr.trace Research.Ownership.initial).1,tr.backed⟩

theorem Safe.memory {q : Issued D {} t} {x : Value} {p : Ptr} {s : Store}
    (h : Safe q x (.ok (p,s))) : Memory s x p := by
  obtain ⟨_,_,_,_,_,_,_,eq,rep,_,tr,_⟩ := h
  cases eq
  exact ⟨rep,_,_,tr⟩

-- The kernel log supplies signature readiness. Only a closed core
-- expression is accepted here, with no external value environment.
def check (d : Surface.Kernel) (t : Expr) : E (Issued d.fams {} t) :=
  Direct.issue d.log.tabled.table.2.ready .empty t

#print axioms cutoff
#print axioms Safe.memory

section Examples
private def bit := Expr.fam "B" []
private def one := Expr.intro "B" 1 []
private def repeated : Nat → Expr
  | 0 => one
  | n+1 => .app (.lam .once lin bit (.var 0)) (repeated n)

private def limits : Option (List Bool) := do
  let k ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let q ← (check k (k.entry (repeated 12))).toOption
  return [0,1,11,12,13,14,15,32].map fun i => (reference q i).toOption.isSome

#guard limits == some [false,false,false,false,true,true,true,true]
end Examples
end AutoRegion.Joint.Depth
