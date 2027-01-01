import Yuta.Kernel_ComputeEnds

/- Fuel-free evaluation and readback. A plan describes ONE layer of the
   evaluator. Requests are interpreted by recursion on the actual call graph.
   The old approximants occur only in proofs of accessibility and agreement. -/
namespace Yuta.Decision.Direct
open Yuta.Term

inductive Query where
  | eval (g : List Val) (t : Expr)
  | dispatch (g : List Val) (k : String) (p : List (List Bool)) (m : Expr) (bs : List Expr) (x : Val)
  | read (d : Nat) (v : Val)
  | normalize (t : Expr)

abbrev Out : Query → Type
  | .eval .. | .dispatch .. => Val
  | .read .. | .normalize .. => Expr

inductive Plan (α : Type) where
  | done (x : α)
  | ask (q : Query) (k : Out q → Plan α)

def Plan.seq {α β} (p : Plan α) (f : α → Plan β) : Plan β :=
  match p with
  | .done x => f x
  | .ask q k => .ask q fun x => (k x).seq f

instance : Monad Plan where
  pure := .done
  bind := Plan.seq

def request (q : Query) : Plan (Out q) := .ask q .done
def ev (g : List Val) (t : Expr) : Plan Val := request (.eval g t)
def rb (d : Nat) (v : Val) : Plan Expr := request (.read d v)
def branch (g : List Val) (k : String) (p : List (List Bool)) (m : Expr) (bs : List Expr) (x : Val) :
    Plan Val := request (.dispatch g k p m bs x)

def body : (q : Query) → Plan (Out q)
  | .normalize t => do rb 0 (← ev [] t)
  | .eval g t => Val.evalLayer ev branch g t
  | .dispatch g k p m bs v => Val.dispatchLayer ev branch g k p m bs v
  | .read d v => Val.readLayer ev rb d v

-- Reference semantics for the termination and compatibility proofs only.
def old (n : Nat) : (q : Query) → E (Out q)
  | .eval g t => Val.eval n g t
  | .dispatch g k p m bs x => Val.dispatch n g k p m bs x
  | .read d v => Val.readback n d v
  | .normalize t => match n with
    | 0 => .error conversionExhausted
    | n+1 => computeAt n t

def test {α} (n : Nat) : Plan α → E α
  | .done x => .ok x
  | .ask q k => old n q >>= fun x => test n (k x)

variable {α β : Type} (n : Nat)

@[simp] theorem testPure (a : α) : test n (pure a) = pure a := rfl

@[simp] theorem testBind (p : Plan α) (f : α → Plan β) :
    test n (p >>= f) = (test n p >>= fun x => test n (f x)) := by
  induction p with
  | done => rfl
  | ask q k ih =>
    change (old n q >>= fun x => test n (k x >>= f)) = _
    rw [test,bind_assoc]
    simp only [ih]

@[simp] theorem testEv (g t) : test n (ev g t) = Val.eval n g t := by
  change (Val.eval n g t >>= fun x => pure x) = _
  simp

@[simp] theorem testRead (d v) : test n (rb d v) = Val.readback n d v := by
  change (Val.readback n d v >>= fun x => pure x) = _
  simp

@[simp] theorem testBranch (g k p m bs v) :
    test n (branch g k p m bs v) = Val.dispatch n g k p m bs v := by
  change (Val.dispatch n g k p m bs v >>= fun x => pure x) = _
  simp

@[simp] theorem testMap (f : α → Plan β) (xs : List α) :
    test n (xs.mapM f) = xs.mapM (fun x => test n (f x)) := by
  unfold List.mapM
  generalize ([] : List β) = ys
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM.loop,testBind,ih]

@[simp] theorem testApply (f x) : test n (Val.call ev f x) = Val.call (Val.eval n) f x := by
  cases f <;> simp only [Val.call,testEv] <;> rfl

@[simp] theorem testFeed (g k p m bs f xs) :
    test n (Val.feed (Val.call ev) (branch g k p m bs) f xs) =
      Val.feed (Val.call (Val.eval n)) (Val.dispatch n g k p m bs) f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨x,r⟩ := z
    cases r <;> simp only [Val.feed,Eval.field,ite_true,Bool.false_eq_true,ite_false,
      testBind,testApply,testBranch,ih]

theorem unfoldOld (q : Query) : old (n+1) q = test n (body q) := by
  cases q with
  | normalize => simp only [body,old,Out,computeAt,testBind,testEv,testRead]
  | read d v =>
    cases v <;> simp only [Out,old,Val.readback,Val.readLayer,body,testBind,testPure,testRead,testEv,testMap]
  | dispatch g k p m bs v =>
    cases v <;> simp only [Out,body,old,Val.dispatch,Val.dispatchLayer] <;> try rfl
    split <;> first | rfl | simp only [Eval.applyArm,Val.strictFields,testBind,testEv,testFeed]
  | eval g t =>
    cases t <;> simp only [Out,old,Val.eval,Val.evalLayer,Eval.split,body,testBind,testPure,testMap,testEv,testBranch,
      testApply] <;> try rfl
    congr 1
    funext x
    cases x <;> simp only [testEv,testPure] <;> rfl

def Succeeds (x : E α) := ∃ v, x = .ok v

-- A child succeeds at the immediately smaller depth whenever its parent
-- succeeds. This is a relation on queries, not a runtime depth counter.
def Child (child parent : Query) :=
  ∀ n, Succeeds (test n (body parent)) → Succeeds (old n child)

theorem accessible {q : Query} (h : Succeeds (old n q)) : Acc Child q := by
  induction n generalizing q with
  | zero => obtain ⟨v,h⟩ := h; cases q <;> contradiction
  | succ n ih =>
    rw [unfoldOld] at h
    exact .intro q fun child smaller => ih (smaller n h)

/-- A direct answer agrees with every successful bounded observation.
The result type may depend on the request, as it does for readback. -/
abbrev Answer {Q : Type} {O : Q → Type} (run : Nat → (q : Q) → E (O q)) (q : Q) :=
  {x : O q // ∀ i, Succeeds (run i q) → run i q = .ok x}

theorem Answer.agrees {Q : Type} {O : Q → Type} {run : Nat → (q : Q) → E (O q)}
    {q : Q} (a : Answer run q) (i : Nat) {v} (h : run i q = .ok v) : a.val = v :=
  Except.ok.inj ((a.property i ⟨_,h⟩).symm.trans h)

def walk (root : Query) (recur : ∀ q, Child q root → Answer old q)
    (p : Plan α) (needed : ∀ n, Succeeds (test n (body root)) → Succeeds (test n p)) :
    {x : α // ∀ n, Succeeds (test n (body root)) → test n p = .ok x} :=
  match p with
  | .done x => ⟨x,fun _ _ => rfl⟩
  | .ask q k =>
    have sub : Child q root := by
      intro m h
      obtain ⟨v,hv⟩ := needed m h
      rw [test] at hv
      cases eq : old m q with
      | error => rw [eq] at hv; contradiction
      | ok x => exact ⟨x,rfl⟩
    let a := recur q sub
    have next : ∀ m, Succeeds (test m (body root)) →
        test m (.ask q k) = test m (k a.val) := by
      intro m h
      rw [test,a.property m (sub m h)]
      rfl
    let b := walk root recur (k a.val) (fun m h => next m h ▸ needed m h)
    ⟨b.val,fun m h => (next m h).trans (b.property m h)⟩

abbrev Ready := {q : Query // Acc Child q}

def smaller (a b : Ready) := Child a.val b.val

theorem wf : WellFounded smaller := by
  constructor
  rintro ⟨q,h⟩
  induction h with
  | intro q _ ih =>
    constructor
    rintro ⟨c,_⟩ lt
    exact ih c lt

theorem noZero {q} : ¬ Succeeds (old 0 q) := by
  rintro ⟨v,hv⟩; cases q <;> contradiction

def solve (r : Ready) : Answer old r.val :=
  wf.fix (C := fun s => Answer old s.val) (fun s recCall =>
    let q := s.val
    let a := walk q (fun child lt => recCall ⟨child,s.property.inv lt⟩ lt) (body q) (fun _ h => h)
    ⟨a.val,by
      intro m hm
      cases m with
      | zero => exact (noZero hm).elim
      | succ m => rw [unfoldOld] at hm ⊢; exact a.property m hm⟩
    ) r

def execute (q : Query) (h : Acc Child q) := solve ⟨q,h⟩

theorem ready {t} (sn : Yuta.Metatheory.SN t) : Acc Child (.normalize t) := by
  obtain ⟨m,v,h⟩ := Yuta.Metatheory.Compute.ends sn
  exact accessible (m+1) ⟨v,h m (Nat.le_refl _)⟩

def normalize (t : Expr) (sn : Yuta.Metatheory.SN t) : Expr :=
  (execute (.normalize t) (ready sn)).val

theorem agrees {t u m} (sn : Yuta.Metatheory.SN t) (h : computeAt m t = .ok u) :
    normalize t sn = u :=
  (execute (.normalize t) (ready sn)).agrees (m+1) h

#print axioms agrees
end Yuta.Decision.Direct
