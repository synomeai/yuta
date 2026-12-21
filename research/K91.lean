import research.K76Data
import research.K83

namespace Research.K91
open K76.Data Yuta.Mixed Yuta.K1

-- Parameters are fixed outside Shape. Recursive slots follow ordinary
-- telescope fields. The number of children is static per constructor.
structure Shape where
  Index : Type
  tags : Nat
  fields : Fin tags → Tel
  arity : Fin tags → Nat
  child : (c : Fin tags) → Args (fields c) → Fin (arity c) → Index
  result : (c : Fin tags) → Args (fields c) → Index

inductive Tree (S : Shape) : S.Index → Type where
  | node (c : Fin S.tags) (a : Args (S.fields c))
      (xs : (j : Fin (S.arity c)) → Tree S (S.child c a j)) : Tree S (S.result c a)

variable {S : Shape}
abbrev Goal (S : Shape) := (i : S.Index) → Tree S i → Type

-- Lean's meta-level xs is available for indexing. At the object level
-- inspect gives xs to the branch; fold gives only its recursive results.
abbrev Step (P : Goal S) :=
  ∀ c a xs, ((j : Fin (S.arity c)) → P (S.child c a j) (xs j)) →
    P (S.result c a) (.node c a xs)

def fold (P : Goal S) (k : Step P) {i} (x : Tree S i) : P i x :=
  match x with | .node c a xs => k c a xs (fun j => fold P k (xs j))

def inspect (P : Goal S)
    (k : ∀ c a xs, P (S.result c a) (.node c a xs)) {i} (x : Tree S i) : P i x :=
  match x with | .node c a xs => k c a xs

theorem compute (P : Goal S) (k : Step P) (c a xs) :
    fold P k (.node c a xs) = k c a xs (fun j => fold P k (xs j)) := rfl

-- A concrete family with a length index and one direct recursive slot.
abbrev vec (A : Type) : Shape where
  Index := Nat
  tags := 2
  fields | 0 => .nil | 1 => .field .ghostReuse Nat (fun _ => .field .linear A (fun _ => .nil))
  arity | 0 => 0 | 1 => 1
  child | 0,_,j => Fin.elim0 j
        | 1,a,_ => a.1
  result | 0,_ => 0
         | 1,a => a.1 + 1

abbrev VecT (A : Type) (n : Nat) := Tree (vec A) n
def nil (A : Type) : VecT A 0 := Tree.node (S := vec A) 0 () (fun j => Fin.elim0 j)
def cons (x : A) (xs : VecT A n) : VecT A (n+1) := Tree.node (S := vec A) 1 ⟨n,x,()⟩ (fun _ => xs)

def eraseVec (A : Type) {n} (x : VecT A n) : List A :=
  fold (S := vec A) (fun _ _ => List A)
    (fun (c : Fin 2) => match c with
      | 0 => fun _ _ _ => []
      | 1 => fun a _ ih => a.2.1 :: ih 0) x

theorem length (A : Type) {n : Nat} (x : VecT A n) : (eraseVec A x).length = n := by
  induction x using Tree.rec (S := vec A) with
  | node c a xs ih =>
    match c with
    | 0 => rfl
    | 1 => exact congrArg Nat.succ (ih ⟨0,Nat.zero_lt_succ 0⟩)
end Research.K91

namespace Research.K91
open Yuta.K7 Yuta.Mixed Yuta.K1 K70.Borrow

-- The scrutinee is accounted for before this check. Repeated steps
-- must preserve every valid surrounding use, in both channels.
def safeStep (G : Env n) (v : Demand n) := Free G v
theorem repeatSteps {G : Env n} {v u : Demand n} (h : safeStep G v)
    (ok : OK G u) (q : D) : OK G (fun i => u i + q * v i) :=
  (repeat_iff G v).mpr h u ok q

theorem noOwner {G : Env n} {v : Demand n} (h : safeStep G v)
    (i : Fin n) (own : G i = .linear ∨ G i = .erased) : v i = 0 :=
  noCapture ((repeat_iff _ _).mpr h) i own

-- The test harness checks an open branch: argument 0 is the single
-- recursive result. The exterior variable 1 may not be captured by fold.
def branch (b : Mode) := Ctx.bind (.bind .nil b key) .linear key
def stepOK (b : Mode) (t : Term 2) : Bool :=
  match scan (fun x => reduce 20 x) (branch b) t with
  | none => false
  | some (v,_) =>
    within .linear (v 0) && decide (∀ c, (hi b).get c = .many ∨ (v 1).get c = 0)
def includeOuter (b : Mode) : Term 2 :=
  .pack (.sigma b .linear key key) (.var 1) (.var 0)

-- A length-preserving transfer. The caller passes one token once,
-- after folding. The step never closes over it.
def thread (A T : Type) {n} (x : VecT A n) : T → List A × T :=
  fold (S := vec A) (fun _ _ => T → List A × T)
    (fun (c : Fin 2) => match c with
      | 0 => fun _ _ _ t => ([],t)
      | 1 => fun a _ ih t =>
          let (rest,t') := ih 0 t
          (a.2.1 :: rest,t')) x

theorem projection (A T : Type) {n : Nat} (x : VecT A n) (t : T) :
    thread A T x t = (eraseVec A x,t) := by
  induction x using Tree.rec (S := vec A) with
  | node c a xs ih =>
    match c with
    | 0 => rfl
    | 1 =>
      let j : Fin ((vec A).arity 1) := ⟨0,Nat.zero_lt_succ 0⟩
      exact congrArg (fun z : List A × T => (a.2.1 :: z.1,z.2)) (ih j)

-- Countermodel to exposing both a tail and its folded reconstruction.
def bad (xs : List Nat) := (xs,xs.foldr List.cons [])
theorem alias (k : Nat) : bad [k] = ([k],[k]) := rfl

-- Erasing an input is valid only if the observable result factors
-- through the retained data. A single constructor alone is insufficient.
inductive Wrap where | mk (hidden : Bool)
def readHidden : Wrap → Bool | .mk b => b
theorem singletonLeak : ¬ ∃ f : Unit → Bool, ∀ x, f () = readHidden x := by
  rintro ⟨f,h⟩
  exact Bool.false_ne_true ((h (.mk false)).symm.trans (h (.mk true)))

theorem factor {X R Z : Type} (erase : X → R) (observe : X → Z)
    (target : R → Z) (h : ∀ x, target (erase x) = observe x)
    (x y : X) (same : erase x = erase y) : observe x = observe y := by
  rw [← h,← h,same]
end Research.K91

namespace Research.K91
open K76.Data

-- Runtime form: tag, projected fields and one recursive result per slot.
-- There is no argument for the original subtree or the erased index.
structure Layout (S : Shape) where
  Fields : Fin S.tags → Type
  emit : (c : Fin S.tags) → Args (S.fields c) → Fields c

inductive Code (L : Layout S) where
  | node (c : Fin S.tags) (a : L.Fields c) (xs : Fin (S.arity c) → Code L)

def project (L : Layout S) {i} (x : Tree S i) : Code L :=
  fold (fun _ _ => Code L) (fun c a _ ih => .node c (L.emit c a) ih) x

def run (L : Layout S) (step : ∀ c, L.Fields c → (Fin (S.arity c) → R) → R)
    (x : Code L) : R :=
  match x with | .node c a xs => step c a (fun j => run L step (xs j))

-- Local commuting squares imply erasure for a whole dependent fold.
-- A layout is admissible only with a proof for each source branch.
theorem simulation (L : Layout S) (P : Goal S) (k : Step P)
    (out : ∀ i x, P i x → R)
    (step : ∀ c, L.Fields c → (Fin (S.arity c) → R) → R)
    (law : ∀ c a xs ih, out _ (.node c a xs) (k c a xs ih) =
      step c (L.emit c a) (fun j => out _ (xs j) (ih j)))
    {i} (x : Tree S i) :
    out i x (fold P k x) = run L step (project L x) := by
  induction x with
  | node c a xs ih =>
    rw [compute,law]
    exact congrArg (step c (L.emit c a)) (funext ih)
end Research.K91

namespace Research.K91
def vecLayout (A : Type) : Layout (vec A) where
  Fields | 0 => Unit | 1 => A
  emit | 0,_ => () | 1,a => a.2.1

def vecStep (A : Type) :
    ∀ c, (vecLayout A).Fields c → (Fin ((vec A).arity c) → List A) → List A
  | 0,_,_ => []
  | 1,a,ih => a :: ih ⟨0,Nat.zero_lt_succ 0⟩

theorem vecRun (A : Type) {n : Nat} (x : VecT A n) :
    eraseVec A x = run (vecLayout A) (vecStep A) (project (vecLayout A) x) := by
  unfold eraseVec
  refine simulation _ (fun _ _ => List A) _ (fun _ _ y => y) _ ?_ x
  intro c a xs ih
  match c with
  | 0 => rfl
  | 1 => rfl
end Research.K91
