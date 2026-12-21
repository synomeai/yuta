import research.K91

namespace Research.K91C
open K91

-- Consume each head into a once-only state transformer.
def walk (A S : Type) (step : S → A → S) {n} (x : VecT A n) : S → S :=
  fold (S := vec A) (fun _ _ => S → S)
    (fun (c : Fin 2) => match c with
      | 0 => fun _ _ _ s => s
      | 1 => fun a _ ih s => ih 0 (step s a.2.1)) x

theorem walkLaw (A S : Type) (step : S → A → S) {n : Nat} (x : VecT A n) (s : S) :
    walk A S step x s = (eraseVec A x).foldl step s := by
  induction x using Tree.rec (S := vec A) generalizing s with
  | node c a xs ih =>
    match c with
    | 0 => rfl
    | 1 => exact ih ⟨0,Nat.zero_lt_succ 0⟩ (step s a.2.1)

def rev (A : Type) (x : VecT A n) := walk A (List A) (fun acc a => a :: acc) x []
theorem reversed (A : Type) (x : VecT A n) : rev A x = (eraseVec A x).reverse := by
  unfold rev
  rw [walkLaw]
  generalize eraseVec A x = xs
  have go (l acc : List A) : l.foldl (fun r a => a :: r) acc = l.reverse ++ acc := by
    induction l generalizing acc with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  exact (go xs []).trans (List.append_nil _)

-- Stopping effects is distinct from stopping traversal. Retain the
-- rejected item and every later item; the state models an ordered log.
structure File where
  log : List Nat
  rest : List Nat
  deriving DecidableEq

def write (allow : Nat → Bool) (s : File) (a : Nat) : File :=
  if s.rest.isEmpty && allow a then ⟨s.log ++ [a],[]⟩ else ⟨s.log,s.rest ++ [a]⟩

theorem accounting (allow : Nat → Bool) (xs : List Nat) (s : File) :
    (xs.foldl (write allow) s).log ++ (xs.foldl (write allow) s).rest =
      s.log ++ s.rest ++ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    cases s with
    | mk log rest => cases rest <;> cases e : allow a <;> simp [write,e]

-- Even a correct arbitrary strict fold forces its recursive result.
-- This counter records the constructor inspections required up front.
def cost (A : Type) (x : VecT A n) :=
  fold (S := vec A) (fun _ _ => Nat)
    (fun (c : Fin 2) => match c with
      | 0 => fun _ _ _ => 0
      | 1 => fun _ _ ih => ih 0 + 1) x
theorem strictCost (A : Type) {n : Nat} (x : VecT A n) : cost A x = n := by
  induction x using Tree.rec (S := vec A) with
  | node c a xs ih =>
    match c with
    | 0 => rfl
    | 1 => exact congrArg Nat.succ (ih ⟨0,Nat.zero_lt_succ 0⟩)

-- Two recursive calls can share a state only by sequencing them.
-- Test this with actual open K7 functions, both once-only.
open Yuta.K7 K70.Borrow
def transform : Term n := .pi .once .linear key key
def two := Ctx.bind (.bind (.bind .nil .linear transform) .linear transform) .linear key
def chain : Term 3 := .app (.var 1) (.app (.var 2) (.var 0))
def forkState : Term 3 := .pack (pair key key) (.app (.var 1) (.var 0)) (.app (.var 2) (.var 0))
theorem sequenced : (check 20 two chain).isSome = true := by decide +kernel
theorem forkRejected : (check 20 two forkState).isSome = false := by decide +kernel
end Research.K91C

namespace Research.K91D
open Yuta.Mixed Yuta.K7
-- Public ability is checked once per declaration in a trusted environment.
-- A declaration is summarized over all ordinary fields of ALL constructors.
-- Direct recursive children must be opened with a reusable contract in this variant.
structure Field where
  mode : Mode
  certified : Bool
def fieldOK (f : Field) := many f.mode && f.certified
structure Decl where
  fields : List Field
  recursive : Bool
  childMode : Mode
def derive (d : Decl) :=
  d.fields.all fieldOK && (!d.recursive || d.childMode == .reuse)

inductive Contents where
  | leaf (f : Field)
  | node (xs : Contents) (ys : Contents)

def covered (d : Decl) : Contents → Prop
  | .leaf f => f ∈ d.fields
  | .node x y => covered d x ∧ covered d y
def safe : Contents → Prop
  | .leaf f => fieldOK f = true
  | .node x y => safe x ∧ safe y

theorem propagated (d : Decl) (ok : derive d = true) (x : Contents) (h : covered d x) :
    safe x := by
  induction x with
  | leaf f => exact List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 f h
  | node x y a b => exact ⟨a h.1,b h.2⟩

def exported (d : Decl) (publish : Bool) := publish && derive d
theorem cannotPromote (d : Decl) (p : Bool) (h : exported d p = true) : derive d = true :=
  ((Bool.and_eq_true _ _).mp h).2
theorem blocksOwner (d : Decl) (f : Field) (h : f ∈ d.fields)
    (lin : f.mode = .linear ∨ f.mode = .erased) : derive d = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have a := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp e).1 f h)).1
  rcases lin with l|l <;> rw [l] at a <;> contradiction
end Research.K91D

namespace Research.K91C
open K91
def mapped (A B : Type) (f : A → B) {n} (x : VecT A n) : List B :=
  fold (S := vec A) (fun _ _ => List B)
    (fun (c : Fin 2) => match c with
      | 0 => fun _ _ _ => []
      | 1 => fun a _ ih => f a.2.1 :: ih 0) x
theorem mapLaw (A B : Type) (f : A → B) {n : Nat} (x : VecT A n) :
    mapped A B f x = (eraseVec A x).map f := by
  induction x using Tree.rec (S := vec A) with
  | node c a xs ih =>
    match c with
    | 0 => rfl
    | 1 => exact congrArg (List.cons (f a.2.1)) (ih ⟨0,Nat.zero_lt_succ 0⟩)

-- A suspended log cannot be extended by a later successful item.
theorem stopped (allow : Nat → Bool) (xs log : List Nat) (a : Nat) (tail : List Nat) :
    xs.foldl (write allow) ⟨log,a::tail⟩ = ⟨log,a::(tail ++ xs)⟩ := by
  induction xs generalizing tail with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    change xs.foldl (write allow) ⟨log,a::(tail ++ [x])⟩ = _
    rw [ih]; simp

abbrev binary : Shape where
  Index := Unit
  tags := 2
  fields | 0 => .field .linear Nat (fun _ => .nil) | 1 => .nil
  arity | 0 => 0 | 1 => 2
  child _ _ _ := ()
  result _ _ := ()

def leaf (a : Nat) : Tree binary () :=
  Tree.node (S := binary) 0 ⟨a,()⟩ (fun j => Fin.elim0 j)
def branch (l r : Tree binary ()) : Tree binary () :=
  Tree.node (S := binary) 1 () (fun j => if j.val = 0 then l else r)
def traverse (x : Tree binary ()) : File → File :=
  fold (S := binary) (fun _ _ => File → File)
    (fun (c : Fin 2) => match c with
      | 0 => fun a _ _ s => write (fun _ => true) s a.1
      | 1 => fun _ _ ih s => ih ⟨1,by decide⟩ (ih ⟨0,by decide⟩ s)) x
theorem treeOrder (x y : Tree binary ()) (s : File) :
    traverse (branch x y) s = traverse y (traverse x s) := rfl
end Research.K91C
