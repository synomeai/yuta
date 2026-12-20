import research.K74
import research.K6Branch

namespace Research.K75.Family
open K71 K72

-- One strictly positive schema. Its universe and the availability of codes
-- (Unit, Empty, Bool, tags) are assumptions of this Lean pilot.
structure Desc (I : Type) where
  Tag : Type
  index : Tag → I
  Pos : Tag → Type
  next : (t : Tag) → Pos t → I

inductive TreeOf (D : Desc I) : I → Type where
  | node (t : D.Tag) (children : (p : D.Pos t) → TreeOf D (D.next t p)) : TreeOf D (D.index t)

def fold {D : Desc I} {R : Type} (alg : (t : D.Tag) → (D.Pos t → R) → R)
    {i} (x : TreeOf D i) : R :=
  match x with
  | .node t f => alg t (fun b => fold alg (f b))

def numbers : Desc Unit :=
  ⟨Bool,fun _ => (),fun b => if b then Unit else Empty,fun _ _ => ()⟩
abbrev Number := TreeOf numbers ()
def zero : Number := TreeOf.node (D := numbers) false (fun p => Empty.elim p)
def succ (n : Number) : Number := TreeOf.node (D := numbers) true (fun _ => n)
def encode : Nat → Number
  | 0 => zero
  | n+1 => succ (encode n)

def decode {i} (t : TreeOf numbers i) : Nat :=
  fold (D := numbers) (fun b f => match b with
    | false => 0
    | true => f () + 1) t

theorem roundtrip (n : Nat) : decode (encode n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

-- A leaf at a fixed index. The eliminator takes an arbitrary family in Type.
def atIndex {I : Type} (x : I) : Desc I :=
  ⟨Unit,fun _ => x,fun _ => Empty,fun _ p => Empty.elim p⟩
abbrev IdAt {I : Type} (x y : I) := TreeOf (atIndex x) y
def same (x : I) : IdAt x x := .node () (fun p => Empty.elim p)
def move {I : Type} {x y : I} (e : IdAt x y) (P : I → Type) (px : P x) : P y := by
  cases e
  exact px
theorem moveSame {I : Type} (x : I) (P : I → Type) (px : P x) :
    move (same x) P px = px := rfl

-- Two exits with distinct payloads. The dependent result can inspect the tag.
def alternatives (A B : Type) : Desc Bool :=
  ⟨(Σ b : Bool, if b then A else B),Sigma.fst,fun _ => Empty,fun _ p => Empty.elim p⟩
abbrev Reply (A B : Type) := Σ b, TreeOf (alternatives A B) b
def yes (x : A) : Reply A B := ⟨true,TreeOf.node (D := alternatives A B) ⟨true,x⟩ (fun p => Empty.elim p)⟩
def no (x : B) : Reply A B := ⟨false,TreeOf.node (D := alternatives A B) ⟨false,x⟩ (fun p => Empty.elim p)⟩
def payload {A B : Type} (t : Reply A B) : if t.1 then A else B := by
  cases t with
  | mk b t =>
    cases t with
    | node tag _ => exact tag.2
example (x : A) : payload (yes (B := B) x) = x := rfl
example (x : B) : payload (no (A := A) x) = x := rfl

-- Program: constructors carry only the input phase or operation/address.
inductive Label where
  | stop (p : Phase)
  | request (o : Op) (a : Nat)
def lang : Desc Phase where
  Tag := Label
  index
    | .stop p => p
    | .request o _ => input o
  Pos
    | .stop _ => Empty
    | .request _ _ => Bool
  next
    | .stop _, e => Empty.elim e
    | .request o _, b => after o b

abbrev Script := TreeOf lang
def fromPlan {p} : Plan p → Script p
  | .ret q => TreeOf.node (D := lang) (Label.stop q) (fun e => Empty.elim e)
  | .ask o a k => TreeOf.node (D := lang) (Label.request o a) (fun b => fromPlan (k b))

def program {p} (t : Script p) : Program :=
  fold (D := lang) (fun tag k => match tag with
    | Label.stop q => .ret q
    | Label.request o a => .ask o a (k true) (k false)) t

theorem fromPlanEq (t : Plan p) : program (fromPlan t) = lower t := by
  induction t with
  | ret => rfl
  | ask o a k ih =>
    change Tree.ask o a (program (fromPlan (k true))) (program (fromPlan (k false))) = _
    rw [ih true,ih false]
    rfl

theorem wellFormed (t : Script p) : valid p (program t) = true := by
  induction t with
  | node tag k ih =>
    change Label at tag
    cases tag with
    | stop q =>
      change valid q (.ret q) = true
      simp [valid]
    | request o a =>
      change valid (input o) (.ask o a (program (k true)) (program (k false))) = true
      simp only [valid,decide_true,Bool.true_and,Bool.and_eq_true]
      exact ⟨ih true,ih false⟩

-- Value-sensitive variant. The only change to the schema is the position
-- type and the index of each child. none = refused, some none = unit reply.
def dataLang : Desc Phase where
  Tag := Label
  index
    | .stop p => p
    | .request o _ => input o
  Pos
    | .stop _ => Empty
    | .request _ _ => Option Answer
  next
    | .stop _, e => Empty.elim e
    | .request o _, r => after o r.isSome

abbrev Live := TreeOf dataLang
def stop (p : Phase) : Live p := TreeOf.node (D := dataLang) (Label.stop p) (fun e => Empty.elim e)
def ask (o : Op) (a : Nat) (k : (r : Option Answer) → Live (after o r.isSome)) : Live (input o) :=
  TreeOf.node (D := dataLang) (Label.request o a) k

def step (f : Exec S) (o : Op) (a : Nat) (k : Option Answer → S → Result S Phase)
    (s : S) : Result S Phase :=
  match f s a o with
  | none => pushEvent (o,a,none) (k none s)
  | some (v,u) => pushEvent (o,a,some v) (k (some v) u)

def drive (f : Exec S) (t : Live p) : S → Result S Phase :=
  fold (D := dataLang) (fun tag k => match tag with
    | Label.stop q => fun s => ⟨[],s,q⟩
    | Label.request o a => step f o a k) t

theorem finalPhase (t : Live p) (w : World) (h : w.phase = p) :
    (drive spec t w).state.phase = (drive spec t w).result := by
  induction t generalizing w with
  | node tag k ih =>
    change Label at tag
    cases tag with
    | stop q => exact h
    | request o a =>
      change (step spec o a (fun r => drive spec (k r)) w).state.phase =
        (step spec o a (fun r => drive spec (k r)) w).result
      unfold step
      cases e : spec w a o with
      | none => exact ih none w h
      | some z =>
        rcases z with ⟨v,u⟩
        exact ih (some v) u (changes w a o e)

def projectResult (b : Provider S) (r : Result World Phase) : Result S Phase :=
  ⟨r.log,b.erase r.state,r.result⟩

theorem sim {b : Provider S} (ok : Laws b) (t : Live p) (w : World) :
    drive b.run t (b.erase w) = projectResult b (drive spec t w) := by
  induction t generalizing w with
  | node tag k ih =>
    change Label at tag
    cases tag with
    | stop q => rfl
    | request o a =>
      change step b.run o a (fun r => drive b.run (k r)) (b.erase w) =
        projectResult b (step spec o a (fun r => drive spec (k r)) w)
      unfold step
      rw [ok.simulate]
      cases e : spec w a o with
      | none =>
        exact congrArg (pushEvent (o,a,none)) (ih none w)
      | some z =>
        rcases z with ⟨v,u⟩
        exact congrArg (pushEvent (o,a,some v)) (ih (some v) u)

def closeOnZero (a : Nat) : Live .loan :=
  ask .peek a fun r =>
    match r with
    | some (some 0) => ask .close a (fun z => stop (after .close z.isSome))
    | some _ => stop .loan
    | none => stop .loan

theorem runAsk (o : Op) (a : Nat) (k : (r : Option Answer) → Live (after o r.isSome))
    (s : World) (v : Answer) (u : World) (h : spec s a o = some (v,u)) :
    drive spec (ask o a k) s =
      pushEvent (o,a,some v) (drive spec (k (some v)) u) := by
  change step spec o a (fun r => drive spec (k r)) s = _
  unfold step
  rw [h]

-- This observable branch cannot be erased along with the permission.
theorem zeroCase (k : K70.Rights.Key) :
    (drive spec (closeOnZero k.address) ⟨k,.loan,0⟩).result = .owned ∧
    (drive spec (closeOnZero k.address) ⟨k,.loan,1⟩).result = .loan := by
  have peek (v : Nat) : spec ⟨k,.loan,v⟩ k.address .peek = some (some v,⟨k,.loan,v⟩) := by simp [spec]
  have close : spec ⟨k,.loan,0⟩ k.address .close = some (none,⟨K70.Rights.next k,.owned,0⟩) := by simp [spec]
  unfold closeOnZero
  erw [runAsk _ _ _ _ _ _ (peek 0),runAsk _ _ _ _ _ _ (peek 1)]
  constructor
  · change (drive spec (ask .close k.address (fun z => stop (after .close z.isSome))) ⟨k,.loan,0⟩).result = _
    erw [runAsk _ _ _ _ _ _ close]
    rfl
  · rfl

end Research.K75.Family

namespace Research.K75.Usage
open Yuta.Mixed Yuta.K1 K6.Branch Family

-- A linear frame is returned at any exit, not consumed on each recursive call.
def costs (d : Demand n) (t : Script p) : Cost n :=
  fold (D := lang) (fun tag h => match tag with
    | Label.stop _ => .use d
    | Label.request _ _ => .alt (h true) (h false)) t

theorem path (t : Script p) (d : Demand n) (h : Runs (costs d t) v) : v = d := by
  induction t generalizing v with
  | node tag k ih =>
    change Label at tag
    cases tag with
    | stop q =>
      change Runs (.use d) v at h
      cases h; rfl
    | request o a =>
      change Runs (.alt (costs d (k true)) (costs d (k false))) v at h
      cases h with
      | left e => exact ih true e
      | right e => exact ih false e

theorem frame (g : Env n) (t : Script p) (d : Demand n) (ok : OK g d) :
    check g (costs d t) = true := by
  apply (exactCheck _ _).mpr
  intro v h
  rwa [path t d h]

theorem reindex (g : Env n) (g' : Env m) (M : Mat D m n) (t : Script p)
    (d : Demand n) (ok : OK g d) (safe : Maps g g' M) :
    check g' (subst M (costs d t)) = true :=
  preserved safe (frame g t d ok)

def bill (u : Mode) : Cost 1 := .use (fun _ => hi u)
def budget (u : Mode) : Env 1 := fun _ => u
def noneUsed : Cost 1 := .use (fun _ => 0)

-- Arbitrary Lean folds can evaluate both continuations. The shape alone
-- does not enforce the linear discipline of the interpreted program.
def visitAll (u : Mode) (t : Script p) : Cost 1 :=
  fold (D := lang) (fun tag h => match tag with
    | Label.stop _ => bill u
    | Label.request _ _ => .seq (h true) (h false)) t
end Research.K75.Usage

namespace Research.K75.Family
-- Eliminating into a family that sees the identity witness also requires
-- identifying the empty child function with the chosen constructor's one.
def eliminate {I : Type} {x : I} (P : (y : I) → IdAt x y → Type)
    (base : P x (same x)) (y : I) (e : IdAt x y) : P y e := by
  cases e with
  | node tag f =>
    change Unit at tag
    cases tag
    have h : f = (fun p => Empty.elim p) := by
      funext p
      exact Empty.elim p
    rw [h]
    exact base

theorem elimSame {I : Type} {x : I} (P : (y : I) → IdAt x y → Type)
    (base : P x (same x)) : eliminate P base x (same x) = base := by
  rfl
end Research.K75.Family

namespace Research.K75.Family
-- Control experiment: a nonrecursive constructor with an index, no
-- empty continuation field. This also covers alternatives with payloads.
inductive Leaf {I A : Type} (index : A → I) : I → Type where
  | make (a : A) : Leaf index (index a)

abbrev FlatEq {I : Type} (x y : I) := Leaf (fun _ : Unit => x) y
def flatSame (x : I) : FlatEq x x := .make ()
def flatElim {I : Type} {x : I} (P : (y : I) → FlatEq x y → Type)
    (base : P x (flatSame x)) (y : I) (e : FlatEq x y) : P y e := by
  cases e with
  | make a => cases a; exact base
theorem flatBeta {I : Type} {x : I} (P : (y : I) → FlatEq x y → Type)
    (base : P x (flatSame x)) : flatElim P base x (flatSame x) = base := rfl

open K71 K72
-- Seal a finite plan as the same proof-carrying artifact from K7.4.
def checkedRecovery (a : Nat) : K74.State.Verified (K74.State.recovery a) :=
  ⟨program (fromPlan (recover a)),⟨by
    rw [fromPlanEq]
    exact (K74.State.onceOK a).2.down⟩⟩

theorem compileScript (t : Script p) (s : World) (h : s.phase = p)
    {b : Provider S} (ok : Laws b) (allow : Allow) :
    execute b.run allow (b.erase s) (emit (erase (program t))) =
      forget b (run (fun w => backed (b.claims w) w) allow s (program t)) ∧
    (run spec allow s (program t)).state.phase = (run spec allow s (program t)).result := by
  have good : valid s.phase (program t) = true := by rw [h]; exact wellFormed t
  exact ⟨(compiled ok allow s _ good).1,post allow s _ good⟩
end Research.K75.Family
