import research.OneRule.Versioned

/-! 2回目の `grown` の文への反例。定義はその時のまま。 -/
namespace OneRule2

open Versioned
variable {H G : Type} {S : Spec H G}

inductive Play {i : H} : (V : Version S) → V.X i → List (Step S i) → List Answer → Prop
  | done {V s} : Play V s [] []
  | step {V s p ps os} (h : Play V (p.next V s) ps os) : Play V s (p::ps) (p.answer V s::os)
  | move {V W s ps os} (x : Exchange V W) (h : Play W (x.move i s) ps os) : Play V s ps os

namespace Counterexample

inductive Key where | A | B | C
open Key
inductive Op where | start | test

abbrev key : Ty Unit Unit := .grow ()
abbrev state : Ty Unit Unit := .hole ()
abbrev spec : Spec Unit Unit := ⟨fun _ => Key, Op, fun
  | .start => state
  | .test => .arrow (.arrow key key) (.data Bool)⟩

def version (known : Key → Prop) (test : (Key → Key) → Bool) : Version spec where
  X _ := Unit
  has _ := True
  knows _ := known
  run := fun
    | .start => ()
    | .test => test
  Valid _ _ := True

def first := version (· = A) (fun _ => true)
def middle := version (· ≠ C) (fun _ => true)
def last := version (fun _ => True) (fun k => match k B with
  | C => false
  | _ => true)

def one : Exchange first middle where
  R _ _ _ := True
  move _ _ := ()
  more _ _ := trivial
  wider := by
    intro _ x hx
    change x = A at hx
    change x ≠ C
    cases hx
    intro e
    cases e
  closed := by
    intro c _
    cases c with
    | start => trivial
    | test => exact fun _ _ _ => rfl
  moved _ _ _ := trivial
  keeps _ _ _ _ := ⟨trivial,trivial⟩

def two : Exchange middle last where
  R _ _ _ := True
  move _ _ := ()
  more _ _ := trivial
  wider _ _ _ := trivial
  closed := by
    intro c _
    cases c with
    | start => trivial
    | test =>
      intro k l related
      have h := related B B ⟨rfl, fun e => by cases e⟩
      have eq : k B = l B := h.1
      have ne : k B ≠ C := h.2
      change true = (match l B with | C => false | _ => true)
      rw [← eq]
      cases e : k B with
      | A | B => rfl
      | C => exact (ne e).elim
  moved _ _ _ := trivial
  keeps _ _ _ _ := ⟨trivial,trivial⟩

def start : Term spec [] state := Term.use (S := spec) Op.start
def branch : Key → Key
  | B => C
  | _ => A
def callback : Term spec [state] (.arrow key key) :=
  .lam (.split (j := ()) .here (fun x => .con (j := ()) (branch x)))
def job : Step spec () :=
  ⟨Bool, .pack .here (.app (Term.use (S := spec) Op.test) callback)⟩

theorem fitsFirst : Fits first job.2 := by
  refine ⟨trivial,trivial,trivial,?_⟩
  intro x hx
  cases (show x = A from hx)
  exact rfl

theorem failsMiddle : ¬ Fits middle job.2 := by
  intro h
  exact h.2.2.2 B (fun e => by cases e) rfl

theorem fitsLast : Fits last job.2 :=
  ⟨trivial,trivial,trivial,fun _ _ => trivial⟩

-- All hypotheses of grown and the negation of its conclusion.
theorem counterexample :
    ∃ (v : Version spec) (s : v.X ()) (ps : List (Step spec ())) (os : List Answer),
      Reached v s ∧ (∀ p ∈ ps, Fits v p.2) ∧ Play v s ps os ∧ os ≠ stay v s ps := by
  refine ⟨first,eval first start (),[job],[⟨Bool,false⟩],.start start trivial,?_,?_,?_⟩
  · intro p hp
    cases List.mem_singleton.mp hp
    exact fitsFirst
  · exact .move one (.move two (.step .done))
  · intro bad
    have eq : (⟨Bool,false⟩ : Answer) = ⟨Bool,true⟩ := (List.cons.inj bad).1
    cases eq

#print axioms counterexample
#print axioms fitsFirst
#print axioms failsMiddle
#print axioms fitsLast
end Counterexample
end OneRule2
