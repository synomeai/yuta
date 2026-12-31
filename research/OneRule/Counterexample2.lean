import research.OneRule.Claims3

/-! 2回目の `grown` の文への反例。移行先での検査を省略する。 -/
namespace OneRule2.Counterexample
open Versioned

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

/-- 状態は一点なので、既知の入力で一致して既知の値を返す関数対だけを比較すればよい。 -/
def exchange {P Q : Key → Prop} {f g : (Key → Key) → Bool}
    (wider : ∀ x, P x → Q x)
    (test : ∀ k l : Key → Key, (∀ i, P i → k i = l i ∧ P (k i)) → f k = g l) :
    Exchange (version P f) (version Q g) where
  R _ _ _ := True
  move _ _ := ()
  more _ _ := trivial
  wider _ := wider
  closed c _ := by
    cases c with
    | start => trivial
    | test => exact fun k l h => test k l (fun i p => h i i ⟨rfl,p⟩)
  moved _ _ _ := trivial
  keeps _ _ _ _ := ⟨trivial,trivial⟩

def one : Exchange first middle :=
  exchange (by rintro _ rfl h; cases h) (fun _ _ _ => rfl)

def two : Exchange middle last := by
  apply exchange (fun _ _ => trivial)
  intro k l related
  obtain ⟨eq,ne⟩ := related B (fun e => by cases e)
  rw [eq] at ne
  cases e : l B <;> simp_all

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

-- The initial jobs fit, but an unchecked migration changes the answer.
theorem counterexample :
    ∃ (v : Version spec) (s : v.X ()) (ps : List (Step spec ())) (os : List Answer),
      Reached v s ∧ FitsAll v ps ∧ Play (fun _ _ => True) v s ps os ∧ os ≠ stay v s ps := by
  refine ⟨first,eval first start (),[job],[⟨Bool,false⟩],.start start trivial,?_,?_,?_⟩
  · intro p hp
    cases List.mem_singleton.mp hp
    exact fitsFirst
  · exact .move one trivial (.move two trivial (.step .done))
  · intro bad
    have eq : (⟨Bool,false⟩ : Answer) = ⟨Bool,true⟩ := (List.cons.inj bad).1
    cases eq

/-- 検査を外すと許される実行が真に増える。同じ入力と出力を持つ別経路も含めて比較する。 -/
theorem strict :
    (∀ (v : Version spec) (s : v.X ()) ps os, Play FitsAll v s ps os →
      Play (fun _ _ => True) v s ps os) ∧
    ∃ (v : Version spec) (s : v.X ()) (ps : List (Step spec ())) (os : List Answer),
      Play (fun _ _ => True) v s ps os ∧ ¬ Play FitsAll v s ps os := by
  refine ⟨fun _ _ _ _ p => p.weaken (fun _ _ _ => trivial),?_⟩
  obtain ⟨v,s,ps,os,h,ok,p,bad⟩ := counterexample
  exact ⟨v,s,ps,os,p,fun safe => bad (OneRule3.grown h ok safe)⟩

#print axioms strict
#print axioms counterexample
#print axioms fitsFirst
#print axioms failsMiddle
#print axioms fitsLast
end OneRule2.Counterexample
