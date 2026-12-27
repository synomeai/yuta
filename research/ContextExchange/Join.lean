import research.ContextExchange.Local

namespace Yuta.ContextExchange.Join
open Closure

inductive Port where | left | right | result deriving DecidableEq
def ports (j : Fin 2) : Port := if j = 0 then .left else .right
inductive Op : {k : Nat} → (Fin k → Port) → Port → Type where
  | see : Op ports .result

def S : Schema := ⟨Port,fun _ => Bool,@Op⟩
abbrev Table := Bool → Bool → Bool
def observe : Port → Bool → Bool
  | .result,x => x
  | _,_ => false

def model (t : Table) : Model S where
  X := fun _ => Bool
  view := observe
  run := fun o u => match o with
    | .see => t (u 0) (u 1)

variable (t u : Table)
def Uniform := ∃ f g : Bool → Bool, ∀ x y, t x y = u (f x) (g y)

theorem exactTable : Exchange (model t) (model u) ↔ Uniform t u := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f Port.left,f Port.right,fun x y => ?_⟩
    let test : Client S (model t).X Port.result :=
      .call Op.see (fun j => .input (if j = 0 then x else y))
    exact congrFun (congrFun ((local_iff _ _ _ _).mp h) Port.result) test
  · rintro ⟨f,g,h⟩
    let m : Port → Bool → Bool
      | .left => f
      | .right => g
      | .result => id
    refine ⟨m,(fun p => m p.1 p.2.1 = p.2.2),?_,?_⟩
    · intro q r
      cases r with
      | input => rfl
      | call o x y z =>
        change Op _ _ at o
        cases o
        change t (x 0) (x 1) = u (y 0) (y 1)
        exact (h _ _).trans (congr (congrArg u (z 0)) (z 1))
    · rintro ⟨i,x,y⟩ p
      change Port at i
      cases i
      · rfl
      · rfl
      · exact p

def choices : List (Bool → Bool) := [fun _ => false,fun _ => true,id,(!·)]
theorem allMaps (f : Bool → Bool) : f ∈ choices := by
  have eq : f = (fun x => if x then f true else f false) := by funext x; cases x <;> rfl
  rw [eq]
  cases f true <;> cases f false <;> simp [choices] <;>
    first | left; funext x; cases x <;> rfl
          | right; left; funext x; cases x <;> rfl
          | right; right; left; funext x; cases x <;> rfl
          | right; right; right; funext x; cases x <;> rfl

def check := choices.any fun f => choices.any fun g =>
  decide (∀ x y, t x y = u (f x) (g y))

theorem correct : check t u = true ↔ Exchange (model t) (model u) := by
  simp only [check,exactTable,Uniform,List.any_eq_true,decide_eq_true_eq,allMaps,true_and]

def xorT : Table := fun x y => x != y
def orT : Table := fun x y => x || y

theorem gap : (∀ x y, ∃ a b, xorT x y = orT a b) ∧
    ¬ Exchange (model xorT) (model orT) := by
  refine ⟨fun x y => ⟨false,xorT x y,rfl⟩,?_⟩
  rw [← correct]
  decide

-- Without input commitments either side on its own can be related freely.
-- Any upper bound would have to relate a mismatching pair of results.
def blank (t : Table) : Env (model t) (fun _ => Empty) := fun _ x => nomatch x
abbrev F := Layer (model xorT) (model orT) (blank xorT) (blank orT)
def Safe (P : Rel (model xorT) (model orT)) :=
  Closed F P ∧ ∀ p, P p → Agree (model xorT) (model orT) p

theorem noLargest : ¬ ∃ P, Safe P ∧ ∀ Q, Safe Q → ∀ p, Q p → P p := by
  have small (i : Port) (ne : i ≠ .result) : Safe (fun p => p.1 = i) := by
    constructor
    · intro q r
      cases r with
      | input x => cases x
      | call o x y h =>
        change Op _ _ at o
        cases o
        have e : Port.left = Port.right := (h 0).trans (h 1).symm
        cases e
    · rintro ⟨j,x,y⟩ e
      change j = i at e
      subst j
      cases i <;> first | rfl | contradiction
  rintro ⟨P,⟨c,ok⟩,great⟩
  have r : ∀ j, P ⟨ports j,false,true⟩ := by
    intro j
    exact great _ (small (ports j) (by unfold ports; split <;> decide)) _ rfl
  have q : P ⟨Port.result,false,true⟩ := c (Layer.call (M := model xorT) (N := model orT) (a := blank xorT) (b := blank orT) (P := P) (i := Port.result) (d := ports) Op.see (fun _ => false) (fun _ => true) r)
  exact Bool.false_ne_true (ok _ q)

end Yuta.ContextExchange.Join
