import Yuta.Surface_ContextExchange_Boundary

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
    exact h.observe test
  · rintro ⟨f,g,h⟩
    let m : Port → Bool → Bool
      | .left => f
      | .right => g
      | .result => id
    refine ⟨m,Compatible.ofHom ?_ ?_⟩
    · intro i x
      change Port at i
      cases i <;> rfl
    · intro k d i o x
      change Op _ _ at o
      cases o
      exact h _ _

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

theorem noLargest :
    Compatible (model xorT) (model orT) (blank xorT) (blank orT) ∧
    ¬ HasLargest (blank xorT) (blank orT) := by
  have small (i : Port) (ne : i ≠ .result) :
      Safe (model xorT) (model orT) (blank xorT) (blank orT) (fun p => p.1 = i) := by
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
  refine ⟨⟨_,small .left (by decide)⟩,fun largest => ?_⟩
  have r : ∀ j, safeUnion (blank xorT) (blank orT) ⟨ports j,false,true⟩ :=
    fun j => ⟨_,small (ports j) (by unfold ports; split <;> decide),rfl⟩
  obtain ⟨_,h,q⟩ : safeUnion (blank xorT) (blank orT) ⟨Port.result,false,true⟩ :=
    largest_iff.mp largest (Layer.call (M := model xorT) (N := model orT)
      (a := blank xorT) (b := blank orT) (P := safeUnion (blank xorT) (blank orT))
      (i := Port.result) (d := ports) Op.see (fun _ => false) (fun _ => true) r)
  exact Bool.false_ne_true (h.2 _ q)

end Yuta.ContextExchange.Join
