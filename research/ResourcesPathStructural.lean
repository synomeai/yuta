import research.ResourcesPathRoutes
import research.PrinciplesClosurePrinciple

namespace Yuta.Origin
open Closure

/-- Local choices. A repeatable visible port may also be routed into
a hidden position. The absence of weakening/contraction is substantive. -/
inductive Rule (P : Port × Paths → Prop) : Port × Paths → Prop where
  | none : Rule P (.absent,[])
  | wire (b : Bool) : Rule P (.exact b,[b])
  | discard (b : Bool) : Rule P (.free b,[])
  | attach {b x : Bool} {w : Paths} : (x = true → b = true) →
      P (.free b,w) → Rule P (.free b,x::w)

theorem positive : Mono Rule := by
  intro P Q e p h
  cases h with
  | none => exact .none
  | wire b => exact .wire b
  | discard b => exact .discard b
  | attach h l => exact .attach h (e _ l)

theorem permission (p : Port) (w : Paths) : Least Rule (p,w) ↔ allows p w := by
  constructor
  · intro h
    refine h (fun q => allows q.1 q.2) ?_
    intro q a
    cases a with
    | none | wire => rfl
    | discard => simp [allows]
    | attach e t =>
      intro x l
      rcases List.mem_cons.mp l with rfl|mem
      · exact e
      · exact t x mem
  · cases p with
    | absent => rintro (h : w = []); subst w; exact close _ positive .none
    | exact b => rintro (h : w = [b]); subst w; exact close _ positive (.wire b)
    | free b =>
      induction w with
      | nil => exact fun _ => close _ positive (.discard b)
      | cons x w ih =>
        intro h
        exact close _ positive (.attach (h x (by simp))
          (ih (fun y l => h y (List.mem_cons_of_mem _ l))))

/-- Syntax with one hole. There is no numeral for usage in the syntax. -/
inductive Tree where
  | closed
  | hole
  | hide (t : Tree)
  | both (l r : Tree)

def paths : Tree → Paths
  | .closed => []
  | .hole => [true]
  | .hide t => (paths t).map (fun _ => false)
  | .both l r => paths l ++ paths r

def fill (u : Tree) : Tree → Tree
  | .closed => .closed
  | .hole => u
  | .hide t => .hide (fill u t)
  | .both l r => .both (fill u l) (fill u r)

theorem substitution (t u : Tree) : paths (fill u t) = plug (paths t) (paths u) := by
  induction t with
  | closed => rfl
  | hole => simp [fill,paths,plug]
  | both l r a b => simp [fill,paths,a,b,plug]
  | hide t ih =>
    simp only [fill,paths,ih]
    generalize paths t = l
    induction l with
    | nil => rfl
    | cons a l h => simp [plug] at h ⊢; rw [h]

theorem summary (t u : Tree) :
    shape (paths (fill u t)) = mul (shape (paths t)) (shape (paths u)) := by
  rw [substitution,subst]

/-- These five tests do not even need a nontrivial substitution. -/
def realize : Shape → Tree
  | .empty => .closed
  | .hidden => .hide .hole
  | .visible => .hole
  | .hiddenMany => .both (.hide .hole) (.hide .hole)
  | .other => .both .hole .hole

theorem realized (s : Shape) : paths (realize s) = rep s := by cases s <;> rfl

inductive Context where
  | here
  | beside (w : Paths) (c : Context)
  | outside (w : Paths) (c : Context)
  | inside (w : Paths) (c : Context)

def Context.put : Context → Paths → Paths
  | .here,x => x
  | .beside w c,x => w ++ c.put x
  | .outside w c,x => plug w (c.put x)
  | .inside w c,x => plug (c.put x) w

theorem contextual (x y : Paths) :
    (∀ (c : Context) p, Least Rule (p,c.put x) ↔ Least Rule (p,c.put y)) ↔ shape x = shape y := by
  simp only [permission]
  constructor
  · exact fun h => (quotient x y).mp (h .here)
  · intro e c
    apply (quotient _ _).mpr
    induction c with
    | here => exact e
    | beside w c ih => rw [Context.put,Context.put,append,append,ih]
    | outside w c ih | inside w c ih => rw [Context.put,Context.put,subst,subst,ih]

end Yuta.Origin
