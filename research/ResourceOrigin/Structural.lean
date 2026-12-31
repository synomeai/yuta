import research.ResourceOrigin.Paths
import research.Closure.Principle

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

namespace Multi
variable {X Y Z : Type}

inductive Expr (X : Type) where
  | constant
  | var (x : X)
  | pair (a b : Expr X)
  | erase (t : Expr X)

/-- Interpret the same four constructors as syntax, paths or their summaries. -/
def fold {A : Type} (zero : A) (pair : A → A → A) (erase : A → A) (ρ : X → A) : Expr X → A
  | .constant => zero
  | .var x => ρ x
  | .pair x y => pair (fold zero pair erase ρ x) (fold zero pair erase ρ y)
  | .erase x => erase (fold zero pair erase ρ x)

theorem map_fold {A B : Type} {z : A} {p : A → A → A} {e : A → A}
    {z' : B} {p' : B → B → B} {e' : B → B} (f : A → B)
    (hz : f z = z') (hp : ∀ a b, f (p a b) = p' (f a) (f b))
    (he : ∀ a, f (e a) = e' (f a)) (ρ : X → A) (t : Expr X) :
    f (fold z p e ρ t) = fold z' p' e' (fun x => f (ρ x)) t := by
  induction t with
  | constant => exact hz
  | var => rfl
  | pair _ _ l r => exact (hp _ _).trans (congr (congrArg p' l) r)
  | erase _ h => exact (he _).trans (congrArg e' h)

def replace (f : X → Expr Y) := fold .constant .pair .erase f
def interpret (ρ : X → Paths) := fold [] (· ++ ·) (plug [false]) ρ
def compact (ρ : X → Shape) := fold .empty add (mul .hidden) ρ

theorem fusion (ρ : X → Paths) (t : Expr X) :
    shape (interpret ρ t) = compact (fun x => shape (ρ x)) t :=
  map_fold shape rfl append (subst [false]) ρ t

theorem applyAll (ρ : Y → Shape) (f : X → Expr Y) (t : Expr X) :
    compact ρ (replace f t) = compact (fun x => compact ρ (f x)) t :=
  map_fold (compact ρ) rfl (fun _ _ => rfl) (fun _ => rfl) f t

def readAt [DecidableEq Y] (y : Y) (x : Y) : Paths := if x = y then [true] else []
def useAt [DecidableEq Y] (y : Y) (t : Expr Y) :=
  compact (fun z => shape (readAt y z)) t

theorem transport [DecidableEq Y] (f : X → Expr Y) (y : Y) (t : Expr X) (p : Port) :
    Closure.Least Rule (p,interpret (readAt y) (replace f t)) ↔
    permits p (compact (fun x => useAt y (f x)) t) := by
  rw [permission,reflect,fusion,applyAll]
  rfl

theorem chain (f : X → Expr Y) (g : Y → Expr Z) (t : Expr X) :
    replace g (replace f t) = replace (fun x => replace g (f x)) t :=
  map_fold (replace g) rfl (fun _ _ => rfl) (fun _ => rfl) f t

def both : Expr Bool := .pair (.var false) (.var true)

theorem alias :
    (∀ x, permits (.exact true) (useAt x both)) ∧
    ¬ permits (.exact true) (useAt () (replace (fun _ => .var ()) both)) := by
  constructor
  · intro x; cases x <;> rfl
  · intro h
    change Shape.other = Shape.visible at h
    cases h

end Multi

/-- A single hole is the special case with one variable name. -/
abbrev Tree := Multi.Expr Unit
def paths : Tree → Paths := Multi.interpret (fun _ => [true])
def fill (u : Tree) : Tree → Tree := Multi.replace (fun _ => u)

theorem substitution (t u : Tree) : paths (fill u t) = plug (paths t) (paths u) := by
  have unit : plug [true] (paths u) = paths u := by simp [plug]
  calc
    _ = Multi.interpret (fun _ => paths u) t :=
      Multi.map_fold paths rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => u) t
    _ = _ := by
      conv => lhs; rw [← unit]
      symm
      exact Multi.map_fold (fun w => plug w (paths u)) rfl
        (by intros; simp [plug]) (by intros; simp [plug, List.flatMap_map, List.map_flatMap, Function.comp_def])
        (fun _ => [true]) t

theorem summary (t u : Tree) :
    shape (paths (fill u t)) = mul (shape (paths t)) (shape (paths u)) := by
  rw [substitution,subst]

/-- These five tests do not even need a nontrivial substitution. -/
def realize : Shape → Tree
  | .empty => .constant
  | .hidden => .erase (.var ())
  | .visible => .var ()
  | .hiddenMany => .pair (.erase (.var ())) (.erase (.var ()))
  | .other => .pair (.var ()) (.var ())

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
