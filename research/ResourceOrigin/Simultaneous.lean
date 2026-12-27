import research.ResourceOrigin.Structural

/-! Many names, potentially identified after substitution. Each input is
interpreted by all its paths to one chosen target in the next context. -/
namespace Yuta.Origin.Multi
variable {X Y Z : Type}

inductive Expr (X : Type) where
  | constant
  | var (x : X)
  | pair (a b : Expr X)
  | erase (t : Expr X)

def replace (f : X → Expr Y) : Expr X → Expr Y
  | .constant => .constant
  | .var x => f x
  | .pair a b => .pair (replace f a) (replace f b)
  | .erase t => .erase (replace f t)

def interpret (ρ : X → Paths) : Expr X → Paths
  | .constant => []
  | .var x => ρ x
  | .pair a b => interpret ρ a ++ interpret ρ b
  | .erase t => plug [false] (interpret ρ t)

def compact (ρ : X → Shape) : Expr X → Shape
  | .constant => .empty
  | .var x => ρ x
  | .pair a b => add (compact ρ a) (compact ρ b)
  | .erase t => mul .hidden (compact ρ t)

theorem fusion (ρ : X → Paths) (t : Expr X) :
    shape (interpret ρ t) = compact (fun x => shape (ρ x)) t := by
  induction t with
  | constant | var => rfl
  | pair a b l r => rw [interpret,append,l,r,compact]
  | erase t h => rw [interpret,subst,h]; rfl

theorem applyAll (ρ : Y → Shape) (f : X → Expr Y) (t : Expr X) :
    compact ρ (replace f t) = compact (fun x => compact ρ (f x)) t := by
  induction t with
  | constant | var => rfl
  | pair a b l r => rw [replace,compact,l,r,compact]
  | erase t h => rw [replace,compact,h,compact]

def readAt [DecidableEq Y] (y : Y) (x : Y) : Paths := if x = y then [true] else []
def useAt [DecidableEq Y] (y : Y) (t : Expr Y) :=
  compact (fun z => shape (readAt y z)) t

theorem transport [DecidableEq Y] (f : X → Expr Y) (y : Y) (t : Expr X) (p : Port) :
    Closure.Least Rule (p,interpret (readAt y) (replace f t)) ↔
    permits p (compact (fun x => useAt y (f x)) t) := by
  rw [permission,reflect,fusion,applyAll]
  rfl

theorem chain (f : X → Expr Y) (g : Y → Expr Z) (t : Expr X) :
    replace g (replace f t) = replace (fun x => replace g (f x)) t := by
  induction t with
  | constant | var => rfl
  | pair a b l r => rw [replace,replace,l,r,replace]
  | erase t h => rw [replace,replace,h,replace]

def both : Expr Bool := .pair (.var false) (.var true)

theorem alias :
    (∀ x, permits (.exact true) (useAt x both)) ∧
    ¬ permits (.exact true) (useAt () (replace (fun _ => .var ()) both)) := by
  constructor
  · intro x; cases x <;> rfl
  · intro h
    change Shape.other = Shape.visible at h
    cases h

end Yuta.Origin.Multi
