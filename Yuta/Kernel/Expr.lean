import Init

namespace Yuta

inductive Universe where
  | prop
  | type (level : Nat)
  deriving Repr, DecidableEq

inductive Phase where
  | exist
  | erase
  deriving Repr, DecidableEq

inductive Usage where
  | linear
  | unrestricted
  deriving Repr, DecidableEq

/-- Conditions on the types supplied by a type or family parameter.
    The parameter itself remains erased. -/
structure Requirement where
  value : Bool := false
  share : Bool := false
  deriving Repr, DecidableEq

structure Binder where
  phase : Phase
  usage : Usage
  requires : Requirement := {}
  deriving Repr, DecidableEq

/-- Raw syntax. Variables count all intervening binders, including erased ones.
    A Pi's call contract concerns the function, independently of its parameter.
    Constants are opaque names here; declaration checking is a separate step. -/
inductive Expr where
  | sort (u : Universe)
  | var (index : Nat)
  | const (name : String)
  | pi (calls : Usage) (param : Binder) (domain codomain : Expr)
  | lam (param : Binder) (domain body : Expr)
  | app (fn arg : Expr)
  | sigma (first second : Binder) (domain family : Expr)
  | pair (annotation fst snd : Expr)
  /-- In body, 0 is the second component and 1 is the first. -/
  | unpack (value body : Expr)
  | letE (binder : Binder) (value body : Expr)
  deriving Repr, DecidableEq

end Yuta
