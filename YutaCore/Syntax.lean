import Init

/-! Scoped syntax extracted from K10.Zero.Syntax. No typing, usage analysis,
or evaluation is implied by membership in Term n. -/
namespace YutaCore

/-- Calls permitted on the function itself, independent of its parameter. -/
inductive Calls where
  | once | many
  deriving DecidableEq, Repr

/-- Modes for passing a value or evidence. Usage bounds belong to A1.3. -/
inductive PassMode where
  | linear | erased | reuse | ghostReuse
  deriving DecidableEq, Repr

/-- An index can be mentioned without consuming a value or evidence. -/
inductive Mode where
  | index
  | pass (mode : PassMode)
  deriving DecidableEq, Repr

/-- A de Bruijn index of zero denotes the most recent binder.
In split the motive sees the whole pair. The body instead sees the first
component at index 1 and the second at index 0. -/
inductive Term : Nat → Type where
  | univ (level : Nat) : Term n
  | var (i : Fin n) : Term n
  | pi (calls : Calls) (mode : Mode) (domain : Term n) (body : Term (n+1)) : Term n
  | lam (calls : Calls) (mode : Mode) (domain : Term n) (body : Term (n+1)) : Term n
  | app (fn arg : Term n) : Term n

  | sigma (first second : Mode) (A : Term n) (B : Term (n+1)) : Term n
  | pack (annotation x y : Term n) : Term n
  | split (value : Term n) (motive : Term (n+1)) (body : Term (n+2)) : Term n
  deriving DecidableEq, Repr

/-- Check raw indices before forming a variable. Fin literals and casts
can wrap around, which must never silently redirect a source reference. -/
def Term.var? (n i : Nat) : Option (Term n) :=
  if h : i < n then some (.var ⟨i,h⟩) else none

theorem Term.var?_none (n i : Nat) : var? n i = none ↔ n ≤ i := by
  simp [var?, Nat.not_lt]

@[simp] theorem Term.var?_val (i : Fin n) : var? n i.val = some (.var i) := by
  simp [var?, i.isLt]

end YutaCore
