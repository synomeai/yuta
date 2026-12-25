import YutaCore.Case
import YutaCheck.Family

namespace YutaCheck.Case
open YutaCore YutaUsage YutaCore.Case

inductive Error where
  | mode | coverage | scope (slot : Nat)
  | branch (slot : Nat) (error : Issue)
  deriving Repr, DecidableEq

abbrev Checked := Except Error

-- A finite table in declaration order. Explicit numbers prevent a
-- duplicate clause from silently replacing another clause.
structure Clause where
  slot : Nat
  size : Nat
  body : Term size

variable {t : YutaCore.Family.Table} {h : Header t}

def get {n : Nat} (rows : List Clause) (i : Fin n) (size : Nat) :
    Checked (Term size) := do
  let some r := rows[i.val]? | throw .coverage
  unless r.slot == i.val do throw .coverage
  if e : r.size = size then return e ▸ r.body
  throw (.scope i.val)

def all {F : Fin n → Type} (f : (i : Fin n) → Checked (F i)) :
    Checked ((i : Fin n) → F i) :=
  match n with
  | 0 => .ok fun i => Fin.elim0 i
  | _+1 => do
    let x ← f 0
    let xs ← all fun i => f i.succ
    return Fin.cases x xs

def motive (h : Header t) (rows : List Clause) : Checked (Motive h) := do
  unless rows.length == (YutaCore.Family.decl h.family).constructors.length do throw .coverage
  all fun j => get rows j ((YutaCore.Family.decl h.family).indices + (scope h j).size)

def check (fuel : Nat) (mode : Mode) (M : Motive h) (rows : List Clause) :
    Checked (Elim h M) := do
  if live : mode = .pass .linear then
    unless rows.length == (YutaCore.Family.decl h.family).constructors.length do throw .coverage
    let arms ← all (F := Arm h M) fun j => do
      let body ← get rows j (scope h j).size
      let ⟨p,hp⟩ ← (certify fuel (scope h j).ctx body (expected h M j)).mapError (.branch j.val)
      return ⟨body,p,hp⟩
    return ⟨mode,live,arms⟩
  throw .mode

-- Use the open case result as a linear argument of an ordinary term.
-- Lower this let into each row before the tag is known. Recheck the
-- whole application so the continuation cannot recapture spent inputs.
def continueWith (fuel : Nat) {M : Motive h} (e : Elim h M) (N : Motive h)
    (rows : List Clause) : Checked (Elim h N) := do
  unless rows.length == (YutaCore.Family.decl h.family).constructors.length do throw .coverage
  let arms ← all (F := Arm h N) fun j => do
    let k ← get rows j ((scope h j).size + 1)
    let body := Term.app (.lam .once (.pass .linear) (expected h M j) k) (e.arm j).body
    let ⟨p,w⟩ ← (certify fuel (scope h j).ctx body (expected h N j)).mapError (.branch j.val)
    return ⟨body,p,w⟩
  return ⟨e.mode,e.executable,arms⟩

end YutaCheck.Case
