import Init

/-! Shapes of first-order, strictly positive declarations with zero or one
parameter. No kernel is involved: both the surface resolver and the layouts
of the VM read these rows. -/
namespace YutaRun.Direct

inductive Field where
  | param | child
  deriving DecidableEq, Repr

structure Shape where
  parameter : Bool
  rows : List (List Field)
  deriving Repr, DecidableEq

def Shape.valid (d : Shape) : Bool :=
  d.rows.any (fun row => !row.contains .child) &&
    (d.parameter || d.rows.all (fun row => !row.contains .param))

-- Requiring a base row is a policy for this inhabited-data fragment.
-- Strict positivity follows from the field grammar, independently of this check.
structure Decl where
  shape : Shape
  valid : shape.valid = true
  deriving DecidableEq

def check (d : Shape) : Except String Decl :=
  if h : d.valid then .ok ⟨d,h⟩ else .error "no base row or unbound parameter"

abbrev Tag (d : Decl) := Fin d.shape.rows.length
def row (d : Decl) (j : Tag d) := d.shape.rows.get j

namespace Elim

inductive Kind where | inspect | fold deriving DecidableEq, Repr

def collect : {n : Nat} → {B : Fin n → Type} →
    ((i : Fin n) → Except String (B i)) → Except String ((i : Fin n) → B i)
  | 0,_,_ => .ok (fun i => Fin.elim0 i)
  | _+1,_,f => do
    let a ← f 0
    let b ← collect (fun i => f i.succ)
    return fun i => Fin.cases a b i

end Elim
end YutaRun.Direct
