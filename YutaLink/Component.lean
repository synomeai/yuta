import YutaLink.Link
import YutaCheck.Kernel

namespace ModuleBoundary
open YutaCore YutaUsage

-- The public face omits registry identity and resource keys. Keep the
-- original Product for link audit and provenance.
def publicFace {n : Nat} (x : YutaLink.Client n) : Interface :=
  ⟨n,x.contract,x.checked.typed.context,x.checked.context⟩

def fromProduct {n : Nat} {x : YutaLink.Client n} {env choice allocation}
    (p : YutaLink.Product x env choice allocation) : Component empty (publicFace x) where
  term := YutaLink.images p.table
  plan := p.plans
  typed := p.admissible.typed
  valid := p.admissible.valid
  safe := fun _ _ i => Fin.elim0 i
  supply := fun i _ => (p.providers i).usage

/-- Compatibility wrapper. Only the linker introduces Problem.checker. -/
def certify (fuel : Nat) (I O : Interface) (s : Sub O.n I.n) :
    YutaLink.Result (Component I O) :=
  ((YutaKernel.checkSubstitution fuel I O s).map Subtype.val).mapError YutaLink.Problem.checker

end ModuleBoundary
