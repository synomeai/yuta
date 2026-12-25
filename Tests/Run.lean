import YutaRun.Projection
import YutaRun.Store

namespace YutaRun.Tests
open YutaCore YutaUsage

def before : Store := ⟨⟨1,2,3⟩,12,37⟩
def observed (grant : Bool) (s : Store) : String :=
  match observe before before.tag grant 45 s with
  | .ok _ => "ok"
  | .error e => e

#guard observed true before == "missing write"
#guard observed true ⟨⟨1,2,4⟩,12,37⟩ == "write observation mismatch"
#guard observed true ⟨⟨1,2,4⟩,45,38⟩ == "write observation mismatch"
#guard observed true ⟨⟨1,2,4⟩,45,37⟩ == "ok"
#guard observed false before == "ok"
#guard observed false ⟨⟨1,2,3⟩,45,37⟩ == "write observation mismatch"

-- No runtime value is manufactured for a type in a live field.
#guard (emit (n := 0) (.pack (.pass .linear) .index .missing .missing)).isNone
#guard emit (n := 0) (.lam .index (.lam (.pass .linear) (.var 0))) ==
  some (.lam false (.lam true (.slot 0)))
#guard emit (n := 1) (.app (.pass .erased) (.var 0) (.var 0)) ==
  some (.app (.slot 0) .absent)

def failure (r : E Value) : String := match r with
  | .error e => e
  | .ok _ => "ok"
#guard failure (eval 5 [] (.app (.lam false (.slot 0)) .absent)) == "read of erased slot"
#guard failure (eval 0 [] .absent) == "execution budget exhausted"
#guard failure (eval 5 [] (.app (.lam true (.slot 0)) .absent)) == "missing runtime argument"

end YutaRun.Tests
