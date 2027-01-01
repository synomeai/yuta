import Yuta.Ownership_IssuedRun

namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Admission Surface.Machine Emission.Closure
section Examples
private def bit := Expr.fam "B" []
private def one := Expr.intro "B" 1 []
private def many := YutaUsage.Grant.reuse

private def trial (t : Expr) : Option Result := do
  let d ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let r ← (check d (d.entry t)).toOption
  return execute d.log.tabled.table.2.ready r

#guard (trial (.var 0)).isNone
#guard (trial (.lam .once lin bit one)).isNone
#guard match trial (.lam .once lin bit (.var 0)) with
  | some (some 0,#[.fn [] f]) => match f.apply [some 7] with
    | .ret (some 7) => true
    | _ => false
  | _ => false
#guard match trial (.app (.app (.lam .once many bit (.lam .many many bit (.var 1))) one)
    (.intro "B" 0 [])) with
  | some (some p,h) => match h[p]? with
    | some (.node _ 1 []) => true
    | _ => false
  | _ => false
end Examples
end AutoRegion.Joint.Closure.IssuedRun
