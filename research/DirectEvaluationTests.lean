import Tests.ClosedCode
import research.NormalizationContract
import research.NormalizationTests
import research.ParameterizedRenaming

namespace Yuta.Decision.Total.DirectTests
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory.NormalizationTests
open YutaUsage (Mode Calls)

def compare (p : Checked) (g : Ctx) (ty t expected : Expr) : E Unit := do
  let some u := normalizeIn p ⟨g,ty⟩ t | throw s!"rejected {repr t}"
  unless u == expected && u == (← computeAt 1024 t) do
    throw s!"disagreement on {repr t}"
  unless normalizeIn p ⟨g,ty⟩ u == some u do throw "not idempotent on fixture"

def tests : E String := do
  let d ← env
  let .isTrue h := build d | throw "environment"
  let p : Checked := ⟨d,h⟩
  let modes : List Mode := [.index,lin,.pass .erased,.pass .reuse,.pass .ghostReuse]
  let mut count := 0
  for k in [Calls.once,.many] do
    for b in modes do
      for i in [:32] do
        let x := Nat.repeat succ i zero
        -- The result of a discarded argument cannot depend on that argument.
        let body := if b == .index then zero else var 0
        let y := if b == .index then zero else x
        let t := app (lam k b N body) x
        if checkIn p ⟨[],N⟩ t then
          compare p [] N t y
          count := count + 1
  unless count == 192 do throw "empty comparison"
  for i in [:80] do
    let x := Nat.repeat succ i zero
    compare p [] N (copy x) x
  compare p [] (Vec (succ zero)) (rebuild one) one
  compare p [] N (global "two") (global "two")
  compare p [⟨lin,N⟩] N (copy (var 0)) (copy (var 0))
  let ty := sigma lin lin N N
  let ctx : Ctx := [⟨lin,ty⟩]
  let splitOpen := Expr.split (var 0) ty (pack ty (var 1) (var 0))
  compare p ctx ty splitOpen splitOpen
  compare p [] (pi .once lin N N) (lam .once lin N (app (lam .once lin N (var 0)) (var 0)))
    (lam .once lin N (var 0))
  -- This annotation computes to a sigma, which the machine finds as well.
  let ann := app (lam .many .index (.univ 0) (var 0)) ty
  let pair := pack ann zero (succ zero)
  compare p [] ty pair (pack ty zero (succ zero))
  let some u := normalizeIn p ⟨[],ty⟩ pair | throw "missing normal pair"
  let v ← Surface.Machine.view d (← Tests.ClosedCode.eval (← Tests.ClosedCode.table d) u)
  unless v == (← Yuta.Observation.payload d 8 u) do throw "normalized pair mismatch"
  unless v == (← Surface.Machine.view d (← Tests.ClosedCode.eval (← Tests.ClosedCode.table d) pair)) do throw "pair mismatch"
  let unused : Ctx := [⟨lin,N⟩]
  unless normalizeTyped p unused zero == some zero do throw "typed but under budget"
  if (normalizeIn p ⟨unused,N⟩ zero).isSome then throw "typing is not admission"
  if (normalizeTyped p [] Yuta.Metatheory.Discarded.omega).isSome then throw "typed omega"
  if (normalizeIn p ⟨[],N⟩ Yuta.Metatheory.Discarded.omega).isSome then throw "accepted omega"
  return s!"{count} beta, 80 recursive eliminations, Vec, global, neutral elim/split, binder, computed sigma, omega"

#eval show IO Unit from do
  IO.println (← IO.ofExcept tests)
end Yuta.Decision.Total.DirectTests
