import Yuta.Surface_Recheck
import Yuta.Surface_Exchange

namespace Tests.EditBoundary
open Surface Surface.Recheck

private def source := "Spec S { data B { L; H; } fn f: B { L } fn g: B { H } }"
private def client := "Spec C { use S; fn see: B { f } fn other: B { g } }"
private def files (s := source) (c := client) : Sources := [("a",s),("c",c)]

private def edits : Err Bool := do
  let first ← recheck [] (files source) .declarations
  let cache := first.map Report.event
  let test := fun (fs : Sources) (dirty failed : List String) => do
    let hot ← recheck cache fs .declarations
    let cold ← recheck [] fs .declarations
    let verdict := fun (rs : List Report) => rs.map fun r => (r.name,r.judgment.result.isOk)
    return verdict hot == verdict cold &&
      (hot.filter (!·.reused)).map (·.name) == dirty &&
      (hot.filter (!·.judgment.result.isOk)).map (·.name) == failed
  let touched := ["S.f","C.see"]
  unless ← test (files source) [] [] do return false
  unless ← test (files (source.replace "{ L }" "{ H }")) touched [] do return false
  unless ← test (files (source.replace "{ L }" "{ Z }")) touched touched do return false
  unless ← test (files (source.replace "f: B" "f: Z")) touched touched do return false
  unless ← test (files source (client.replace "{ f }" "{ g }")) ["C.see"] [] do return false
  let drop := source.replace "fn g: B { H }" ""
  unless ← test (files drop) ["C.other"] ["C.other"] do return false
  let shadow := files source (client.replace "use S;" "use S; use T;") ++
    [("t","Spec T { use S; fn f: B { H } }")]
  let rs ← recheck cache shadow .declarations
  unless rs.any (fun r => r.name == "C" && !r.judgment.result.isOk) do return false
  let some job := (← plan .modules (files source)).find? (·.name == "C") | return false
  let b := boundary (traces cache) job.input
  return b.kernel.lookup "C.see" == some ["S.f"] &&
    b.retain ["C.see"] == ["C.see","S.B","S.f"]

#guard edits.toOption == some true

private def compare (old new : String) : Err (List String) := do
  let read := fun src => do
    let ms ← Choose.decided (← parse "x" src) true
    return (release (← certify build ms)).readable
  let v ← sideBySide (← read old) (← read new) false
  let s ← v.exchange
  return (s.items.filter isHole).map (·.name)

-- Both dependencies are closed in all four versions. Closedness alone
-- would wrongly accept 12 of the 16 pairs of tables.
#eval show IO Unit from do
  let table := fun f g => "Spec S { data B { L; H; } fn f: B; fn g: B; } " ++
    "Spec I -> S { fn f { " ++ f ++ " } fn g { " ++ g ++ " } }"
  let bits := ["L","H"]
  for a in bits do
    for b in bits do
      for x in bits do
        for y in bits do
          let actual ← IO.ofExcept (compare (table a b) (table x y))
          let want := (if a == x then [] else ["f_same"]) ++ (if b == y then [] else ["g_same"])
          unless actual == want do throw (IO.userError (reprStr (a,b,x,y,actual,want)))

#print axioms Surface.Kernel.inputs_direct
#print axioms Surface.Kernel.inputs_positions
#print axioms Boundary.least
#print axioms recheck_eq
#print axioms Versions.remaining_iff
end Tests.EditBoundary
