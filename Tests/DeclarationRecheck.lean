import Yuta.Surface.DeclarationRecheck
open Surface

#eval show IO Unit from do
  let src := fun value => [("s","Spec S { data B { L; H; } fn x:B { " ++ value ++ " } fn y:B { H } fn z:B { x } }")]
  let jobs ← IO.ofExcept (Recheck.declarations [] (src "L"))
  let old := (Recheck.update [] jobs).map Recheck.Report.judgment
  let next ← IO.ofExcept (Recheck.declarations old (src "H"))
  let cuts : List (List Nat) := [[],[1],[2],[1,1],[0,1,0,1,0,1,0],[20]]
  for widths in cuts do
    let reports := Recheck.byBlock (.cut widths) (fun _ => old) next
    unless reports.all (·.judgment.checked.isOk) &&
        (reports.filter (·.reused)).map (·.name) == ["S.B","S.y"] do
      throw (IO.userError (reprStr (reports.map fun r => (r.name,r.reused,r.judgment.checked.isOk))))

#print axioms Surface.Recheck.byBlock_eq
#print axioms Surface.Recheck.Boundary.least
