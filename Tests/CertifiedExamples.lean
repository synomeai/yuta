import Tests.Certified

namespace Tests.Certified
open Surface Yuta.Term Yuta.Metatheory Reread

/-! The theorem reads the sources that `sources` gives. There a law that the
reader does not compare has the body `refl` or none, so of such a law it says
only that the kernel has a proof of the statement, not that the proof is the one
that was written. The numbers say how many laws that is. -/
#eval show IO Unit from do
  let mut fns := 0
  let mut lost : List String := []
  let mut laws := 0
  let mut kept : List String := []
  let mut open_ : List String := []
  let mut split := 0
  for ps in examples do
    let all := (← ps.mapM fun p => do IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/{p}.yuta"))).flatten
    let x ← IO.ofExcept (loadAll all .parts)
    unless x.certified?.isSome do throw (.userError s!"{ps}: a premise does not hold")
    if x.placed.length > 1 then
      split := split + 1
      unless (← IO.ofExcept (loadAll all .whole)).certified?.isSome do throw (.userError s!"{ps}: a premise does not hold for the linked world")
    let src := x.srcs
    let old := bodies all
    let new := bodies src
    fns := fns + (old.filter (!·.2.1)).length
    laws := laws + (old.filter (·.2.1)).length
    lost := lost ++ ((old.filter fun d => !d.2.1 && !new.any (·.1 == d.1)).map (·.1))
    let plan := Structural.findPlan src
    unless Structural.structured src plan do throw (.userError s!"{ps}: the plan is not structured")
    open_ := open_ ++ src.flatMap fun m => m.items.filterMap fun
      | .fn d => if d.body.isSome && (plan m.name d.name).isNone then some (m.name ++ "." ++ d.name) else none
      | _ => none
    kept := kept ++ ((new.filter fun d => d.2.1 && !d.2.2).map (·.1))
  unless lost.isEmpty do throw (.userError s!"functions that the theorem does not read: {lost}")
  IO.println s!"{examples.length} programs, {split} of them put together from several parts, {fns} functions, all read; {laws} laws, {kept.length} read as written: {kept}; values not shown for {open_}"

end Tests.Certified
