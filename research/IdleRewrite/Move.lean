import Yuta.Surface.Versions
open Surface

def readQueue (name : String) : IO (List Surface.Module) := do
  let path := ".work/IR/Examples/Queue/" ++ name ++ ".yuta"
  IO.ofExcept (parse path (← IO.FS.readFile path))

def main : IO Unit := do
  let spec ← readQueue "Spec"
  let a ← IO.ofExcept (certify build (spec ++ (← readQueue "Chain")))
  let b ← IO.ofExcept (certify build (spec ++ (← readQueue "Tagged")))
  let v ← IO.ofExcept (sideBySide (release a).readable (release b).readable false)
  let s ← IO.ofExcept v.exchange
  let checked ← IO.ofExcept (certify allAtOnce (oneName (v.all ++ [s] ++ (← readQueue "Move"))))
  let sites := checked.val.world.rewrites.toList.filter fun (p,_) => p.file.endsWith "Move.yuta"
  IO.println s!"Move {sites.length} idle {(sites.filter (·.2.isSome)).length}"
