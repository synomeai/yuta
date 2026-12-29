import Yuta.Surface.Approval
open Surface UK2

def examine (src : String) : String := Id.run do
  let .ok ms := parse "t" src | return "parse"
  let .ok b := build ms | return "reject"
  let idle := (b.world.rewrites.toList.map fun (p,g) => s!"{p.line}.{p.col}.{if g.isSome then 1 else 0}").mergeSort
  let flags := String.intercalate "," idle
  if !b.owed.isEmpty then return "owed " ++ flags
  if let .error e := Reread.everything ms b then return "reread " ++ flags ++ " " ++ ((e.replace "\n" " ").take 130).toString
  let mut bodies := []
  for (entry,_,k) in b.world.env.log do
    let .const key _ (some t) := entry | continue
    if (k.get.push entry).isNone then return "kernel " ++ key
    bodies := (key ++ "=" ++ (reprStr t).replace "\n" " ") :: bodies
  return "ok " ++ flags ++ " " ++ String.intercalate "|" bodies

def main (args : List String) : IO Unit := do
  for path in args do
    for src in (← IO.FS.readFile path).splitOn "\n---\n" do
      IO.println (examine src)
