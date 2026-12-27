import Tests.LambdaHints

open Surface UK2

namespace Depth14

def ty (n : Nat) := String.join (List.replicate n "N -> ") ++ "N"
def term : Nat → String
  | 0 => "Z"
  | n+1 => "fn(x) { match x { Z => " ++ term n ++ "; S => " ++
    (if n == 0 then "S" else "ones" ++ toString n ++ "()") ++ "; } }"

def source (d : Nat) : String := Id.run do
  let mut out := "Library M { data N { Z; S; } "
  for i in [1:d] do
    let ps := ", ".intercalate ((List.range i).map fun j => "y" ++ toString j)
    out := out ++ "fn ones" ++ toString i ++ "(): " ++ ty i ++ " { fn(" ++ ps ++ ") { S } } "
  return out ++ "fn test(): " ++ ty d ++ " { " ++ term d ++ " } }"

def zero : Expr → Expr
  | .pi k m a t => .lam k m a (zero t)
  | _ => .intro "M.N" 0 []

def run (depth : Nat) (count : Nat) : IO Unit := do
  let ms ← IO.ofExcept (parse "depth" (source depth))
  let b ← IO.ofExcept (build ms)
  let hs := b.world.hints.flatMap fun h =>
    if h.owner == "M.test" then List.replicate (count - 1) {h with term := zero h.type} ++ [h] else [h]
  let start ← IO.monoNanosNow
  IO.ofExcept (Reread.everythingWith {Reread.Tables.ofBuilt b with linked := hs} ms b)
  let stop ← IO.monoNanosNow
  IO.println s!"depth={depth} candidates={count} us={(stop-start)/1000}"
  (← IO.getStdout).flush

end Depth14

def main (args : List String) : IO Unit := do
  if !args.contains "only" then Tests.LambdaHints.check
  for d in [1:9] do
    for n in [1,2] do Depth14.run d n
