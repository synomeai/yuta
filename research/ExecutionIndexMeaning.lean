import Yuta.Surface.Link
import Tests.SourceProof.Meaning

open Surface Surface.Meaning

def byte (n : Nat) : Val :=
  .con "B" ((List.range 8).reverse.map fun i => .con (toString (n / 2^i % 2)) [])

def bytes (ns : List Nat) : Val :=
  ns.foldr (fun n r => .con "More" [byte n,r]) (.con "End" [])

def full (n : Nat) : Val := .con "Full" [byte n]

def same : Nat → Val → Val → Bool
  | n+1, .con k xs, .con l ys => k == l && xs.length == ys.length &&
      (xs.zip ys).all fun (x,y) => same n x y
  | n+1, .pair x y, .pair a b => same n x a && same n y b
  | _, _, _ => false

def main : IO Unit := do
  let files := ["Examples/Word/Word.yuta","Examples/Word/Bytes.yuta","Tests/Host/Row.yuta","research/scripts/execution-index/Probe.yuta"]
  let all := (← (files ++ ["research/scripts/execution-index/Cell.yuta"]).mapM fun (f : String) => do
    IO.ofExcept (parse f (← IO.FS.readFile f))).flatten
  let call := fun (name : String) (args : List Val) => do
    applyAt all 3000 (← evalAt all 3000 "Probe" [] (.name {} name [])) args
  let n := (List.range 64).foldl (fun r _ => Val.con "S" [r]) (.con "Z" [])
  for (name,args,expected) in [
      ("rowTest",[bytes [1,2], byte 7, .con "0" []],bytes [1,2,7]),
      ("readAfter",[full 1,byte 7],byte 1),
      ("write",[full 1,byte 7],.pair (byte 7) (full 254)),
      ("back",[full 1,byte 7],.pair (byte 7) (full 1)),
      ("local",[full 1,byte 7],.pair (byte 7) (full 1)),
      ("lawTest",[full 1,byte 7],.pair (byte 7) (full 1)),
      ("recTest",[n,full 1],full 1),
      ("polyTest",[full 1,bytes [1,2]],.pair (bytes [1,2]) (full 1))] do
    unless (call name args).any (same 100 expected) do throw (IO.userError name)
    IO.println s!"{name} OK"
  for (name,args) in [("later",[full 1]),("deep",[n,full 1]),("capture",[full 1])] do
    let some (.pair f s) := call name args | throw (IO.userError name)
    unless same 100 s (full 1) && (applyAt all 100 f [byte 7]).any (same 100 (byte 7)) do
      throw (IO.userError name)
    IO.println s!"{name} OK"
  let three := (List.range 3).foldl (fun r _ => Val.con "S" [r]) (.con "0" [])
  let push := fun x => Val.con "Push" [byte x,.con "0" [],.con "Empty" []]
  for (name,x) in [("after",1),("later",254)] do
    let some f := evalAt all 100 "Cell" [] (.name {} name []) | throw (IO.userError name)
    unless (applyAt all 500 f [three,push 1]).any (same 100 (push x)) do throw (IO.userError name)
    IO.println s!"Cell.{name} OK"
