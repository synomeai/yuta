import Yuta.Surface.Reread

/- As in Tests.SourceGaps, read equivalent source against a checked translation.
   Run the larger sizes under the memory monitor in compare.py. -/
open Surface

def program (name : String) (n : Nat) : String :=
  let t := (List.range n).foldl (fun x _ => s!"{name}({x})") "x"
  "Library Main {
    data T { Leaf; Node(T, T); }
    fn f(x: T): T { Node(x, x) }
    fn g(x: T): T { Node(x, x) }
    fn test(x: T): T { " ++ t ++ " } }"

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 9
  let all ← IO.ofExcept (parse "kernel" (program "f" n))
  let other ← IO.ofExcept (parse "source" (program "g" n))
  let b ← IO.ofExcept (build all)
  IO.ofExcept (Reread.everything all b)
  IO.ofExcept (Reread.everything other b)
  IO.println "checked"
