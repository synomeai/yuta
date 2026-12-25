import research.UK4.Machine

/-! Reference output for Examples/Toolchain/Frame: the frame layout computed
by the Lean code generator, for every field list up to a given length. -/
namespace Tests.ToolchainFrame
open UK2 UK4

private def fields : List (String × Field × Bool) :=
  let linear := YutaUsage.Mode.pass .linear
  [("Kept",.stored ⟨linear,.univ 0⟩,false),("Child",.child linear [],true),
   ("Erased",.stored ⟨.index,.univ 0⟩,false),("ErasedChild",.child .index [],true)]

private def lists : Nat → List (List (String × Field × Bool))
  | 0 => [[]]
  | n+1 => let xs := lists n; xs ++ (xs.filter (·.length == n)).flatMap fun l => fields.map (l ++ [·])

private def source (l : List (String × Field × Bool)) :=
  l.foldl (fun t (n,_) => s!"Then({t},{n})") "None"

private def shown : List Bool → String
  | [] => "Outer"
  | b::bs => (if b then "Live(" else "Dead(") ++ shown bs ++ ")"

def main (args : List String) : IO Unit := do
  for l in lists (args.head?.bind String.toNat? |>.getD 5) do
    let routes := routeList "k" (l.map (·.2.1)) (l.map (·.2.2))
    IO.println s!"{source l}\t{shown (extend routes [])}"

end Tests.ToolchainFrame

def main := Tests.ToolchainFrame.main
