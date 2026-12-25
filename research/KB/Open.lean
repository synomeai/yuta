import YutaLang.Open
open YutaLang
namespace OpenStudy

def read (name : String) : IO String := IO.FS.readFile ("Examples/B0/" ++ name ++ ".yuta")
def unwrap (res : E α) : IO α := match res with
  | .ok a => pure a
  | .error msg => throw (IO.userError msg)

#eval show IO Unit from do
  let s := (← read "Flip") ++ (← read "Restore") ++ (← read "Twice")
  let p ← read "RoundTrip"
  let sel := ["Impl.Twice","Proof.RoundTrip"]
  let blocks ← unwrap (parse (s++p))
  let m ← unwrap (prepareOpen 64 blocks "Flip" "Restore" sel)
  -- Open imports do not excuse an unfilled internal proof.
  let partialBlocks ← unwrap (parse s)
  let .error err := prepareOpen 64 partialBlocks "Flip" "Restore" ["Impl.Twice"]
    | throw (IO.userError "missing proof accepted")
  unless err.contains "roundTrip" do throw (IO.userError err)
  for name in ["Direct","Rebuild"] do
    let input ← read name
    let providers ← unwrap (parse input)
    let ps := providers.filterMap fun | .provider a => some a | _ => none
    let ids := ["Impl."++name,"Proof."++name++"Law"]
    let out ← unwrap (m.bind 64 ps ids)
    -- Independently check the filled term with the ordinary checker.
    let .ok plan := YutaCheck.check 128 .nil out.term out.ty
      | throw (IO.userError "closed term recheck failed")
    unless plan == out.plan do throw (IO.userError "plan mismatch")
    let changed := input.replace "Pair(A),r,l" "Pair(A),l,r"
    unless changed != input do throw (IO.userError "unchanged")
    let bad ← unwrap (parse changed)
    let ps' := bad.filterMap fun | .provider a => some a | _ => none
    let .error msg := m.bind 64 ps' ids | throw (IO.userError "wrong flip accepted")
    unless msg.contains "mismatch" do throw (IO.userError msg)
    IO.println s!"KB20-22 Restore via {name} OK, changed flip rejected"
end OpenStudy
