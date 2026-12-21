import YutaLang.Open
import YutaRun.Machine

namespace YutaLang.OpenTests

def flip := include_str "../Examples/B0/Flip.yuta"
def restore := include_str "../Examples/B0/Restore.yuta"
def twice := include_str "../Examples/B0/Twice.yuta"
def proofSrc := include_str "../Examples/B0/RoundTrip.yuta"
def direct := include_str "../Examples/B0/Direct.yuta"
def rebuilt := include_str "../Examples/B0/Rebuild.yuta"

def client : E CheckedModule := do
  let blocks ← [flip,restore,twice,proofSrc].mapM parse
  prepareOpen 16 blocks.flatten "Flip" "Restore" ["Impl.Twice","Proof.RoundTrip"]

def run : E Unit := do
  -- Neither provider has been read when the checked mapping is produced.
  let c ← client
  let x := c.entry
  let p ← (YutaCheck.check 16 x.contract x.entry x.expected).mapError reprStr
  unless p == x.plan do throw "open plan differs"
  for (file,name) in [(direct,"Direct"),(rebuilt,"Rebuild")] do
    let [.provider i,.provider h] ← parse file | throw "bad fixture"
    let out ← c.bind 16 [i,h] ["Impl." ++ name,"Proof." ++ name ++ "Law"]
    let q ← (YutaCheck.check 16 .nil out.term out.ty).mapError reprStr
    unless q == out.plan do throw "rechecked plan differs"
    let some (.pair op .absent) := YutaRun.emit out.plan | throw "evidence survived"
    let code := YutaRun.Code.app (.app op .absent) (.slot 0)
    for (a,b) in [(11,23),(0,255),(37,37)] do
      let input := YutaRun.Value.pair (.atom .left a) (.atom .right b)
      let .pair (.atom .left l) (.atom .right r) ← YutaRun.eval 128 [input] code
        | throw "wrong origin"
      unless l == a && r == b do throw "wrong values"

#guard run.toOption.isSome

end YutaLang.OpenTests
