import YutaLang.Open
import YutaRun.Machine

namespace ExtDerived
open YutaLang YutaRun

def loadExtension (src : String) : YutaLang.E CheckedModule := do
  let bs ← parse (include_str "../Examples/B0/Flip.yuta")
  let more ← parse src
  prepareOpen 64 (bs ++ more) "Flip" "WithFlip" ["Impl.ViaFlip","Proof.ViaLaw"]

def extension := include_str "WithFlip.yuta"

def test : YutaLang.E Bool := do
  let client ← loadExtension extension
  for (file,name) in [(include_str "../Examples/B0/Direct.yuta","Direct"),
      (include_str "../Examples/B0/Rebuild.yuta","Rebuild")] do
    let [.provider d,.provider h] ← parse file | throw "provider"
    let out ← client.bind 64 [d,h] ["Impl." ++ name,"Proof." ++ name ++ "Law"]
    let some (.pair op .absent) := emit out.plan | throw "emit"
    let code := Code.app (.app (.app (.app op .absent) .absent) (.slot 0)) (.lam true (.slot 0))
    let .pair (.atom .right 3) (.atom .left 2) ←
      eval 128 [.pair (.atom .left 2) (.atom .right 3)] code | throw "wrong value"
  return true

def reject (src : String) := match loadExtension src with
  | .ok _ => "accepted"
  | .error e => e

#guard test.toOption == some true
#guard (reject (extension.replace "k(flip(A,p))" "k(p)")).contains "Fault.mismatch"
#guard (reject (extension.replace "k(flip(A,p))" "(lam linear unused: Pair(A). k(flip(A,p)))(p)")).contains "Fault.binder"

end ExtDerived
