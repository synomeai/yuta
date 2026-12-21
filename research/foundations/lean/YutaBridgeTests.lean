import YutaBridge
import Tests.ZeroBoundaries
import K10.Compare

namespace Yuta.K10.Z.BridgeTests
open K1 UseTree Boundaries Yuta.Bridge
def body (b c : Mode) (reopen : Bool) : Term 1 :=
  let p : Term 1 := .pack (fields b c) (.var 0) (.var 0)
  if reopen then .split p (fields b c) (.pack (fields b c) (.var 1) (.var 0)) else p

def viaApp : Term 0 := .app (.lam .once lin fnTy (.var 0)) idFn
def trial (o b c : Mode) (reopen : Bool) (u : Term 0) : Bool := Id.run do
  let t := body b c reopen
  let some (_,q) := scan (env1 o) t | return false
  let some (_,p) := check u | return false
  let whole := sub (fun _ => u) t
  let some code := executable whole | return false
  let some wired := linkCode (fun _ => p) q | return false
  let some linked := binaryLink q (fun _ => executable u) | return false
  return code == wired && wired == linked && observed b c whole &&
    observed b c (.app (duplicate o b c reopen) u)

def results := admitted.flatMap fun (o,b,c) => [false,true].flatMap fun r =>
  [idFn,viaApp].map fun u => trial o b c r u
#eval (results.length,results.count true)
#guard results.length == 156 && results.all id

def indexTest : Bool := Id.run do
  let some (_,q) := scan (.bind .nil idx familyTy) byOtherType | return false
  let some c := executable (sub (fun _ => onlyType) byOtherType) | return false
  return (check onlyType).isNone && binaryLink q (fun _ => none) == some c
#guard indexTest

def missingTest : Bool := Id.run do
  let t : Term 1 := .var 0
  let some (_,q) := scan (env1 lin) t | return false
  let some (_,p) := check noCode | return false
  return (executable (sub (fun _ => noCode) t)).isNone &&
    (linkCode (fun _ => p) q).isNone && (binaryLink q (fun _ => executable noCode)).isNone
#guard missingTest
end Yuta.K10.Z.BridgeTests
