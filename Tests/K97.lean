import K97
namespace Yuta.K97.Tests
open K96

def start : Heap Nat Page := fun i =>
  if i = 7 then some (none,none)
  else if i = 1000000 then some (some false,some true)
  else none

def adaptive (accept : Bool) : Client Nat Outcome :=
  .ask (7,.put false true accept) fun r =>
    match r with
    | none => .ask (7,.put false true true) fun _ => one 7 (.read false)
    | some _ => one 1000000 (.read false)

#guard (exec standard (one 8 (.read false)) start).isNone
#guard ((exec standard (one 7 (.put true true false)) start).map
  fun (_,r,h) => r == none && h 7 == start 7) == some true

def demo (accept : Bool) : Option Bool := do
  let (l,v,s) ← eval packed (adaptive accept) ⟨false,start⟩
  return l.length == (if accept then 2 else 3) &&
    v == some (.found (some (!accept))) &&
    s.raw 1000000 != start 1000000 && view s 1000000 == start 1000000 &&
    view s 7 == some (some true,none)
#guard demo true == some true
#guard demo false == some true

def swapDemo : Option Bool := do
  let a : Layout := ⟨false,false⟩
  let b : Layout := ⟨true,true⟩
  let old ← engine a
  let new ← engine b
  let ad ← adapter a b
  let (l,v,h) ← exec (invoke old.code) (adaptive false) start
  let (k,w,t) ← exec (invoke new.code) (adaptive false) (migrate ad start)
  return l == k && v == w && w == some (.found (some true)) &&
    t 7 == migrate ad h 7 && t 1000000 == migrate ad h 1000000 && t 8 == none
#guard swapDemo == some true

open Ledger in
example : Path ⟨[60,40],none⟩ ⟨[50,50],none⟩ :=
  .next (.next (.start _) (.withdraw [] [40] 50 10)) (.deposit [50] [] 40 10)
end Yuta.K97.Tests
