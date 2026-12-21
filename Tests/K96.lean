import K96

namespace Yuta.K96.Tests
open K92 K92.Examples K93

def v1 : Layout := ⟨false,false⟩
def v2 : Layout := ⟨true,true⟩
def start : Disk := ⟨7,42,8,v1,(none,none),[97]⟩
def ok (x : Except ε α) := match x with | .ok _ => true | _ => false
def err (x : Except ε α) := match x with | .ok _ => none | .error e => some e
def yes (x : Option Bool) := x == some true

#guard pages.length == 9 && requests.length == 10 && layouts.length == 4
#guard layouts.all fun l => (engine l).isSome
#guard layouts.all fun a => layouts.all fun b => (adapter a b).isSome

-- Check packages without the other providers and change registration order.
#guard ok (build [(60,api),(61,indexPkg)])
#guard ok (build [(60,api),(62,codecPkg true)])
#guard ok (build [(60,api),(63,codecPkg false)])
#guard ok (standalone storeClient)
#guard ok (standalone migrationClient)
#guard ok (assemble [(60,api),(63,codecPkg false),(62,codecPkg true),(61,indexPkg)]
  storeClient (keys v2) witnesses)
#guard err (assemble packages storeClient [⟨61,2⟩,⟨62,0⟩,⟨63,0⟩] witnesses) == some (.law 1)
#guard err (assemble packages storeClient [⟨61,0⟩,⟨62,1⟩,⟨63,0⟩] witnesses) == some (.law 3)
#guard err (assemble packages storeClient (keys v1) []) == some .arity

-- Linear state cannot be dropped, duplicated or recreated by the client.
def useState (ty t : T) : Client := {
  imports := pins,ports := [⟨.linear,state⟩],result := ty,body := t}
#guard err (standalone (useState B (bit true))) == some (.kernel .usage)
def twice := T.sigma .linear .linear state state
#guard err (standalone (useState twice (.pack twice (.v 0) (.v 0)))) == some (.kernel .usage)
#guard err (standalone {storeClient with
  body := stepTerm (finish (reply 4) (.mk 5 0 [] []) (.v 4) (.v 3))}) == some (.kernel .scope)

-- A type-correct but corrupt failure path swaps the physical cells.
def corrupt := {storeClient with body := stepTerm (finish (reply 4) (.v 6) (.v 3) (.v 4))}
#guard ok (assemble packages corrupt (keys v1) witnesses)
#guard yes (do
  let f ← (compile corrupt (selectLayout v1)).toOption
  let p : Page := (some true,none)
  return !checks v1 f && invoke f p (.put false false false) == some (none,(none,some true)))

-- Omitting migration can lose a saved value even when both stores work.
#guard yes (do
  let unchanged ← adapter v1 v1
  let next ← engine v2
  let p : Page := (some true,none)
  return !migrates v1 v2 unchanged.code &&
    invoke next.code p (.read false) == some (some (.found none),p))

def session : Option Bool := do
  let a ← engine v1
  let b ← engine v2
  let m ← adapter v1 v2
  let old := Handle.mk start.lease a
  let (some .written,d1) ← (runRequest old start (.put false true true)).toOption | none
  let (none,failed) ← (runRequest old d1 (.put true true false)).toOption | none
  if failed != d1 then return false
  let (some .written,d2) ← (runRequest old failed (.put true true true)).toOption | none
  if err (switchTo old d2 m b true) != some .interrupted then return false
  let (some (.found (some true)),stillOld) ← (runRequest old d2 (.read false)).toOption | none
  let (fresh,d4) ← (switchTo old stillOld m b).toOption
  if err (runRequest old d4 (.read false)) != some (.unavailable (.stale old.target)) then
    return false
  let (some (.found (some true)),d5) ← (runRequest fresh d4 (.read false)).toOption | none
  let (some (.found (some true)),d6) ← (runRequest fresh d5 (.read true)).toOption | none
  return d6 == d4 && d6.epoch == 9 && d6.held == [97] && d6.format == v2 &&
    d6.bytes != d2.bytes && d6.bytes == move v1 v2 d2.bytes

#guard yes session
#guard yes (do
  let a ← engine v1
  let h := Handle.mk start.lease a
  let r := Request.read true
  return err (runRequest h {start with held := [42,97]} r) == some (.unavailable (.busy start.lease)) &&
    err (runRequest h {start with id := 10} r) == some (.unavailable (.foreignWorld start.lease)) &&
    err (runRequest h {start with format := v2} r) == some .format &&
    err (runRequest h {start with location := 11} r) == some (.unavailable (.stale start.lease)))
end Yuta.K96.Tests

namespace Yuta.K96.Tests
open K92 K93

-- The same gate observes the K9.3 substituted program, the K9.5
-- application backend and the trimmed environment backend.
def compare (c : Client) (s : Selection) (accept : Val → Bool) : Check Bool := do
  let p ← K95.resolveClient packages c s
  let closed ← kernel (run 160 [] (← K95.emitClosed p))
  let applied ← kernel (run 160 [] (← K95.emitApplied p))
  let im ← K95.Preflight.emit p 160
  let (live : Val) ← kernel (K95.evaluate im)
  return accept closed && accept applied && accept live

#guard layouts.all fun l => (compare storeClient (selectLayout l) (checks l)).toOption == some true
#guard layouts.all fun a => layouts.all fun b =>
  (compare migrationClient (transition a b) (migrates a b)).toOption == some true

-- Even after migrating back to the same format the initial authority
-- is no longer current. The original pure closure still works in isolation.
#guard yes (do
  let a ← engine v1
  let b ← engine v2
  let m ← adapter v1 v2
  let n ← adapter v2 v1
  let old := Handle.mk start.lease a
  let (h,d) ← (switchTo old start m b).toOption
  let (current,back) ← (switchTo h d n a).toOption
  return back.bytes == start.bytes && back.epoch == start.epoch+2 &&
    (invoke a.code start.bytes (.read false)).isSome &&
    err (runRequest old back (.read false)) == some (.unavailable (.stale old.target)) &&
    ok (runRequest current back (.read false)))
end Yuta.K96.Tests

namespace Yuta.K96.Tests
open K92
-- A handle stores the reusable operation, never a pre-acquired page.
-- Supplying the page creates the one-shot continuation for the command.
def pureFunction : Val → Bool
  | .closure _ [] => true
  | _ => false
def captures (l : Layout) : Option Bool := do
  let e ← engine l
  let .closure _ ops := e.code | none
  let .closure _ (page::rest) ←
    (run 160 [e.code,encodeState start.bytes] (.app (.v 0) (.v 1))).toOption | none
  return ops.length == 3 && ops.all pureFunction &&
    decodeState page == some start.bytes && rest.length == 3 && rest.all pureFunction
#guard layouts.all fun l => yes (captures l)
end Yuta.K96.Tests
