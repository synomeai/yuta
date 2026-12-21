import Tests.Phases
import K10.Zero.Visibility
namespace Yuta.K10.Z.Tests
open Self.Tests Phases.Tests

-- Migration is explicit and confined to these fixtures. The parser defaults
-- to neither role, and the checker does not guess from the domain.
def migrate (s : String) := s.replace " ghost " " index "
def base := load (migrate (a ++ b ++ c ++ d))
def ds := base.toOption.getD []
#guard ds.length == 33
#guard ((load (a ++ b ++ c ++ d)).toOption.getD []).length == 33

def mixedSrc := include_str "../Examples/Zero/Mixed.yuta"
def mixedDefs := (load mixedSrc ds).toOption.getD []
#guard mixedDefs.length == 35
def call (ctx : Defs) (label : String) (args : List K7.Code) : Option K7.Value := do
  let t ← ctx.lookup label
  let code ← executable t
  K7.run 256 [.atom 73] (args.foldl K7.Code.app code)

def mixedRun : Bool :=
  match call mixedDefs "mixed" [.var 0] with
  | some (.pair none (some (.pair none (some (.pair (some (.atom 73)) none))))) => true
  | _ => false
#guard mixedRun
def relayRun : Bool :=
  match call mixedDefs "relay" [.pack none (some (.var 0))] with
  | some (.pair none (some (.atom 73))) => true
  | _ => false
#guard relayRun

def clients : Except String Defs := do
  let g ← load (migrate (constantSrc ++ liftedSrc)) ds .formation
  load (migrate (indirect ++ client ++ transportSrc)) g
def runClient : Bool :=
  match call (clients.toOption.getD []) "client" [.var 0] with
  | some (.atom 73) => true
  | _ => false
#guard runClient

def fails (src reason : String) (ctx : Defs := ds) : Bool :=
  match load src ctx with
  | .ok _ => false
  | .error msg => msg == reason

#guard (negative.map fun src => match load src ds with
    | .ok _ => "accepted"
    | .error reason => reason) ==
  ["falseLaw: signature","reuseToken: contract","copy: usage","leak: usage",
   "forge: usage","discard: usage","lie: typing","unjustified: typing"]
#guard fails (migrate mentionOnly) "missing: usage"
#guard fails (migrate captured) "bad: usage"
#guard fails (migrate boxSrc) "box: usage"
#guard fails (migrate sharedEvidence) "shared: usage"
#guard (load sharedEvidence ds).toOption.isSome
#guard fails (migrate constantSrc) "constant: usage"
#guard fails (migrate liftedSrc) "lifted: usage"

def stable : Bool := Id.run do
  let .ok g := load (abstractSrc ++ specialize) ds | return false
  let some t := g.lookup "concrete" | return false
  let some (ty,_) := check t | return false
  let some (ty',_) := check (norm t) | return false
  return decide (norm ty = norm ty')
#guard stable

#guard fails "Impl { fn escape : pi many index A:U0. pi once index x:A. A =
  lam many index A:U0. lam once index x:A. x; }" "escape: usage"
#guard fails "Impl { fn forgeIndex : pi many index A:U0. pi once index x:A.
  pi once linear y:A. Lease(A,A) =
  lam many index A:U0. lam once index x:A. lam once linear y:A. pack(Lease(A,A),y,x); }"
  "forgeIndex: usage"
#guard fails "Impl { fn openIndex : pi many index A:U0. pi once linear p:sig index linear i:A. A.
    Parts(A,A) =
  lam many index A:U0. lam once linear p:sig index linear i:A. A.
    split(p,Parts(A,A),i,y,pack(Parts(A,A),i,y)); }" "openIndex: usage"
#guard fails "Impl { fn pretend : pi many index A:U0. pi once ghost f:Op(A). pi once linear y:A. A =
  lam many index A:U0. lam once index f:Op(A). lam once linear y:A. y; }" "pretend: signature"

-- Client checked first, with no implementation in scope. The value is passed
-- once for indexing and once for transfer. Only the latter reaches the host.
def clientOnly := "Impl { fn use : pi many index A:U0.
    pi once linear provider:pi once index i:A. pi once linear y:A. A.
    pi once linear x:A. A =
  lam many index A:U0.
    lam once linear provider:pi once index i:A. pi once linear y:A. A.
    lam once linear x:A. provider(x,x); }"
def oldProvider := "Impl { fn old : pi many index A:U0.
    pi once index i:A. pi once linear y:A. A =
  lam many index A:U0. lam once index i:A. lam once linear y:A. y; }"
def newProvider := "Impl { fn newer : pi many index A:U0.
    pi once index i:A. pi once linear y:A. A =
  lam many index A:U0. lam once index i:A. lam once linear y:A.
    split(pack(sig index linear j:A. A,i,y),A,j,z,z); }"
def link (label : String) := "Impl { fn linked : pi many index A:U0. pi once linear x:A. A =
  lam many index A:U0. lam once linear x:A. use(A," ++ label ++ "(A),x); }"
def replaceProvider (src label : String) : Bool := Id.run do
  let .ok g := load clientOnly | return false
  let .ok p := load src | return false
  let .ok ctx := load (link label) (g ++ p) | return false
  let some (.atom 73) := call ctx "linked" [.var 0] | return false
  let some t := ctx.lookup "linked" | return false
  let some (.atom 73) := call [("normal",norm t)] "normal" [.var 0] | return false
  return true
#guard replaceProvider oldProvider "old"
#guard replaceProvider newProvider "newer"
-- To isolate the mode mismatch, fix the index domain to the same Op(A) on both sides.
def incompatible : Bool := Id.run do
  let g := "Impl { fn useOp : pi many index A:U0.
      pi once linear f:pi once index i:Op(A). pi once linear y:A. A.
      pi once linear x:A. A =
    lam many index A:U0. lam once linear f:pi once index i:Op(A). pi once linear y:A. A.
      lam once linear x:A. f(lam many linear z:A. z,x); }"
  let .ok ctx := load (g ++ (oldProvider.replace "index i:A" "ghost i:Op(A)")) ds
    | return false
  return fails ((link "old").replace "use(" "useOp(") "linked: typing" ctx
#guard incompatible
#guard fails "Impl { fn fakeSigma : pi many index A:U0. pi once linear p:sig index linear i:Op(A). A.
    sig ghost linear i:Op(A). A =
  lam many index A:U0. lam once linear p:sig index linear i:Op(A). A. p; }" "fakeSigma: signature"

-- Giving a type-only definition a runtime name cannot launder it into code.
def noExport : Bool := Id.run do
  let .ok g := load (migrate constantSrc) ds .formation | return false
  return fails "Impl { fn alias : pi many index A:U0. Response(A) = constant; }" "alias: usage" g
#guard noExport
end Yuta.K10.Z.Tests
