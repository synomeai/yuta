import K93
namespace Yuta.K93.Tests
open K92 K92.Examples K93.Examples

def reason (x : Check α) : Option Problem :=
  match x with | .ok _ => none | .error e => some e
def outputsTrue (x : Check Val) := match x with | .ok (.tag 1 []) => true | _ => false
def ok (x : Check α) := (reason x).isNone

-- Independent checking precedes selection. A missing dependency cannot
-- accidentally resolve to a different declaration occupying its slot.
#guard ok (build [(10,shared),(12,writer)])
#guard ok (build [(11,noise),(10,shared),(13,reader)])
#guard reason (build [(11,noise),(12,writer)]) == some (.unknownType ⟨10,0⟩)
#guard reason (build [(10,shared),(10,noise)]) == some (.duplicate 10)
#guard reason (build [(10,noise),(12,writer)]) == some (.changed ⟨10,0⟩)
#guard outputsTrue (K93.execute base client original proofs)
#guard outputsTrue (K93.execute shuffled client original proofs)
#guard outputsTrue (K93.execute base client [⟨12,2⟩,⟨13,0⟩] proofs)
#guard reason (assemble base client [⟨12,1⟩,⟨13,0⟩] proofs) == some (.law 0)
#guard outputsTrue (K93.execute base client changed proofs)
#guard ok (assemble base formatClient original (proofs ++ [evidence true]))
#guard reason (assemble base formatClient changed (proofs ++ [evidence true])) == some (.law 2)
#guard reason (assemble base client original []) == some .arity
#guard reason (assemble base client original proofs.reverse) == some (.law 0)
#guard reason (assemble base client [⟨12,0⟩,⟨13,42⟩] proofs) == some (.unknown ⟨13,42⟩)

-- Distinct nominal types have identical representation and both were
-- number zero before linking. Only imports of the actual origin can mix.
#guard outputsTrue (K93.execute instances (user 22) [⟨22,0⟩,⟨22,1⟩] [])
#guard outputsTrue (K93.execute instances (user 22) [⟨22,0⟩,⟨24,0⟩] [])
#guard reason (assemble instances (user 22) [⟨22,0⟩,⟨23,1⟩] []) == some (.kernel .mismatch)
#guard outputsTrue (K93.execute instances (user 23) [⟨23,0⟩,⟨23,1⟩] [])
def forged : Client := {imports := [pin 22], ports := [], body := bit true, result := B}
#guard reason (assemble instances forged [] []) == some (.kernel .scope)
#guard reason (assemble instances {forged with imports := [⟨⟨22,0⟩,boolF⟩]} [] []) ==
  some (.changed ⟨22,0⟩)
#guard reason (assemble instances {forged with ports := [⟨.reuse,B⟩],body := .v 0}
  [⟨22,0⟩] []) == some (.kernel .capture)
#guard reason (assemble instances {forged with ports := [⟨.linear,B⟩], body := .elim 0 false (.v 0) B [.v 0,.v 0]} [⟨22,0⟩] []) == some (.kernel .branch)
def pairClient : Client := {
  imports := [pin 22], ports := [⟨.linear,B⟩,⟨.linear,B⟩],
  result := .sigma .linear .linear B B,
  body := .pack (.sigma .linear .linear B B) (.v 1) (.v 0) }
#guard reason (assemble instances pairClient [⟨22,0⟩,⟨22,0⟩] []) == some (.conflict ⟨22,0⟩)

def hidden : Package := {families := [⟨.localOnly,flag⟩]}
#guard reason (build [(10,hidden),(12,writer)]) == some .privateRef
#guard reason (build [(10,{hidden with exports := [⟨B,bit true⟩]})]) == some .privateRef
#guard reason (build [(10,{hidden with families := hidden.families ++
  [⟨.transparent,{ctors := [{fields := [(.linear,B)]}]}⟩]})]) == some .privateRef
#guard reason (build [(10,shared),(12,{exports := [⟨B,bit true⟩]})]) == some (.unresolved 0)
end Yuta.K93.Tests

namespace Yuta.K93.Tests
open K92 K92.Examples K93.Examples
#guard ok (standalone client)
#guard ok (standalone formatClient)
#guard ok (standalone (user 22))
#guard !ok (standalone forged)

-- Relocate a public family with a dependency. Swapping the dependency
-- for a structurally identical but unrelated type changes its identity.
def wrap (j : Nat) : Family :=
  ⟨.transparent,{ctors := [{fields := [(.linear,boolAt j)]}]}⟩
def wrapPackage : Package := {
  imports := [bPin], families := [wrap 0],
  exports := [⟨.fam 1 [] [],.mk 1 0 [] [bit true]⟩] }
def another : Package := { families := [boolF] }
def scope : Assembly := [(11,noise),(10,shared),(14,another),(15,wrapPackage)]
def unwrap (k : Nat) : Client := {
  imports := [nPin,⟨⟨k,0⟩,boolF⟩,⟨⟨15,0⟩,wrap 1⟩],
  ports := [⟨.linear,boolAt 2⟩], result := boolAt 1,
  body := .elim 2 false (.v 0) (boolAt 1) [.v 0] }
#guard ok (standalone (unwrap 14))
#guard outputsTrue (K93.execute scope (unwrap 10) [⟨15,0⟩] [])
#guard reason (assemble scope (unwrap 14) [⟨15,0⟩] []) == some (.changed ⟨15,0⟩)

-- The same type may have two local aliases.
def aliases : Client := {imports := [bPin,bPin],ports := [],body := bit true,result := boolAt 1}
#guard ok (standalone aliases)
#guard reason (standalone {aliases with imports := [bPin,⟨bPin.key,nPin.expected⟩]}) ==
  some (.changed bPin.key)
#guard outputsTrue (K93.execute base aliases [] [])
#guard reason (assemble scope {aliases with imports := [bPin,⟨⟨14,0⟩,boolF⟩]} [] []) ==
  some (.kernel .mismatch)
-- One linear slot cannot be duplicated by closing the term first.
def dup : Client := {pairClient with
  ports := [⟨.linear,B⟩],
  body := .pack pairClient.result (.v 0) (.v 0)}
#guard reason (standalone dup) == some (.kernel .usage)
#guard reason (assemble instances dup [⟨22,0⟩] []) == some (.kernel .usage)

def w : World := ⟨7,fun _ => some 2,[]⟩
def ticket : Lease := ⟨7,42,2⟩
def grants (a b : Lease) : Grants := fun k =>
  if k.origin == 12 then some [a] else if k.origin == 13 then some [b] else none
def failure (x : Except Failure α) := match x with | .ok _ => none | .error e => some e
def go (g : Grants) (s := w) := launch base client original proofs s g
def other := {ticket with location := 17}
#guard failure (go (grants ticket ticket)) == some (.busy ticket)
#guard failure (go (fun _ => none)) == some (.undeclared ⟨12,0⟩)
#guard failure (go (grants ticket other) {w with id := 8}) == some (.foreignWorld ticket)
#guard failure (go (grants ticket other) {w with current := fun _ => some 3}) == some (.stale ticket)
#guard (match go (grants ticket other) with
  | .ok (s,.tag 1 []) => s.held == [17,42] && failure (go (grants ticket other) s) == some (.busy ticket)
  | _ => false)
end Yuta.K93.Tests

namespace Yuta.K93.Tests
open K92 K92.Examples K93.Examples
#guard ok (exchange base upgrade client old replacement)
#guard reason (exchange base [(12,writer)] client old old) == some (.duplicate 12)
#guard reason (exchange base upgrade durable installed keepBytes) == some (.law 2)
#guard ok (exchange base upgrade durable installed migrate)
#guard outputsTrue (K93.execute (base ++ upgrade) durable migrate.binding migrate.proofs)
-- Transport an existing dependent K92 program including split, fold,
-- parameterized Id and nested branch binders into a nonzero prefix.
def library : Package := {families := ds.map (fun d => ⟨.transparent,d⟩)}
def pins := library.families.mapIdx fun j x => Pin.mk ⟨43,j⟩ x
def imported : Client := {
  imports := pins,ports := [],result := B,
  body := .split (.pack (.sigma .linear .linear N B) (len items) (toggle 3))
    B (T.elim 1 true (.v 1) (.pi .once .linear B B)
      [.lam .once .linear B (.v 0),.lam .once .linear B (.app (.v 1) (.v 0))] |>.app (.v 0)),
  laws := [eqB (wpFlip 3 false false) (bit true)] }
#guard ok (standalone imported)
#guard outputsTrue (K93.execute [(11,noise),(43,library)] imported [] [reflB (bit true)])
end Yuta.K93.Tests
