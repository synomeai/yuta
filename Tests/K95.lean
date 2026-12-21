import K95

namespace Yuta.K95.Tests
open K92 K92.Examples K93 K93.Examples Contract Boundary Cases

def ok (x : Except ε α) := match x with | .ok _ => true | _ => false
def err (x : Except ε α) := match x with | .error e => some e | _ => none
def yes (x : Except ε Bool) := match x with | .ok true => true | _ => false
def tested (c : Client) (s : Selection) := yes (compareThree base c s)
#guard tested client old
#guard tested client ⟨changed,proofs⟩
#guard !tested client ⟨[⟨12,1⟩,⟨13,0⟩],proofs⟩
#guard err (resolveClient base client ⟨changed,proofs.reverse⟩) == some (.law 0)
#guard [41,42,43].all fun i => [pipeline,clientOf true,clientOf false].all fun c =>
  yes (compareThree providers c (pick i))
#guard yes (compareThree ((11,noise)::providers) pipeline (pick 43))
#guard yes (compareThree three mixed slots)
#guard yes (compareThree (single B (.u 0)) (unused .ghostReuse) choice)
#guard yes (compareThree (base ++ upgrade) durable migrate)
#guard err (audit (base ++ upgrade) durable keepBytes) == some (.law 2)
#guard yes (compareThree instances (user 22) ⟨[⟨22,0⟩,⟨24,0⟩],[]⟩)
#guard !ok (audit instances (user 22) ⟨[⟨22,0⟩,⟨23,0⟩],[]⟩)

-- Type-only is well typed but not executable. A live unused port can
-- force it before the body. Inlining eliminates the unused port entirely.
def forced : Check Bool := do
  let a ← resolveClient (single B (.u 0)) (unused .reuse) choice
  let x ← kernel (run 160 [] (← emitClosed a))
  let y := run 160 [] (← emitApplied a)
  let z := evaluate (← emitOpen a)
  return tagged true x && err y == some .erased && err z == some .erased
#guard yes forced

def capture : Check Bool := do
  let before ← audit base saved ⟨[⟨12,0⟩],[]⟩
  let after ← audit base saved ⟨[⟨12,1⟩],[]⟩
  let f ← kernel (evaluate before)
  let g ← kernel (evaluate after)
  return before.body == after.body && tagged false (← kernel (call g true)) &&
    tagged true (← kernel (call f true))
#guard yes capture

def alias : Check Bool := do
  let s : Selection := ⟨[⟨12,1⟩,⟨12,1⟩],proofs⟩
  let x ← audit base client s
  let f ← kernel (install 160 x.slots)
  return f.values.length == 2 && f.loaded.length == 1 && tagged true (← kernel (evaluate x))
#guard yes alias
#guard err (audit twins two ⟨[⟨22,0⟩,⟨22,0⟩],[]⟩) == some (.conflict ⟨22,0⟩)

-- Re-enter real eliminators and a captured provider through a fold.
def natPin : Pin := ⟨⟨11,0⟩,⟨.transparent,number⟩⟩
def folded (n : Nat) : Client := {
  imports := [bPin,natPin], ports := [⟨.reuse,arrow B⟩], result := B,
  body := .elim 1 true (num n) B [bit false,.app (.v 2) (.v 0)] }
#guard (List.range 10).all fun n => tested (folded n) ⟨[⟨12,1⟩],[]⟩
#guard (List.range 10).all fun n => yes (compareThree (single (factory 5) (arrow B))
  (repeatClient n) choice)

-- Explicitly sharing a type across two independently numbered imports.
#guard yes (compareThree sharedOpt optUser linkedOpt)
#guard err (resolveClient foreignOpt optUser ⟨[⟨51,0⟩,⟨54,0⟩],proofs⟩) ==
  some (.kernel .mismatch)
#guard ok (check pub (forgetExtra .reuse))
#guard err (check pub (forgetExtra .linear)) == some .usage
#guard yes (compareThree (single (upgradeBundle plain) spec) pipeline choice)
#guard !ok (audit (single (upgradeBundle stale) spec) pipeline choice)
#guard (trace (store true) (change.migrate true) [.read,.reject,.write false,.read]).1 ==
  [some true,none,some false,some false]
#guard (trace (store true) true [.read]).1 != (trace (store false) true [.read]).1

open Correlation
#guard err (check [flag] sameGuard) == some .usage
#guard ok (check [flag] factored)
#guard (List.range 8).all fun n =>
  let gs := (List.range n).map fun i => (i,i)
  enumerate n gs && localCheck gs
#guard !(enumerate 2 [(0,1)]) && !(localCheck [(0,1)])

def pureGrants : Grants := fun _ => some []
def deploy : Check Bool := do
  let x ← audit base client old
  let y ← audit base client ⟨changed,proofs⟩
  let checkWire := fun z => load base client old z world pureGrants
  let swapped := {x with slots := x.slots.reverse}
  return ok (checkWire x) && err (checkWire y) == some .altered &&
    err (checkWire swapped) == some .altered &&
    err (checkWire {x with body := .tag 1 []}) == some .altered &&
    err (checkWire {x with slots := []}) == some .altered &&
    !ok (load base client ⟨original,[]⟩ x world pureGrants) &&
    !ok (load base client old x world (fun _ => none))
#guard yes deploy

def leases : Check Bool := do
  let s : Selection := ⟨keys,[]⟩
  let x ← audit twins two s
  return ok (load twins two s x world separate) &&
    err (load twins two s x world overlap) == some (.resource (.busy same))
#guard yes leases
end Yuta.K95.Tests

namespace Yuta.K95.Tests
open K92 K92.Examples K93 K93.Examples K93.Contract K95.Cases K95.Graph

-- Both functions return identity. Only the environment version retains
-- the already returned linear input, even though its code cannot read it.
def retained : Client := {
  imports := [bPin],ports := [⟨.linear,B⟩],result := .sigma .linear .reuse B (arrow B),
  body := .pack (.sigma .linear .reuse B (arrow B)) (.v 0) (direct 0) }
def retention : Check Bool := do
  let a ← resolveClient (single (bit true) B) retained choice
  let x ← kernel (run 160 [] (← emitClosed a))
  let y ← kernel (evaluate (← emitOpen a))
  let .tag 0 [_,.closure _ []] := x | return false
  let .tag 0 [_,.closure _ [.tag 1 []]] := y | return false
  return true
#guard yes retention

def graphCheck (d : Nat) : Result Bool := do
  let x ← flat expand d 256
  let y ← flat nest d 256
  let z ← frames d 256
  return size x + 7 == 12*2^d && size y == 5+11*d && size z == 5+9*d &&
    (← test 256 x) && (← test 256 y) && (← test 256 z)
#guard (List.range 7).all fun d => yes (graphCheck d)

-- Code equality cannot distinguish the two different proof packages.
def proofImage : Check Bool := do
  let h := proveLaw (direct 0) (direct 0)
  let beta := T.app (.lam .once .linear (plug pub [B,direct 0,direct 0] lawTy) (.v 0)) h
  let alt := bundle B (direct 0) (direct 0) beta
  let x ← audit (single plain spec) Boundary.pipeline choice
  let y ← audit (single alt spec) Boundary.pipeline choice
  return plain != alt && x == y
#guard yes proofImage

-- Same application, only the live bit position changes. Never merge
-- reservations for a reusable function that needs an exclusive grant.
def repeated : Check Bool := do
  let s : Selection := ⟨[⟨12,1⟩,⟨12,1⟩],proofs⟩
  let x ← audit base client s
  return err (load base client s x Boundary.world Boundary.overlap) ==
    some (.resource (.busy Boundary.same))
#guard yes repeated
end Yuta.K95.Tests

namespace Yuta.K95.Tests
open K92 K92.Examples K95.BitTree
def leaves : List Tree := [.lit false,.lit true,.port 0,.port 1]
def trees : List Tree :=
  leaves.flatMap fun c => leaves.flatMap fun a => leaves.map fun b => .ite c a b

-- Cross-check the direct translation in the semantic lemma against judge.
def projected (x : Tree) : Result Bool := do
  let g : Context := [⟨.reuse,B,false⟩,⟨.reuse,B,false⟩]
  let o ← judge [flag] 32 g (syntaxOf x)
  let _ ← discharge g o.uses 2
  if o.ir != code x then return false
  for bs in [[false,false],[false,true],[true,false],[true,true]] do
    let q ← check [flag] (plug [flag] (bs.reverse.map bit) (syntaxOf x))
    if q.ir != code (fill bs x) then return false
  return true
#guard trees.length == 64 && trees.all fun t => yes (projected t)

-- The identical body can be specialized against either type declaration
-- order when references to the family and substitution are both moved.
def moved (x : T) := K93.relocate [some 1] x
def agrees (x : Tree) : Bool :=
  let t := syntaxOf x
  let xs := [bit true,bit false]
  match moved t, xs.mapM moved, moved (plug [flag] xs t) with
  | .ok y,.ok ys,.ok z => plug [number,flag] ys y == z
  | _,_,_ => false
#guard trees.all agrees
end Yuta.K95.Tests
