import K95
namespace Yuta.K95.NextTests
open K92 K92.Examples K93 K93.Examples Contract Boundary Cases

def ok (x : Except ε α) := match x with | .ok _ => true | _ => false
def err (x : Except ε α) := match x with | .error e => some e | _ => none
def yes (x : Except ε Bool) := match x with | .ok true => true | _ => false
def noGrants : Grants := fun _ => some []
def tryRun (ps : Assembly) (c : Client) (s : Selection) :=
  (Preflight.launch ps c s world noGrants).map Prod.snd

-- Even if no grants are declared, blame the live type first.
#guard err (Preflight.launch (single B (.u 0)) (unused .reuse) choice world (fun _ => none)) ==
  some (.port ⟨20,0⟩ .erased)
#guard ok (tryRun (single B (.u 0)) (unused .ghostReuse) choice)
#guard err (Preflight.clean 0 (.tag 0 [])) == some .budget
#guard ok (Preflight.clean 4 (.tag 0 [.hole]))
#guard err (Preflight.clean 4 .hole) == some .erased

-- A lambda value can be initialized even when calling it will execute a type.
def latent := T.lam .many .reuse B B
def latentTy := T.pi .many .reuse B (.u 0)
def keepFn : Client := {
  imports := [bPin], ports := [⟨.reuse,latentTy⟩],body := .v 0,result := latentTy }
#guard ok (K93.execute (single latent latentTy) keepFn choice.binding [])
#guard err (tryRun (single latent latentTy) keepFn choice) == some (.port ⟨20,0⟩ .erased)
-- The conservative check may reject dead code that never evaluates.
def dead : Client := {
  imports := [bPin],ports := [],result := B,
  body := .elim 0 false (bit false) B
    [bit true,.app (.lam .once .reuse (.u 0) (bit false)) B] }
#guard ok (K93.execute base dead [] [])
#guard err (tryRun base dead ⟨[],[]⟩) == some (.client .erased)
#guard err (Preflight.launch twins two ⟨keys,[]⟩ world overlap) == some (.resource (.busy same))
#guard err (tryRun base client ⟨changed,proofs.reverse⟩) == some (.link (.law 0))

def keepId : Client := {
  imports := [bPin],ports := [⟨.linear,B⟩],result := .sigma .linear .reuse B (arrow B),
  body := .pack (.sigma .linear .reuse B (arrow B)) (.v 0) (direct 0) }
#guard (match tryRun (single (bit true) B) keepId choice with
  | .ok (.tag 0 [.tag 1 [],.closure _ []]) => true | _ => false)
-- One slot is needed, one is returned, and one is erased.
def sparse : Client := {
  mixed with
  ports := [⟨.reuse,B⟩,⟨.ghostReuse,.u 0⟩,⟨.linear,B⟩],
  result := .sigma .linear .reuse B (.pi .many .reuse B B),
  body := .pack (.sigma .linear .reuse B (.pi .many .reuse B B))
    (.v 0) (.lam .many .reuse B (.v 3)) }
#guard (match tryRun three sparse slots with
  | .ok (.tag 0 [.tag 0 [],f@(.closure _ [.empty,.empty,.tag 1 []])]) =>
    match call f false with | .ok v => tagged true v | _ => false
  | _ => false)
-- Lower bound zero, upper bound one. A capture in just one branch must survive.
def conditional : Client := {saved with
  body :=
  .lam .many .linear B (.elim 0 false (.v 0) B [bit false,.app (.v 1) (bit true)])}
#guard (match tryRun base conditional ⟨[⟨12,0⟩],[]⟩ with
  | .ok f@(.closure _ [.closure _ []]) =>
    match call f true with | .ok v => tagged true v | _ => false
  | _ => false)
-- A linear input may be moved into a once-only closure, never into a reusable one.
def moveTo (k : K7.Calls) : Client := {
  imports := [bPin],ports := [⟨.linear,B⟩],result := .pi k .reuse B B,
  body := .lam k .reuse B (.v 1)}
#guard ok (tryRun (single (bit true) B) (moveTo .once) choice)
#guard err (tryRun (single (bit true) B) (moveTo .many) choice) == some (.link (.kernel .capture))

def twiceTerm := T.lam .many .reuse (arrow B)
  (.lam .many .linear B (.app (.v 1) (.app (.v 1) (.v 0))))
def twiceClient (b : Bool) : Client := {saved with
  body := .app (.app twiceTerm (.v 0)) (bit b), result := B }
def bridge (b : Bool) : Check Bool := do
  let a ← resolveClient base (twiceClient b) ⟨[⟨12,0⟩],[]⟩
  let u ← Preflight.emit a 160
  let ref ← emitClosed a
  return u.body == .app (.app Sim.twiceOpen (.v 0)) (.tag b.toNat []) &&
    ref == .app (.app Sim.twiceClosed (.lam (.v 0))) (.tag b.toNat []) &&
    tagged b (← kernel (evaluate u))
#guard [true,false].all fun b => yes (bridge b)
-- Corrupt only the inner mask. Evaluation then loses the captured function.
#guard err (run 80 [] (.app (.app (.capture [] (.capture [] Sim.twiceBody))
    (.lam (.v 0))) (.tag 1 []))) == some .scope

def agrees (ps : Assembly) (c : Client) (s : Selection) : Bool :=
  match K93.execute ps c s.binding s.proofs, tryRun ps c s with
  | .ok x,.ok y => (observe x 160).isSome && observe x 160 == observe y 160
  | _,_ => false
#guard [41,42,43].all fun i => [pipeline,clientOf true,clientOf false].all fun c =>
  agrees providers c (pick i)
#guard agrees three mixed slots
#guard agrees sharedOpt optUser linkedOpt
#guard agrees (base ++ upgrade) durable migrate
#guard (List.range 20).all fun n =>
  agrees (single (factory 4) (arrow B)) (repeatClient n) choice
end Yuta.K95.NextTests

namespace Yuta.K95.NextTests
open K92 K92.Examples K93 K93.Examples Contract Boundary Cases

-- A logical-only field uses the imported bit, but the returned live
-- closure must not save it. The erasure happens inside the closure.
def ghostPair := T.sigma .linear .erased B B
def delayed : Client := {
  imports := [bPin],ports := [⟨.reuse,B⟩],
  result := .pi .many .linear B ghostPair,
  body := .lam .many .linear B (.pack ghostPair (.v 0) (.v 1))}
#guard (match tryRun (single (bit true) B) delayed choice with
  | .ok v@(.closure _ []) => match call v false with
    | .ok (.tag 0 [.tag 0 [],.empty]) => true
    | _ => false
  | _ => false)
-- A fold introduces a hidden child and a live induction hypothesis.
def repeatUnderLambda : Client := {
  imports := [bPin,nPin],ports := [⟨.reuse,arrow B⟩],
  result := .pi .many .linear N B,
  body := .lam .many .linear N (.elim 1 true (.v 0) B [bit false,.app (.v 3) (.v 0)]) }
def folded : Check Bool := do
  let im ← Preflight.emit (← resolveClient base repeatUnderLambda ⟨[⟨12,1⟩],[]⟩) 160
  let v ← kernel (evaluate im)
  for i in [:16] do
    let arg ← kernel (check [flag,number] (num i))
    let z ← kernel (run 160 [v] (.app (.v 0) arg.ir))
    if !tagged (i%2 == 1) z then return false
  return true
#guard yes folded

-- Same once-only reference is forbidden twice even if masks are enabled.
#guard err (tryRun twins two ⟨[⟨22,0⟩,⟨22,0⟩],[]⟩) == some (.link (.conflict ⟨22,0⟩))
-- Body changes are scoped to a new installation, never patched into old closures.
#guard (match tryRun base saved ⟨[⟨12,0⟩],[]⟩,tryRun base saved ⟨[⟨12,1⟩],[]⟩ with
  | .ok f,.ok g => match call g true,call f true with
    | .ok x,.ok y => tagged false x && tagged true y
    | _,_ => false
  | _,_ => false)
end Yuta.K95.NextTests
