import research.AdmissionBoundary
import research.ResourceConservation

namespace Yuta.Decision.Tests
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory

def reject {α : Type} (r : E α) (why : String) : E Unit := do
  match r with
  | .ok _ => throw s!"expected failure: {why}"
  | .error e => unless e.startsWith why do throw s!"expected {why}, got {e}"

-- Precisely one weakened gate per run. For a forged inference result
-- the producer claims the expected type and no usage.
inductive Skip where
  | formation | inference | comparison | budget | auditClosure | none
  deriving BEq

def weak (skip : Skip) (d : Env) (g : Ctx) (a t : Expr) : E Unit := do
  unless skip == .formation do
    Request.form ⟨g,a⟩ d (skip != .auditClosure)
  let info ← if skip == .inference then pure (Info.mk a zero) else infer d limit true g t
  unless skip == .comparison do same info.ty a
  unless skip == .budget do
    let frame := resources d g
    if _ : ∀ j : Fin frame.length, YutaUsage.Fits (frame.get j).mode (info.use j.val)
      then pure () else throw "binder usage"

def distinguish (skip : Skip) (d : Env) (g : Ctx) (a t : Expr) (reason : String) : E Unit := do
  weak skip d g a t
  reject (weak .none d g a t) reason
  reject (verify 512 d g [a] [t]) reason

def trial : E Unit := do
  let bit := fam "B" []
  let z := intro "B" 0 []
  let o := intro "B" 1 []
  let d ← declareData {} "B" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
  let b : Binder := ⟨lin,bit⟩
  -- The redex throws its argument away. Its normal form is B, but
  -- the function expects a bit and was applied to a universe.
  let badType := app (lam .many .index bit bit) (.univ 0)
  same badType bit
  distinguish .formation d [] badType z "type mismatch"
  distinguish .inference d [] bit (.var 5) "unbound index"
  distinguish .comparison d [] bit (.univ 0) "type mismatch"
  distinguish .budget d [b] bit z "binder usage"
  let ext := {d with globals := [⟨"unproved",b,.external⟩]}
  distinguish .auditClosure ext [] bit (.global "unproved") "unresolved input"
  let x := var 0
  let y := var 1
  -- A producer's shorter list passes on its own; the receiver demands two.
  discard <| checkBatch d [] [⟨bit,z⟩]
  reject (verify 512 d [] [bit,bit] [z]) "requirement count"
  reject (verify 512 d [] [bit] [z,o]) "requirement count"
  reject (verify 512 d [] [] []) "empty batch"
  discard <| verify 512 d [] [bit,.univ 1] [z,.univ 0]
  reject (verify 512 d [] [bit,.univ 1] [.univ 0,z]) "type mismatch"
  -- Local slots, global slots and erased slots must all be charged.
  discard <| verify 512 d [b] [bit] [x]
  reject (verify 512 d [b] [bit,bit] [x,x]) "binder usage"
  let closed := {d with globals := [⟨"token",b,.definition z⟩]}
  let tok := Expr.global "token"
  discard <| verify 512 closed [] [bit] [tok]
  reject (verify 512 closed [] [bit,bit] [tok,tok]) "binder usage"
  reject (verify 512 d [⟨.pass .erased,bit⟩] [bit] [x]) "binder usage"
  let .unknown _ := classify (verify 0 d [] [bit] [z]) | throw "exhaustion is not rejection"
  discard <| verify 512 d [] [bit] [z]
  -- Independent oracle: in two linear slots, exactly the two permutations work.
  let mut hits := 0
  for a in [x,y,z,o] do
    for c in [x,y,z,o] do
      let expected := (a == x && c == y) || (a == y && c == x)
      let ok := (verify 512 d [b,b] [bit,bit] [a,c]).isOk
      unless ok == expected do throw "resource mismatch"
      if ok then hits := hits + 1
  unless hits == 2 do throw "wrong permutation count"

#eval show IO Unit from do
  IO.ofExcept trial
  IO.println "M1-K1: weakened checks, coverage, order, resources, fuel and 16 pairs passed"
end Yuta.Decision.Tests
