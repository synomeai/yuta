import research.LinearLink
import Tests.K4Reuse
import Tests.Composition

namespace Yuta.K2.Tests.LinearLink
open Mixed Conv Resources Research.LinearLink

-- Each component alone uses one slot. The aggregate f (g x) distinguishes
-- two slots from two names for the same slot.
def one (b : Mode) := Ctx.bind .nil b onceTy
def two (b : Mode) := Ctx.bind (one b) b (wk onceTy)
def pair : Term 2 := .lam .once .linear (.univ 0)
  (.app (.var 2) (.app (.var 1) (.var 0)))
def aliasBoth : Ren 2 1 := fun _ => 0
def duplicate := ren aliasBoth pair
#guard (Conv.compile 8 (one .linear) (.var 0)).isSome
#guard (Conv.compile 8 (two .linear) pair).isSome
#guard (Conv.infer 8 (one .linear) duplicate).isSome
#guard (Conv.check 8 (one .linear) duplicate).isNone
#guard (Conv.check 8 (two .linear) (.var 0)).isNone

-- The same law can be passed into an erased position. The compiled client
-- cannot distinguish one from two erased captures; the resource check can.
def sink : Term 0 := .pi .once .erased onceTy (wk onceTy)
def hide (a : Term n) (ty : Term n) : Term n :=
  .lam .once .linear ty (.app (.var 0) (wk a))
def hiddenPair := hide pair (wk (wk sink))
def hiddenOne := hide (.var 0) (wk sink)
#guard Conv.compile 8 (two .erased) hiddenPair == some rid
#guard Conv.compile 8 (one .erased) hiddenOne == some rid
#guard (Conv.infer 8 (one .erased) (ren aliasBoth hiddenPair)).isSome
#guard (Conv.check 8 (one .erased) (ren aliasBoth hiddenPair)).isNone

-- Returning a reusable result does not make the obtaining expression reusable.
#guard (Conv.compile 8 Reuse.ctx Reuse.get).isSome
#guard (Conv.infer 8 Reuse.ctx Reuse.getTwice).isSome
#guard (Conv.check 8 Reuse.ctx Reuse.getTwice).isNone

-- Capture through a closure, including when supplied to an erased argument.
def capture (k : Calls) : Term 1 :=
  .lam k .linear (.univ 0) (.app (.var 1) (.var 0))
#guard (Conv.compile 8 (one .linear) (capture .once)).isSome
#guard (Conv.infer 8 (one .linear) (capture .many)).isSome
#guard (Conv.check 8 (one .linear) (capture .many)).isNone
def sinkMany : Term 0 := .pi .once .erased Reuse.manyTy (wk onceTy)
def hiddenMany := hide (capture .many) (wk sinkMany)
#guard (Conv.infer 8 (one .erased) hiddenMany).isSome
#guard (Conv.check 8 (one .erased) hiddenMany).isNone

-- Aggregation after independently successful checks, including a lost slot.
#guard !(checkBounds (modes (two .linear)) (modes (one .linear)) (matrix aliasBoth))
#guard !(checkBounds (modes (two .erased)) (modes (one .erased)) (matrix aliasBoth))
#guard !(checkBounds (modes (one .linear)) (modes (two .linear)) (matrix (fun _ => 0)))
#guard checkBounds (modes (two .linear)) (modes (two .linear)) (matrix id)

-- Keep the same passing K4.6d assignment. Derive the local budget from
-- the actual K2 client; only the allocation of resource slots changes.
def trial (b : Mode) (target : Ctx n) (ρ : Ren 2 n) : Option Bool := do
  let term := if b = .erased then hiddenPair else pair
  let (d,_) ← Conv.scan 8 (two b) term
  return combineChecks Composition.env Composition.repeated Composition.singleProof
    (fun _ => 0) target (matrix ρ) d
#guard trial .linear (two .linear) id == some true
#guard trial .linear (two .linear) Composition.swap == some true
#guard trial .linear (one .linear) aliasBoth == some false
#guard trial .erased (two .erased) id == some true
#guard trial .erased (one .erased) aliasBoth == some false

end Yuta.K2.Tests.LinearLink
