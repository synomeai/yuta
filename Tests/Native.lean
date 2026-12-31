import Yuta.Surface.Emission
import Yuta.Surface.ShortCircuit

namespace Surface.Machine.Native
open Yuta.Term
open Emission
open Emission.Closure (Fn Layer)

-- A value environment is indexed by slots. Physical execution resolves
-- those slots to pointers instead. Keep constant layers outside the callback
-- so revisiting a body never allocates its layer again.
@[noinline] def fixed (l : Closure.Layer Closure.Fn) : Closure.Fn := .mk fun _ => l

def values : Ops Closure.Fn where
  empty := fixed (.ret none)
  var i := fixed (.ret (some i))
  fn b := fixed (.close [] b)
  beta b x := fixed (.call (fixed (.close [] b)) x)
  call f x := fixed (.call f x)
  pair l r x y := fixed (.pair l r x y)
  split x b := fixed (.split x b)
  node k i xs := fixed (.node k i xs)
  elim rs bs x := fixed (.elim rs bs x)

abbrev V := WithBody Fn
abbrev G := List V

-- Opening a value closure gives a cached layer with symbolic slots.
@[inline] def openBody (f : Fn) := f.apply []

def ignores : V → Bool
  | .fn _ f => match openBody f with
    | .ret (some 0) => false
    | .ret _ | .node _ _ [] => true
    | _ => false
  | _ => false

mutual
def eval : Nat → G → Layer Fn → E V
  | 0,_,_ => throw tooDeep
  | n+1,g,l =>
    let go := fun env f => eval n env (openBody f)
    match l with
    | .ret none => pure .absent
    | .ret (some i) => pure (lookupSlot g .absent i)
    | .close _ b => pure (.fn g b)
    | .node k i xs => do return .node k i (← xs.mapM (go g))
    | .pair l r x y => Eval.binary (go g) (fun a b => pure (.pair l r a b)) x y
    | .call f x =>
      -- Open the operator once. A visible lambda needs no temporary value.
      match openBody f with
      | .close _ body => do
        let a ← go g x
        go (a::g) body
      | op => do
        let u ← eval n g op
        let a ← go g x
        enter go u a
    | .split x b => Eval.split go g x b unpack
    | .elim rs bs x => go g x >>= dispatch n g rs bs

def dispatch : Nat → G → Yuta.Metatheory.Routes → List Fn → V → E V
  | 0,_,_,_,_ => throw tooDeep
  | n+1,g,rs,bs,.node _ i xs =>
    let go := fun env f => eval n env (openBody f)
    Eval.select rs bs i (fun _ => pure .absent) fun bits b =>
      Eval.applyArm (go g)
        (ShortCircuit.feedWith ignores (enter go) (dispatch n g rs bs)) b xs bits
  | _+1,_,_,_,_ => pure .absent
end

@[inline] def run (n : Nat) (g : G) (f : Fn) := eval n g (openBody f)

end Surface.Machine.Native
