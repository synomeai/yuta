import YutaCore.UsageLaws

namespace YutaRun
open YutaCore

-- Absent fields retain a marker, never a proof. An erased function still
-- suspends its body until the application site is reached.
inductive Code where
  | slot (i : Nat)
  | lam (live : Bool) (body : Code)
  | app (f x : Code)
  | pair (a b : Code)
  | split (p body : Code)
  | absent
  deriving Repr, DecidableEq

def emit : {n : Nat} → Plan n → Option Code
  | _, .missing => none
  | _, .var i => some (.slot i.val)
  | _, .lam b p => return .lam b.live (← emit p)
  | _, .app b f x => do
    let fn ← emit f
    if b.live then return .app fn (← emit x)
    return .app fn .absent
  | _, .pack b c a d => do
    let l ← if b.live then emit a else some .absent
    let r ← if c.live then emit d else some .absent
    return .pair l r
  | _, .split _ _ p t => return .split (← emit p) (← emit t)

inductive Origin where
  | request | left | right | input (position : Nat)
  deriving DecidableEq, Repr

inductive Value where
  | atom (source : Origin) (byte : UInt8)
  | pair (a b : Value)
  | closure (live : Bool) (body : Code) (env : List Value)
  | absent

abbrev E := Except String

def eval : Nat → List Value → Code → E Value
  | 0, _, _ => .error "execution budget exhausted"
  | _+1, _, .absent => .ok .absent
  | _+1, env, .slot i => do
    let some v := env[i]? | throw "invalid slot"
    if let .absent := v then throw "read of erased slot"
    return v
  | _+1, env, .lam b t => .ok (.closure b t env)
  | k+1, env, .app f x => do
    let .closure live t cap ← eval k env f | throw "not callable"
    let a ← eval k env x
    match live,a with
    | true,.absent => throw "missing runtime argument"
    | false,.absent | true,_ => eval k (a::cap) t
    | false,_ => throw "unexpected runtime argument"
  | k+1, env, .pair x y => return .pair (← eval k env x) (← eval k env y)
  | k+1, env, .split p t => do
    let .pair x y ← eval k env p | throw "not a pair"
    eval k (y::x::env) t

end YutaRun
