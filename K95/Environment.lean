import K94
import K93

namespace Yuta.K95
open K92 K93

-- Source order is oldest first. Erased slots retain their de Bruijn position.
structure SlotCode where
  key : Key
  code : Option IR
  deriving BEq

structure Image where
  slots : List SlotCode
  body : IR
  deriving BEq

structure Prepared where
  registry : Registry
  user : OpenClient
  keys : List Key
  terms : List T

-- Shared front end. Only the public obligations require instantiation here.
def resolveClient (ps : Assembly) (c : Client) (s : Selection) (n := 160) :
    Check Prepared := do
  let r ← build ps n
  let u ← prepare r c n
  let ts ← selectTerms r n [] s.binding u.ports
  verifyAll r u.names n 0 (u.laws.map (plug r.full ts)) s.proofs
  return ⟨r,u,s.binding,ts⟩

def context (u : OpenClient) : Context :=
  u.ports.reverse.map fun p => ⟨p.mode,p.ty,false⟩

def codeFor (r : Registry) (n : Nat) (k : Key) : Check IR := do
  let x ← choose r k
  return (← kernel (judge r.full n [] x.term)).ir

def emitSlots (r : Registry) (n : Nat) : List Key → List Port → Check (List SlotCode)
  | [],[] => .ok []
  | k::ks,p::ps => do
    let c ← (if K7.live p.mode then some <$> codeFor r n k else pure none)
    return ⟨k,c⟩ :: (← emitSlots r n ks ps)
  | _,_ => .error .arity

-- Experimental back end. It never substitutes into the client body.
def emitOpen (a : Prepared) (n := 160) : Check Image := do
  let g := context a.user
  let p ← kernel (judge a.registry.publicEnv n g a.user.body)
  let _ ← kernel (discharge g p.uses g.length)
  kernel (equal a.registry.publicEnv n p.ty a.user.result)
  if a.keys.length != g.length || a.terms.length != g.length then throw .arity
  let slots ← emitSlots a.registry n a.keys a.user.ports
  return ⟨slots,p.ir⟩

def emitClosed (a : Prepared) (n := 160) : Check IR := do
  let e := a.registry.full
  let p ← kernel (judge e n [] (plug e a.terms a.user.body))
  kernel (equal e n p.ty (plug e a.terms a.user.result))
  return p.ir

def applied (a : Prepared) : T :=
  let fn := a.user.ports.foldr (fun b t => T.lam .once b.mode b.ty t) a.user.body
  a.terms.foldl T.app fn

def emitApplied (a : Prepared) (n := 160) : Check IR := do
  let e := a.registry.full
  let p ← kernel (judge e n [] (applied a))
  kernel (equal e n p.ty (plug e a.terms a.user.result))
  return p.ir

structure Frame where
  values : List Val := []
  loaded : List (Key × Val) := []

-- Only checked slots can share a key. Repeated live selections must be
-- reusable (selectTerms); the table is private to one launch.
def installFrom (n : Nat) : List SlotCode → Frame → Result Frame
  | [],f => .ok f
  | ⟨_,none⟩::ss,f => installFrom n ss {f with values := .empty::f.values}
  | ⟨k,some code⟩::ss,f =>
    match f.loaded.lookup k with
    | some v => installFrom n ss {f with values := v::f.values}
    | none => do
      let v ← run n [] code
      installFrom n ss ⟨v::f.values,(k,v)::f.loaded⟩

def install (n : Nat) (slots : List SlotCode) : Result Frame := installFrom n slots {}

def evaluate (x : Image) (n := 160) : Result Val := do
  let env ← install n x.slots
  run n env.values x.body

-- Deployment authority supplies all expected inputs. Do not use fields of
-- the untrusted image to choose the specification, grants or providers.
def audit (ps : Assembly) (c : Client) (s : Selection) (n := 160) : Check Image := do
  let a ← resolveClient ps c s n
  let _ ← emitClosed a n
  emitOpen a n

inductive Reject where
  | check (why : Problem)
  | altered
  | resource (why : Failure)
  | runtime (why : Error)
  deriving BEq

def load (ps : Assembly) (c : Client) (s : Selection) (wire : Image)
    (w : World) (g : Grants) (n := 160) : Except Reject (World × Val) := do
  let expected ← (audit ps c s n).mapError Reject.check
  if wire != expected then throw .altered
  let w' ← (admit w g s.binding).mapError Reject.resource
  let v ← (evaluate expected n).mapError Reject.runtime
  return (w',v)

end Yuta.K95
