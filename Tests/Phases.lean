import K10.PhaseBudget
import Tests.K106
import K10.Phases
namespace Yuta.K10.Phases.Tests
open Self.Tests K7 UseTree

def policies := [Policy.baseline,.callerOnly,.guarded,.fixed]
def allAccepted (p : Policy) := defs.all fun (_,t) => (inspect p t).isSome
#guard policies.all allAccepted

def negative := [falseLawSrc,reuseTokenSrc,copySrc,leakSrc,forgeSrc,discardSrc,lieSrc,unjustifiedSrc]
#guard policies.all fun p => negative.all fun s => !(checkSource p defs s)
#guard (policies.map fun p => checkSource p defs indirect) == [false,true,true,true]
#guard [constantSrc,liftedSrc].all fun s =>
  checkSource .fixed defs s true && !checkSource .fixed defs s
#guard !checkSource .fixed defs leakSrc true

-- Using the result of a ghost type argument as an erased field: the caller
-- hides the consumption, beta exposes it next to the live copy of c.
def boxSrc := "Impl { fn box : pi many ghost C:U0. pi once ghost X:U0.
    pi once linear c:C. sig erase linear h:U0. C =
  lam many ghost C:U0. lam once ghost X:U0. lam once linear c:C.
    pack(sig erase linear h:U0. C,X,c); }"
def smuggle := "Impl { fn smuggle : pi many ghost C:U0. pi many ghost R:Response(C).
    pi once linear c:C. sig erase linear h:U0. C =
  lam many ghost C:U0. lam many ghost R:Response(C). lam once linear c:C.
    box(C,R(c),c); }"

-- The domain of f is always shareable (many), but it becomes a family only
-- when the abstract result type A specializes to a universe.
def abstractSrc := "Impl { fn abst : pi many ghost A:U1. pi many ghost C:U0.
    pi once ghost f:pi many linear x:C. A. pi once linear c:C.
      sig erase linear h:pi many linear y:C. A. C =
  lam many ghost A:U1. lam many ghost C:U0.
    lam once ghost f:pi many linear x:C. A. lam once linear c:C.
      pack(sig erase linear h:pi many linear y:C. A. C,f,c); }"
def specialize := "Impl { fn concrete : pi many ghost C:U0.
    pi once ghost f:Response(C). pi once linear c:C. sig erase linear h:Response(C). C =
  abst(U0); }"

def pair (x y : String) (p : Policy) : Option (Bool × Bool × Bool) := do
  let [d] ← (Self.source.run x).toOption | none
  let f ← readOne defs x
  let t ← readOne ((d.label,f.body)::defs) y
  let u := view t.body
  let ty ← inferWith view .nil u
  guard (view ty = view t.ty && contracts view u)
  return ((inspect p f.body).isSome,(inspect p t.body).isSome,(inspect p u).isSome)

#guard pair boxSrc smuggle .callerOnly == some (true,true,false)
#guard pair boxSrc smuggle .guarded == some (false,false,false)
#guard pair abstractSrc specialize .guarded == some (true,true,false)
#guard pair abstractSrc specialize .fixed == some (false,false,false)

-- Constant response and indirect bind are both transparent definitions.
-- A consuming handler and its continuation are checked as part of the client.
def client := "Impl { fn client : pi many ghost C:U0. pi once linear c:C. C =
  lam many ghost C:U0. lam once linear c:C.
    indirect(C,constant(C),c,C,
      lam many linear d:C. lam once linear k:pi once linear x:C. C. k(d),
      lam once linear r:C. r); }"

def echo (p : Policy) : Option Nat := do
  let fam ← readOne defs constantSrc
  guard (family (view fam.ty))
  let fn ← readOne defs indirect
  let _ ← inspect p fn.body
  let t ← readOne (("constant",fam.body)::("indirect",fn.body)::defs) client
  let plan ← inspect p t.body
  let code ← emit (layout .nil) plan
  let .atom i ← run 256 [.atom 73] (.app code (.var 0)) | none
  return i
#guard echo .fixed == some 73

def transportSrc := "Impl { fn pulled : pi many ghost A:U0. pi many ghost T:Law(A).
    pi once linear p:Real(A,lifted(A,T)). Real(A,T) =
  lam many ghost A:U0. lam many ghost T:Law(A).
    lam once linear p:Real(A,lifted(A,T)). transform(A,T,p); }"
def pull : Bool := Id.run do
  let some f := readOne defs liftedSrc | return false
  return family (view f.ty) && checkSource .fixed (("lifted",f.body)::defs) transportSrc
#guard pull

-- A genuine cost of repurposing ghost: an erased reusable witness can no
-- longer be placed in two erased fields. Keep this as a design discriminator.
def sharedEvidence := "Impl { fn shared : pi many ghost A:U0. pi once ghost f:Op(A).
    sig erase erase l:Op(A). Op(A) =
  lam many ghost A:U0. lam once ghost f:Op(A).
    pack(sig erase erase l:Op(A). Op(A),f,f); }"
#guard checkSource .baseline defs sharedEvidence && !checkSource .fixed defs sharedEvidence

-- Merely mentioning an erased obligation in a type never discharges it.
def mentionOnly := "Impl { fn missing : pi many ghost A:U0. pi many ghost R:Response(A).
    pi once erase h:A. pi once linear x:R(h). R(h) =
  lam many ghost A:U0. lam many ghost R:Response(A).
    lam once erase h:A. lam once linear x:R(h). x; }"
#guard policies.all fun p => !checkSource p defs mentionOnly

-- A reusable closure may mention h in its domain, but cannot consume h.
def mentionAndPass := "Impl { fn keep : pi many ghost A:U0. pi many ghost R:Response(A).
    pi once erase h:A. Lease(pi many linear x:R(h). R(h),A) =
  lam many ghost A:U0. lam many ghost R:Response(A).
    lam once erase h:A. pack(Lease(pi many linear x:R(h). R(h),A),lam many linear x:R(h). x,h); }"
#guard checkSource .fixed defs mentionAndPass
def captured := "Impl { fn bad : pi many ghost A:U0. pi once erase h:A.
    pi many linear x:A. Lease(A,A) =
  lam many ghost A:U0. lam once erase h:A.
    lam many linear x:A. pack(Lease(A,A),x,h); }"
#guard policies.all fun p => !checkSource p defs captured

-- Both roles coexist in the annotated derivation. Slot 0 is a shared
-- witness, slot 1 a pure index, slot 2 an erased linear ownership token.
def mixed : UseTree.Tree 3 :=
  .add (.scale .index (.add (.var 1) (.var 2)))
    (.add (.scale (.pass .erased) (.var 2))
      (.add (.scale (.pass .erased) (.var 0)) (.scale (.pass .erased) (.var 0))))
#guard (demand mixed 1).get 0 == 0 && mentions mixed 1 == 1
#guard within .ghostReuse (demand mixed 0) && !within .erased (demand mixed 0)
#guard within .erased (demand mixed 2) && mentions mixed 2 == .many
#guard (demand mixed 0).get 0 == .many && (demand mixed 0).get 1 == 0
example : fits .index (demand mixed 1) := by
  apply K1.Grade.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
example : ¬fits .index (demand mixed 0) := by
  intro h
  have e := congrArg (fun d : K1.D => d.get 0) (show demand mixed 0 = 0 from h)
  exact (by decide : K1.Q.many ≠ 0) e
end Yuta.K10.Phases.Tests
