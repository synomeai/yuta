import K94
import K93

namespace Yuta.K94.Tests
open K92 K92.Examples K93 K93.Contract K93.Boundary Erasure

def ok (x : Except ε α) := match x with | .ok _ => true | _ => false
def isCode (x : Result IR) (y : IR) := match x with | .ok z => z == y | _ => false

#guard isCode (before number .linear) input
#guard isCode (before flag .reuse) input
#guard isCode (after number) (expected 1)
#guard isCode (after flag) (expected 0)
#guard expected 1 != expected 0
#guard plug [number] [bit false] term != plug [flag] [bit false] term
-- Unchanged outer tag means these two particular runs both return false.
def isFalse (x : Result Val) := match x with | .ok (.tag 0 []) => true | _ => false
#guard isFalse (run 32 [] (expected 1)) && isFalse (run 32 [] (expected 0))

-- On the entered true branch an incorrect policy leaves an unbound variable.
def chosen := T.elim 0 false (bit true) B [bit false,.v 0]
#guard isFalse (K92.execute [flag] (plug [flag] [bit false] chosen))
#guard (match run 32 [] (.cases false (.tag 1 []) [(0,arg),(0,.v 0)]) with
  | .error .scope => true | _ => false)

-- The reverse error silently overwrites a child: succ(succ zero) should
-- return succ zero, not the image of the free variable.
def z := bit false
def next (x : T) := T.mk 0 1 [] [x]
def pred2 := T.elim 0 false (next (next z)) B [z,.v 0]
#guard (match K92.execute [number] (plug [number] [z] pred2) with
  | .ok (.tag 1 [.tag 0 []]) => true | _ => false)
#guard isFalse (run 32 [] (.cases false (.tag 1 [.tag 1 [arg]]) [(0,arg),(0,arg)]))

-- Opening a representation is not an arbitrary declaration replacement.
def hidden : K92.Env := [{ctors := []}]
def pass := T.lam .many .linear B (.v 0)
#guard ok (check hidden pass) && ok (check [number] pass)
#guard !ok (check hidden neg) && ok (check [flag] neg)
#guard ok (check [flag] neg) && !ok (check [number] neg)
#guard ok (check pub (consumer true)) && ok (check (pub ++ [optionD]) (consumer true))
#guard ok (check pub stage)
#guard ok (standalone pipeline)
#guard ok (exchange (providers.take 2) (providers.drop 2) pipeline (pick 41) (pick 43))
#guard !ok (exchange providers [(47,packageOf broken)] pipeline (pick 41) (pick 47))

-- Equal fuel is insufficient for the usual open-to-closed implication.
-- The provider consumes all available depth; a wrapper adds one level.
def nest : Nat → T | 0 => bit false | n+1 => .app pass (nest n)
def wrap := T.app pass (.v 0)
def fitsAt (n : Nat) : Bool :=
  let g : Context := [⟨.linear,B,false⟩]
  let test : Result Unit := do
    let e ← extendEnv [] n flag
    let a ← judge e n g wrap
    let _ ← discharge g a.uses 1
    let b ← judge e n [] (nest 6)
    equal e n a.ty B
    equal e n b.ty B
    match judge e n [] (plug e [nest 6] wrap) with
    | .error .budget => pure ()
    | _ => throw .invalid
  ok test
#guard fitsAt 8
#guard ok (check [flag] (plug [flag] [nest 6] wrap))

-- Demand correlation in a real K92 case expression.
def slot : Slot := ⟨.reuse,B,false⟩
def choice := T.elim 0 false (bit true) B [.v 0,.v 1]
def interval (g : Context) (t : T) : Result (List (K1.Q × K1.Q)) := do
  let a ← judge [flag] 32 g t
  let _ ← discharge g a.uses g.length
  return a.uses.map fun (l,h) => (l.get 0,h.get 0)
#guard (match interval [slot,slot] choice with
  | .ok xs => decide (xs = [(0,1),(0,1)]) | _ => false)
#guard (match interval [slot] (plug [flag] [.v 0,.v 0] choice) with
  | .ok xs => decide (xs = [(1,1)]) | _ => false)
end Yuta.K94.Tests

namespace Yuta.K94.Tests
open K92 K92.Examples K93 K93.Contract K93.Boundary
def certified (b : Bool) (v : Result Val) := match v with
  | .ok (.tag 0 [.tag j [],.empty]) => j == b.toNat
  | _ => false

-- Exercise the summary path on the K9.3f components. Only the new argument
-- and its checked information change when moving between providers.
def linkFrom (p : T) : Bool :=
  let e := pub ++ [optionD]
  let attempt : Result Val := do
    let upper ← check e (consumer true) 120
    let lower ← check e p 120
    let joined ← joinApp e 120 upper lower p
    equal e 120 joined.ty (output true)
    let _ ← discharge [] joined.uses 0
    run 120 [] joined.ir
  certified true attempt
#guard [plain,Contract.reverse,boxed].all linkFrom
#guard !linkFrom stale
#guard !linkFrom broken

-- A provider can check alone yet have the wrong interface.
#guard ok (check pub (bit true)) && !linkFrom (bit true)

-- The application rule adds usage. Discharging the merged context
-- is mandatory even when the two inputs pass their own checks.
def g : Context := [⟨.linear,B,false⟩]
def pairer := T.lam .once .linear B (.pack (.sigma .linear .linear B B) (.v 1) (.v 0))
def conflict : Result Uses := do
  let p ← judge pub 32 g pairer
  let q ← judge pub 32 g (.v 0)
  let _ ← discharge g p.uses 1
  let _ ← discharge g q.uses 1
  let joined ← joinApp pub 32 p q (.v 0)
  discharge g joined.uses 1
#guard (match conflict with | .error .usage => true | _ => false)
end Yuta.K94.Tests
