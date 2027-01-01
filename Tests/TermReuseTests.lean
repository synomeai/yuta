import Tests.MixedUsageTests
import Yuta.Kernel_IdentityPreservation
import Yuta.Kernel_TermSimulation
import Yuta.Kernel_NormalizationReplay
namespace Yuta.Term.GeneralTests
open Expr Yuta.Term.Tests Yuta.Term.Mixed

-- A path of unary steps, and the function that rebuilds it. Its correctness
-- does not depend on the number of steps, only on giving each back.
def trail (steps back : List Nat) : E (Env × Expr) := do
  let t := fam "Trail" []
  let f : Family := ⟨[],⟨[],[]⟩::steps.map fun _ => ⟨[.child lin []],[]⟩⟩
  let d ← declare {} "Trail" f
  let m := lam .many .index t t
  let body ← derive d [⟨lin,t⟩] "Trail" .recurse m (.var 0)
    (intro "Trail" 0 []::back.map fun j => intro "Trail" (j+1) [.var 0])
  let fn := lam .many lin t body
  discard <| Request.fill ⟨[],pi .many lin t t⟩ d fn
  return (d,fn)

def order : E Unit := do
  for steps in [[0,1],[0,1,2]] do
    let (d,fn) ← trail steps steps
    discard <| identityProof d "Trail" "Identity" fn
  let (d,fn) ← trail [0,1] [1,1]
  reject (identityProof d "Trail" "Identity" fn) "type mismatch"

def common : E Unit := do
  let d ← equality (← table) "Equal" N
  let check := infer d 512 true []
  let move ← transportAlong d "Equal" N (.lam .many .index N (atN (.var 0)))
  let sample := apps move [z,z,reflAt "Equal" z,nilV]
  same (← check sample).ty (atN z)
  same sample nilV
  reject (check (apps move [z,s z,reflAt "Equal" z,nilV])) "type mismatch"
  let ctx : Ctx := [⟨lin,N⟩]
  let m := lam .many .index N N
  let pred ← derive d ctx "N" .inspect m (.var 0) [z,.var 0]
  let fold ← derive d ctx "N" .recurse m (.var 0) [z,.var 0]
  same (subst [s (s z)] pred) (s z)
  same (subst [s (s z)] fold) z
  reject (derive d ctx "N" .recurse m (.var 0) [z]) "coverage"
  reject (derive d ctx "N" .recurse m (.var 0) [z,.var 1]) "binder usage"
  -- Invariant: the output carries precisely the input as its length index.
  let d ← declare d "Track" ⟨[N],[⟨[],[z]⟩,
    ⟨[.stored (.index N),.child lin [.var 0]],[s (.var 1)]⟩]⟩
  let track := fun n => fam "Track" [n]
  let first := intro "Track" 0 []
  let add := fun n t => intro "Track" 1 [n,t]
  let inv := lam .many .index N (track (.var 0))
  let e ← derive d ctx "N" .recurse inv (.var 0) [first,add (.var 1) (.var 0)]
  let goal : Request := ⟨ctx,track (.var 0)⟩
  discard <| goal.fill d e
  same (subst [s z] e) (add z first)
  reject (derive d ctx "N" .recurse inv (.var 0) [first,add z (.var 0)]) "type mismatch"
  reject (derive d ctx "N" .recurse (lam .many .index N (atN (.var 0))) (.var 0)
    [nilV,consV (.var 1) (.var 0)]) "binder usage"

def ownership : E Unit := do
  let d ← table
  let d ← declareData d "Count" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let count := fam "Count" []
  let d ← declareData d "Seq" ⟨[],[⟨[],[]⟩,⟨[.stored ⟨lin,count⟩,.child lin []],[]⟩]⟩
  let seq := fam "Seq" []
  let d ← declare d "Token" ⟨[],[]⟩
  let token := fam "Token" []
  let check := infer d 256 true []
  let dup := fun a => lam .once shared a (.pack (.sigma lin lin a a) (.var 0) (.var 0))
  discard <| check (dup seq)
  discard <| check (dup (.sigma lin lin seq count))
  reject (check (dup token)) "sharing requires evidence"
  reject (check (dup (.sigma lin erased count token))) "sharing requires evidence"
  reject (declareData d "Hidden" ⟨[],[⟨[.stored ⟨erased,token⟩],[]⟩]⟩) "opaque resource"
  reject (check (lam .once lin count (app (dup count) (.var 0)))) "binder usage"
  reject (check (lam .once lin token (lam .many .index N (.var 1)))) "capture"

def tasks : E Unit := do
  let d ← equality (← table) "Same" N
  let impl : Request := ⟨[],pi .once lin N N⟩
  let some i ← impl.solve d 2 | throw "no implementation"
  same (app i.val (s z)) (s z)
  let law : Request := ⟨[],pi .once .index N (fam "Same" [.var 0,.var 0])⟩
  let some p ← law.solve d 2 [i.val] | throw "no proof"
  discard <| law.fill d p.val
  reject (law.fill d i.val) "type mismatch"
  let bad : Request := ⟨[],fam "Same" [s z,z]⟩
  let .none ← bad.solve d 3 | throw "false theorem"
  let .none ← impl.solve d 0 | throw "budget ignored"
  let localGoal : Request := ⟨[⟨lin,N⟩],N⟩
  reject (localGoal.fill d z) "binder usage"
  let some v ← localGoal.solve d 1 | throw "missing local"
  same v.val (.var 0)
  reject (Request.solve ⟨[],.var 0⟩ d 2) "unbound index"

def simulation : E Unit := do
  let d ← equality (← table) "R" N
  let sys : System := ⟨N,z,lam .many .index N (lam .many .index N (s (.var 1))),
    lam .many .index N (.var 0)⟩
  let c : Contract := ⟨N,N,sys,sys,lam .many .index N (lam .many .index N
    (.fam "R" [.var 1,.var 0]))⟩
  let bind := lam .once .index N
  let keep := bind (bind (bind (lam .once lin (.fam "R" [.var 2,.var 1])
    (congruent "R" "R" N s (.var 0)))))
  let see := bind (bind (lam .once lin (.fam "R" [.var 1,.var 0])
    (congruent "R" "Obs" N id (.var 0))))
  let proofs := [reflAt "R" z,keep,see]
  c.compare d "Obs" proofs
  -- A private offset representation. The implementation stores one more
  -- than the model; observations compensate for the offset.
  let shifted : Contract := {c with
    impl := {sys with start := s z}
    spec := {sys with observe := lam .many .index N (s (.var 0))}
    relation := lam .many .index N (lam .many .index N (.fam "R" [.var 1,s (.var 0)]))}
  let advance := bind (bind (bind (lam .once lin (.fam "R" [.var 2,s (.var 1)])
    (congruent "R" "R" N s (.var 0)))))
  let observe := bind (bind (lam .once lin (.fam "R" [.var 1,s (.var 0)])
    (congruent "R" "Obs" N id (.var 0))))
  shifted.compare d "Obs" [reflAt "R" (s z),advance,observe]
  reject (shifted.compare d "Obs" proofs) "type mismatch"
  reject (c.compare d "Obs" [keep,see]) "missing simulation"
  reject (Contract.compare {c with impl := {sys with start := s z}} d "Obs" proofs) "type mismatch"
  let wrong := {sys with step := lam .many .index N (lam .many .index N (.var 1))}
  reject (Contract.compare {c with impl := wrong} d "Obs" proofs) "type mismatch"
  let wrongView := {sys with observe := lam .many .index N z}
  reject (Contract.compare {c with impl := wrongView} d "Obs" proofs) "type mismatch"

def pairs : E Unit := do
  let d ← table
  for b in [lin,erased,shared,ghost,.index] do
    for c in [lin,erased,shared,ghost,.index] do
      let d ← declare d "Pair" ⟨[],[⟨[.stored ⟨b,fnTy⟩,.stored ⟨c,fnTy⟩],[]⟩]⟩
      let pair := sigma b c fnTy fnTy
      let expected := pack pair ident ident
      let body := pack pair (.var 1) (.var 0)
      let native := Expr.split expected pair body
      let alt ← derive d [] "Pair" .inspect (lam .many .index (.fam "Pair" []) pair)
        (.intro "Pair" 0 [ident,ident]) [body]
      same (← infer d 256 true [] native).ty pair
      same alt native
  let dep ← declare d "Dep" ⟨[],[⟨[.stored (.index N),.stored ⟨lin,atN (.var 0)⟩],[]⟩]⟩
  let sig := sigma .index lin N (atN (.var 0))
  let body := pack sig (.var 1) (.var 0)
  let small ← derive dep [] "Dep" .inspect (lam .many .index (.fam "Dep" []) sig)
    (.intro "Dep" 0 [z,nilV]) [body]
  let native := Expr.split (.pack sig z nilV) sig body
  same (← infer dep 256 true [] native).ty sig
  same (← infer dep 256 true [] small).ty sig
  same small native
  discard <| infer d 256 false [] (sigma lin lin (.univ 0) (.var 0))
  reject (declare d "Large" ⟨[],[⟨[.stored ⟨lin,.univ 0⟩,.stored ⟨lin,.var 0⟩],[]⟩]⟩)
    "type mismatch"

#eval order
#eval common
#eval ownership
#eval tasks
#eval simulation
#eval pairs
#guard [order,common,ownership,tasks,simulation,pairs].all Except.isOk
#print axioms Yuta.Term.forward
#print axioms Yuta.Term.traceOf
#print axioms Yuta.Term.checked
end Yuta.Term.GeneralTests

#print axioms Yuta.Term.noLinearCapture
#print axioms Yuta.Term.erasedAloneInsufficient
