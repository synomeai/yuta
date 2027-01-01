import Yuta.Surface_TypeOptimize

namespace Tests.Free
open Yuta.Term Yuta.Metatheory Expr Yuta.Admission Yuta.Admission.Interpolation Yuta.Admission.Free Surface
private def A := univ 1
private def x := univ 0
private def proofTy := eqAt 2 A A
private def p := global "p"
private def q := global "q"
private def idTy := poly .many .once lin 2
private def f := global "f"
private def call (x : Expr) := app (app f A) x

private def trial : Option (List Bool) := do
  let d ← (default : Surface.Kernel).push (.const "p" ⟨lin,proofTy⟩ none)
  let c ← d.optimize? (move 2 p x) A
  let d' ← d.push (.const "q" ⟨lin,proofTy⟩ none)
  let c' ← d'.optimize? (move 2 q (move 2 p x)) A
  let k ← (default : Surface.Kernel).push (.const "f" ⟨lin,idTy⟩ none)
  let z ← k.optimize? (call x) A
  return [c.plan.out == x,c'.plan.out == x,z.plan.out == x,
    (d.optimize? (move 2 p (move 2 p x)) A).isNone,
    (d.optimize? x A).isNone]
#guard trial == some [true,true,true,true,true]

-- A type argument and a value argument do not imply parametricity:
-- this function can return its first argument regardless of its second.
private def notIdentity : Option Bool := do
  let U := univ 2
  let K := pi .many lin U (pi .once .index U U)
  let x' := pi .many .index A A
  let d ← (default : Surface.Kernel).push (.const "f" ⟨lin,K⟩ none)
  let r ← d.optimize? (call x') U
  let first := lam .many lin U (lam .once .index U (var 1))
  let s : Sub := fun _ => first
  return (default : Surface.Kernel).accepts first K &&
    r.plan.out != x' && (computeAt 128 (run s r.plan.out)).toOption == some A

#guard notIdentity == some true

-- The open result type differs from the source until the actual filling.
private def different : Option Bool := do
  let k ← (default : Surface.Kernel).push (.const "A" ⟨.index,univ 2⟩ none)
  let d ← k.push (.const "p" ⟨lin,eqAt 2 A (global "A")⟩ none)
  let r ← d.optimize? (move 2 p x) (global "A")
  let s : Sub := fun i => if i == 0 then reflAt 2 A else A
  return r.plan.out == x && (computeAt 128 (run s r.plan.out)).toOption ==
    (computeAt 128 (run s (d.module.scope.at_ (d.entry (move 2 p x))))).toOption

#guard different == some true


-- The proof need not be the literal reflexivity constructor.
private def delayed : Option Bool := do
  let k := (default : Surface.Kernel)
  let proof := app (lam .once lin proofTy (var 0)) (reflAt 2 A)
  let d ← k.push (.const "p" ⟨lin,proofTy⟩ none)
  let plan ← d.optimize? (move 2 p x) A
  let s : Sub := fun _ => proof
  let original := run s (d.module.scope.at_ (d.entry (move 2 p x)))
  return k.accepts proof proofTy &&
    (computeAt 128 original).toOption == some (run s plan.plan.out) &&
    plan.plan.out == x

#guard delayed == some true

def branch (u v : Uses) := Yuta.Term.charge [([],⟨univ 0,u⟩),([],⟨univ 0,v⟩)] 0
#guard (branch (delta 0) (delta 0)).get 1 == YutaUsage.Q.once
#guard (branch (delta 0) (fun _ => 0)).get 1 == YutaUsage.Q.many

#print axioms generic
#print axioms eraseMove
#print axioms closedInstance
#print axioms sameNF
#print axioms eraseSafe
#print axioms polyErase
#print axioms noRepeat
#print axioms whole
#print axioms manySafe
#print axioms Plan.sameNF
#print axioms Plan.sameView
#print axioms Checked.afterFilling
#print axioms Surface.Kernel.optimize?
end Tests.Free
