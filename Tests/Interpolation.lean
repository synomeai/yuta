import Yuta.Surface_Interpolation

namespace Tests.Interpolation
open Yuta.Term Yuta.Metatheory Expr Yuta.Admission Yuta.Admission.Interpolation Surface

-- Recheck the generated open term with the full budget and admission rules.
private def test : Option Bool := do
  let d ← (default : Surface.Kernel).push (.const "A" ⟨.index,.univ 2⟩ (some (.univ 1)))
  let r ← d.diagnose? "A" (univ 0) (global "A")
  let f := r.repair
  let k ← (default : Surface.Kernel).push (.const "A" ⟨.index,.univ 2⟩ none)
  let ok := k.log.tabled.table.2.ready
  let check := fun mode => do
    let m ← k.module.push ok ⟨mode,f.witnessType,none⟩
    return @decide _ (termR ok m.known f.term (var 1))
  let s : Sub := fun _ => univ 1
  let p := f.originalProof s
  let x := run (Yuta.Metatheory.Sub.put s p) f.term
  let z := (default : Surface.Kernel)
  return f.level == 2 && f.witnessType == eqAt 2 (univ 1) (var 0) &&
    (← check lin) && !(← check .index) &&
    z.accepts p (run s f.witnessType) && z.accepts x (univ 1) &&
    (computeAt 100 x).toOption == some (univ 0)

#guard test == some true

-- A blocked declaration under an alias, with an application as endpoint.
private def later : Option Bool := do
  let A := univ 1
  let ty := pi .many .index A (univ 2)
  let f := lam .many .index A A
  let d ← (default : Surface.Kernel).push (.const "F" ⟨.index,ty⟩ (some f))
  let d ← d.push (.const "alias" ⟨.index,ty⟩ (some (global "F")))
  let d ← d.push (.const "x" ⟨.index,app (global "alias") (univ 0)⟩ (some (univ 0)))
  let r ← d.diagnose? "F" (univ 0) A
  let z := r.repair
  let s : Sub := fun _ => f
  let p := z.originalProof s
  let k := (default : Surface.Kernel)
  return r.obligation.kind.isSome && z.level == 2 &&
    z.witnessType == eqAt 2 A (app (var 0) (univ 0)) &&
    k.accepts p (run s z.witnessType) &&
    (computeAt 100 (run (Yuta.Metatheory.Sub.put s p) z.term)).toOption == some (univ 0)

#guard later == some true

#print axioms noUnchanged
#print axioms factorJudgment
#print axioms Surface.Kernel.Diagnostic.repair_correct
#print axioms opaqueWitness
end Tests.Interpolation
