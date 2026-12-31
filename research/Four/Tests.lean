import research.Four.Trace
import research.Four.Requirements
import research.Four.Surface
import research.Four.Limits

namespace Tests.Four
open Yuta.Term Yuta.Metatheory Surface Yuta.Four

def pair (x y : String) : String :=
  s!"Spec M \{ data N \{ Z; S(N); } fn {x}: N \{ Z } fn {y}: N \{ S(Z) } }"

def swapped (p : Builder) : Err Bool := do
  let a ← parse "a" (pair "left" "right")
  let b ← parse "b" (pair "right" "left")
  let c := release (← Surface.certify p a)
  let d := release (← Surface.certify p b)
  return (ambiguity? p a b "M.left").isSome &&
    (ambiguity? p a a "M.left").isNone &&
    (ambiguity? p a b "M.missing").isNone &&
    (← c.run "M.left" []) == "Z" && (← d.run "M.left" []) == "S(Z)"

#guard (swapped build).toOption == some true

def synth : Err Bool := do
  let a ← parse "goal" "Spec F { data N { Z; S(N); } fn main: N { ?x } }"
  let (xs,_) ← fillHoles a
  return !xs.isEmpty && xs.all fun v => (Surface.certify build v.program).isOk
#guard synth.toOption == some true

open Yuta.Admission.Instances.Witness
def both : Expr := .pi .many .index (.var 0) (.var 2)

theorem usesBoth : Yuta.Admission.TermOK D₀ (Yuta.Admission.scope [hole,hole]) both (.univ 1) Yuta.Metatheory.zero := by
  refine ⟨?_,?_,accepted.budget⟩
  · simp only [both,Yuta.Admission.Scope.at_,Yuta.Admission.place,Yuta.Admission.scope,Yuta.Admission.Scope.add,Yuta.Admission.Scope.bind,up,lift,mapVars]
    have var {g : Ctx} {i : Nat} (e : g[i]? = some (Binder.index (.univ 1))) :
        Yuta.Typing.Types D₀.sig g (.var i) (.univ 1) := by
      simpa [Binder.index,lift,mapVars] using (Yuta.Typing.Derivation.var (d := D₀.sig) e)
    apply Yuta.Typing.Derivation.pi (l := 1) (r := 1)
    · apply var; rfl
    · simp [mapVars]; apply var; rfl
  · exact .usePi (fun h => by cases h) (.useVar (by decide)) (.useVar (by decide))

theorem linked :
    ∃ l n, Yuta.Admission.linkAll tab out [hole,hole] Yuta.Admission.Instances.Witness.prepared fs = some l ∧
      Output l both (.univ 1) n := by
  obtain ⟨l,h⟩ := made
  obtain ⟨n,p⟩ := deliver (D := D₀) Yuta.Admission.Log.nil.tabled closedBase canDrop full h usesBoth
  exact ⟨l,n,h,p⟩

#print axioms linked
#print axioms Yuta.Typing.Maps.iff_preserves
#print axioms Yuta.Typing.Maps.comp
#print axioms Yuta.Metatheory.ContextMap.push_iff
#print axioms exactRequirement
#print axioms residualOutput
#print axioms Yuta.Four.reuse
#print axioms typeOnly
#print axioms recoverMode
#print axioms generated
#print axioms ambiguity?
#print axioms policy
end Tests.Four

namespace Tests.Four
open Yuta.Term Yuta.Metatheory Yuta.Four Yuta.Admission.Instances.Witness
def extra (m : Yuta.Admission.Module D₀) :=
  (Yuta.Admission.linkAll tab m [] .nil []).map Yuta.Four.scan
#guard extra out == some true && extra linear == some false
#guard (Yuta.Admission.linkAll tab out [hole,hole] Yuta.Admission.Instances.Witness.prepared fs).map Yuta.Four.scan == some true
#print axioms tracedClients
#print axioms batch
#print axioms transportDecision
#print axioms cached
#print axioms normalTests
end Tests.Four
