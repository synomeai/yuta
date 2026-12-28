import research.PrinciplesDeriveTrace
import research.PrinciplesDeriveRequirements
import research.PrinciplesDeriveSurface
import research.PrinciplesDeriveLimits

namespace Tests.Four
open UK2 UK3 Surface Yuta.Four

def pair (x y : String) : String :=
  s!"Library M \{ data N \{ Z; S(N); } fn {x}: N \{ Z } fn {y}: N \{ S(Z) } }"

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
  let a ← parse "goal" "Library F { data N { Z; S(N); } fn main: N { ?x } }"
  let (xs,_) ← fillHoles a
  return !xs.isEmpty && xs.all fun v => (Surface.certify build v.program).isOk
#guard synth.toOption == some true

open OneContext.Instances.Witness
def both : Expr := .pi .many .index (.var 0) (.var 2)

theorem usesBoth : OneContext.TermOK D₀ (OneContext.scope [hole,hole]) both (.univ 1) UK3.zero := by
  refine ⟨?_,?_,accepted.budget⟩
  · simp only [both,OneContext.Scope.at_,OneContext.place,OneContext.scope,OneContext.Scope.add,OneContext.Scope.bind,up,lift,mapVars]
    have var {g : Ctx} {i : Nat} (e : g[i]? = some (Binder.index (.univ 1))) :
        Param.Types D₀.sig g (.var i) (.univ 1) := by
      simpa [Binder.index,lift,mapVars] using (Param.Types.var (d := D₀.sig) e)
    apply Param.Types.pi (l := 1) (r := 1)
    · apply var; rfl
    · simp [mapVars]; apply var; rfl
  · exact .pi (fun h => by cases h) (.var (by decide)) (.var (by decide))

theorem linked :
    ∃ l n, OneContext.linkAll tab out [hole,hole] OneContext.Instances.Witness.built fs = some l ∧
      Output l both (.univ 1) n := by
  obtain ⟨l,h⟩ := made
  obtain ⟨n,p⟩ := deliver (D := D₀) OneContext.Log.nil.tabled closedBase canDrop full h usesBoth
  exact ⟨l,n,h,p⟩

#print axioms linked
#print axioms maps_iff
#print axioms fill_iff
#print axioms exactRequirement
#print axioms residualOutput
#print axioms Yuta.Four.reuse
#print axioms typeOnly
#print axioms recoverMode
#print axioms reconstruct
#print axioms generated
#print axioms ambiguity?
#print axioms policy
end Tests.Four

namespace Tests.Four
open UK2 UK3 Yuta.Four OneContext.Instances.Witness
def extra (m : OneContext.Module D₀) :=
  (OneContext.linkAll tab m [] .nil []).map Yuta.Four.scan
#guard extra out == some true && extra linear == some false
#guard (OneContext.linkAll tab out [hole,hole] OneContext.Instances.Witness.built fs).map Yuta.Four.scan == some true
#print axioms tracedClients
#print axioms batch
#print axioms transportDecision
#print axioms cached
#print axioms normalTests
end Tests.Four
