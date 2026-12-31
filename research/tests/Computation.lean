import research.Computation
import Tests.Certified
import Yuta.Surface.Closed

namespace Tests.Computation
open Surface Yuta.Term Yuta.Computation Tests.Certified

/-- Check the actual machine, the shared normalizer, the existing answer path
and the value in the source semantics. Failures never count as equal. -/
def probe (text m x : String) : Except String Bool := do
  let some u := load text | throw "load"
  let some ⟨P⟩ := u.certified? | throw "premises"
  let some ⟨r,_⟩ := named? u.kernel P m x | throw "named"
  let some ⟨(_,f),_⟩ := Reread.meant? u.pieces m x | throw "name"
  let t := Expr.global f.key
  let orig ← u.kernel.answer t
  let v ← u.kernel.load t
  let a ← Machine.view u.kernel.families v
  let b ← Yuta.Observation.payload u.kernel.families limit r
  let some w := value text m x | throw "source"
  return isTwo w && r == orig && Yuta.Observation.View.same a b

#guard (probe small "M" "two").toOption == some true
#guard (probe small "M" "lengths").toOption == some true
#guard [byNumber,bySpec,byItself].all fun text => (probe text "C" "main").toOption == some true
#guard (probe dependent "M" "main").toOption == some true
#guard holds waiting == some true
-- The source certificate succeeds. A unary entry is still not a nullary call.
#guard match probe waiting "M" "use_" with | .error "named" => true | _ => false

/-- Two functions have no data view. The same argument distinguishes them. -/
def functions : String := "Spec M { data N { Z; S(N); }
  fn keep(x: N): N { x }
  fn discard(x: N): N { Z }
  fn one: N { S(Z) } }"

def distinguish : E Bool := do
  let c ← (release (← certify build (← parse "functions" functions))).close
  let a ← c.fn "M.keep"
  let d ← c.fn "M.discard"
  let x ← c.fn "M.one"
  let z ← (← a.apply x).view
  let w ← (← d.apply x).view
  return !a.view.isOk && !d.view.isOk && Yuta.Observation.View.same z (← x.view) &&
    !Yuta.Observation.View.same z w

#guard distinguish.toOption == some true

/- Coverage of monomorphic, parameter-free functions with bodies in
the source programs of Tests.Certified. No skipped case counts as a pass. -/
#eval show IO Unit from do
  let mut count := 0
  let mut pass := 0
  for ps in examples do
    let all := (← ps.mapM fun p => do IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/{p}.yuta"))).flatten
    let x ← IO.ofExcept (loadAll all .parts)
    let some ⟨h⟩ := x.certified? | throw (.userError "premise")
    for m in x.srcs do
      for i in m.items do
        let .fn f := i | continue
        unless !f.law && f.body.isSome && f.params.isEmpty && f.tparams.isEmpty do continue
        count := count + 1
        let some ⟨r,_⟩ := named? x.kernel h m.name f.name | throw (.userError s!"outside {m.name}.{f.name}")
        let some ⟨(_,j),_⟩ := Reread.meant? x.pieces m.name f.name | throw (.userError "entry")
        let t := Expr.global j.key
        let a ← IO.ofExcept (x.kernel.answer t)
        unless a == r do throw (.userError "different answer")
        let z ← IO.ofExcept (x.kernel.load t)
        match Machine.view x.kernel.families z,Yuta.Observation.payload x.kernel.families limit r with
        | .ok v,.ok w => unless Yuta.Observation.View.same v w do throw (.userError "different trees")
        | _,_ => throw (.userError s!"no view for {m.name}.{f.name}")
        pass := pass + 1
  unless count > 0 do throw (.userError "no examples")
  IO.println s!"{pass}/{count} nullary declarations agree"

open Yuta.Metatheory Yuta.Decision.Total
/-- The neutral open term f x becomes a beta redex when f is filled. -/
theorem exposed :
    let t := Expr.app (.var 0) (.var 1)
    let σ : Sub := fun i => if i = 0 then .lam .many .index (.univ 1) (.var 0) else .var i
    Irreducible t ∧ ¬ Irreducible (Yuta.Metatheory.run σ t) := by
  intro t σ
  constructor
  · intro u r
    unfold t at r
    cases r with
    | appL p | appR p => cases p
  · intro no
    rw [Yuta.Metatheory.runApp,Yuta.Metatheory.runVar,Yuta.Metatheory.runVar] at no
    exact no _ (.beta)

#print axioms Yuta.Computation.factor
#print axioms Yuta.Computation.link
#print axioms Yuta.Computation.safe
#print axioms common_total
#print axioms executes_iff
#print axioms named?
#print axioms Realizes.apply
#print axioms Realizes.observe
end Tests.Computation
