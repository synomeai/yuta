import research.AdmissionRealization
import research.TotalDecisionTests
import research.NormalizationTests

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Decision.Total.Trials
open Yuta.Term Expr Yuta.Metatheory.NormalizationTests

def compareBoth (d : Env) (q : Request) (t : Expr) (want : Bool) : E Unit := do
  let prod := (q.check d t).isOk
  let got := accept d q t
  unless prod == want && got == want do
    throw s!"expected {want}, UK2 {prod}, N4 {got} on {repr t} at {repr q.expected}"

def examples : E Unit := do
  let d ← env
  let linN : Ctx := [⟨lin,N⟩]
  let pair := sigma lin lin N N
  let v := pack pair zero zero
  let m := lam .many .index N N
  let idN := lam .once lin N (.var 0)
  let xs : List (Ctx × Expr × Expr × Bool) := [
    ([],N,global "two",true), ([],N,global "absent",false),
    ([],N,copy (succ zero),true), ([],Vec (succ zero),rebuild one,true),
    ([],Vec zero,rebuild one,false), ([],N,intro "N" 1 [],false),
    ([],N,elim "N" [[],[false]] m [zero,idN] zero,true),
    ([],N,elim "N" [[],[true]] m [zero,idN] zero,false),
    ([],N,elim "N" [[]] m [zero] zero,false),
    ([⟨lin,Void⟩],N,elim "Void" [] (lam .many .index Void N) [] (.var 0),true),
    ([],pair,v,true), ([],pair,pack pair N zero,false),
    ([],pair,split v pair (pack pair (.var 1) (.var 0)),true),
    ([],N,split v N (.var 0),false),
    (linN,N,.var 0,true), (linN,N,zero,false),
    (linN,pair,pack pair (.var 0) (.var 0),false),
    ([⟨.reuse,N⟩],pair,pack pair (.var 0) (.var 0),true),
    (linN,pi .once .index N N,lam .once .index N (.var 1),true),
    (linN,pi .many .index N N,lam .many .index N (.var 1),false),
    ([],N,app idN zero,true), ([],N,app idN N,false),
    ([],.univ 1,Tests.opaqueReuse,false),
    ([],.univ 1,Tests.fake,false), ([],N,Yuta.Metatheory.Discarded.omega,false),
    ([.index (.var 0)],N,zero,false),
    ([⟨.reuse,.var 0⟩,.index (.univ 0)],.univ 1,.univ 0,false)]
  for (g,a,t,want) in xs do compareBoth d ⟨g,a⟩ t want
  compareBoth {d with data := []} ⟨[],N⟩ zero false
  compareBoth {} ⟨[],Tests.tower 128⟩ (.univ 0) true
  compareBoth {} ⟨[],.univ 1⟩ (Tests.deep 540) true
  -- An explicit small budget can report unknown even when the rule holds.
  let q : Request := ⟨[],N⟩
  let t := app idN zero
  let .unknown _ := q.assess d t 1 | throw "missing timeout"
  unless accept d q t do throw "budget-independent check"
  let modes : List YutaUsage.Grant := [.index,lin,.erased,.reuse,.ghostReuse]
  let calls : List YutaUsage.Calls := [.once,.many]
  let mut n := 0
  for outer in modes do
    for arg in modes do
      for k in calls do
        for body in [zero,.var 0,.var 1,app idN (.var 0),app idN (.var 1)] do
          let goal : Request := ⟨[⟨outer,N⟩],pi k arg N N⟩
          let term := lam k arg N body
          let old := goal.check d term
          match classify old with
          | .unknown _ => throw "unexpected timeout"
          | _ =>
            unless old.isOk == accept d goal term do
              throw s!"mode disagreement: {repr outer}, {repr term}"
          n := n+1
  unless n == 250 && xs.length == 27 do throw "test count"

#eval show IO Unit from do
  IO.ofExcept examples
  IO.println "M1-N4: 30 expected outcomes, 250 mode comparisons and one timeout passed"
end Yuta.Decision.Total.Trials

namespace Yuta.Decision.Total.Trials
open Yuta.Term Yuta.Metatheory
open Yuta.Decision.Total.Tests (deep)

theorem deepTyped (n : Nat) (g : Ctx) : TypesWith Listed (asSig {}) g (deep n) (.univ 1) := by
  induction n generalizing g with
  | zero => exact .univ
  | succ n ih => exact .pi .univ (ih _)

theorem deepAllows (n : Nat) (g : Ctx) (live : Bool) :
    Allow {} g live (deep n) Yuta.Metatheory.zero := by
  induction n generalizing g live with
  | zero => rw [deep,Allow]; rfl
  | succ n ih =>
    rw [deep,Allow]
    exact ⟨by simp [Yuta.Typing.MayShare,YutaUsage.Grant.index],Yuta.Metatheory.zero,by rw [Allow]; rfl,Yuta.Metatheory.zero,ih _ _,rfl⟩

theorem deepAdmits (n : Nat) : Admits {} ⟨[],.univ 1⟩ (deep n) :=
  ⟨emptyValid,Yuta.Metatheory.zero,⟨.nil,⟨_,.univ⟩,deepTyped n [],trivial,⟨Yuta.Metatheory.zero,by rw [Allow]; rfl⟩,
    deepAllows n [] true⟩,fun i => Fin.elim0 i⟩

theorem depthBound (n : Nat) (g : Ctx) (live : Bool) (p : Info) :
    Yuta.Term.infer {} n live g (deep n) ≠ .ok p := by
  intro h
  induction n generalizing g live p with
  | zero => rw [Yuta.Term.infer] at h; contradiction
  | succ n ih =>
    rw [deep] at h
    simp only [Yuta.Term.infer,bindOK,pureOK] at h
    obtain ⟨_,_,_,_,_,⟨_,b,_⟩,_⟩ := h
    exact ih _ _ _ b

theorem everyLimit (n : Nat) :
    ∃ t, accept {} ⟨[],.univ 1⟩ t = true ∧ ∀ p, Yuta.Term.infer {} n true [] t ≠ .ok p :=
  ⟨deep n,(accept_iff _ _ _).mpr ⟨emptyOK,deepAdmits n⟩,depthBound n [] true⟩

theorem productionGap :
    ∃ t, accept {} ⟨[],.univ 1⟩ t = true ∧ Request.check ⟨[],.univ 1⟩ {} t ≠ .ok () := by
  obtain ⟨t,h,bad⟩ := everyLimit Yuta.Term.limit
  refine ⟨t,h,fun e => ?_⟩
  obtain ⟨_,p,_,v,_⟩ := accepted e
  exact bad p v

#print axioms everyLimit
#print axioms productionGap
end Yuta.Decision.Total.Trials
