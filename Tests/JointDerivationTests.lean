import Yuta.Kernel_JointDerivation

namespace Yuta.Decision.Total.Quantitative
open Yuta.Typing (MayShare TypesWith Listed Head)
open Yuta.Typing.Ordered (asSig)
open Yuta.Term Yuta.Metatheory
open YutaUsage (Grant Fits)

def reuse : Grant := .reuse
def ctx (m : Grant) : Ctx := [⟨m,.univ 1⟩]
def q : Request := ⟨ctx reuse,.univ 1⟩
def drop : Expr := .app (.lam .once reuse (.univ 1) (.univ 0)) (.var 0)
def bill := plus (tail Yuta.Metatheory.zero) (plus (times reuse.weight (delta 0)) Yuta.Metatheory.zero)

private theorem share {g} (f : Formed {} g) : MayShare (TypesWith Listed (asSig {})) (Shareable []) g ⟨reuse,.univ 1⟩ := by
  unfold MayShare; rw [ite_eq_left (by decide)]
  · exact ⟨_,⟨f,⟨_,.univ⟩,.refl,fun p => Compute.starSettled p (by simp [Compute.settled])⟩,trivial⟩

private theorem dropJoint : Joint {} (ctx reuse) (ctx reuse) true drop (.univ 1) bill := by
  have f : Formed {} (ctx reuse) := .cons .nil (.univ (l := 1))
  have h : Head (TypesWith Listed (asSig {})) (ctx reuse) (.lam .once reuse (.univ 1) (.univ 0))
      (.pi .once reuse (.univ 1) (.univ 1)) :=
    ⟨f,.lam .univ .univ,fun p => Compute.starSettled p (by simp [Compute.settled])⟩
  have x := Joint.var (d := {}) (g := ctx reuse) (h := ctx reuse) (l := true) (i := 0)
    (b := ⟨reuse,.univ 1⟩) rfl rfl
  simp only [lift,mapVars] at x
  have z := Joint.app (g := ctx reuse) (l := true) (x := .var 0) (v := delta 0)
    (e := .univ 1) (.lam (share f) .univ .univ
    (fun _ => ⟨by decide,by intro e; contradiction⟩)) (.refl _) h
      (by simp only [Yuta.Term.subst,mapVars]; exact x)
  simp only [Yuta.Term.subst,mapVars] at z
  exact z

theorem strictBeta : accepts {} q drop = true ∧ Star drop (.univ 0) ∧
    accepts {} q (.univ 0) = true ∧
    ∀ u v, Joint {} q.ctx q.ctx true drop q.expected u → Spends {} q.ctx (.univ 0) v →
      Within v u ∧ (u 0).get 0 = .many ∧ (v 0).get 0 = 0 := by
  have frame : FrameOK {} q.ctx := ⟨trivial,share .nil,Yuta.Metatheory.zero,by
    change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl⟩
  have sort : Allow {} q.ctx false q.expected Yuta.Metatheory.zero := by
    change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl
  have f : Formed {} q.ctx := .cons .nil (.univ (l := 1))
  have budget : InBudget (resources {} q.ctx) bill := by
    intro i; change Fin 1 at i; have : i = ⟨0,by decide⟩ := by omega
    subst i; decide
  refine ⟨(accepts_iff ..).mpr ⟨builtEmpty,_,⟨f,⟨_,.univ (l := 1)⟩,dropJoint.project.1,
    frame,⟨_,sort⟩,dropJoint.project.2⟩,budget⟩,
    .cons (.beta (.univ (l := 0)) (.var (i := 0))) (by simp only [Yuta.Term.subst,mapVars]; exact .refl),
    (accepts_iff ..).mpr ⟨builtEmpty,Yuta.Metatheory.zero,⟨f,⟨_,.univ (l := 1)⟩,.univ,frame,⟨_,sort⟩,
      (by rw [Allow]; rfl)⟩,?_⟩,?_⟩
  · intro i; change Fin 1 at i; have : i = ⟨0,by decide⟩ := by omega
    subst i; decide
  · intro u v j s
    have e := (uniqueOutputs builtEmpty j dropJoint).2
    subst u; cases s
    obtain ⟨_,a,w⟩ := preserve builtEmpty (initial dropJoint budget)
      (r := .univ 0) (.cons (.beta (.univ (l := 0)) (.var (i := 0))) (by simp only [Yuta.Term.subst,mapVars]; exact .refl))
    cases a.2.1; exact ⟨w,rfl,rfl⟩


def forget : Sub := fun _ => .univ 0
def discardAll : Uses → Uses := fun _ => Yuta.Metatheory.zero

theorem unsafeSubstitution :
    Assignment {} forget (ctx lin) (ctx lin) discardAll ∧
    Joint {} (ctx lin) (ctx lin) true (.var 0) (.univ 1) (delta 0) ∧
    InBudget (resources {} (ctx lin)) (delta 0) ∧
    ¬ Safe {} (ctx lin) (ctx lin) discardAll ∧
    ¬ ∃ v, Account {} (ctx lin) (run forget (.var 0)) (.univ 1) v := by
  have b : InBudget (resources {} (ctx lin)) (delta 0) := by
    intro i; change Fin 1 at i; have : i = ⟨0,by decide⟩ := by omega
    subst i; decide
  have bad : ¬ InBudget (resources {} (ctx lin)) Yuta.Metatheory.zero := by
    intro h; exact (by decide : ¬ Fits lin 0) (h ⟨0,by decide⟩)
  have x := Joint.var (d := {}) (g := ctx lin) (h := ctx lin) (l := true) (i := 0)
    (b := ⟨lin,.univ 1⟩) rfl rfl
  simp only [lift,mapVars] at x
  refine ⟨⟨?_,⟨zeroLinear,?_,?_⟩,fun _ _ _ => .univ⟩,x,b,fun h => bad (h _ b),?_⟩
  · intro i a e
    cases i <;> simp [ctx] at e
    subst a
    simp only [lift,mapVars,runUniv]; exact .univ
  · intro e i z; simp at z
  · exact fun _ _ _ _ _ => (Usage.absorb_iff ..).mpr (.inr rfl)
  · rw [runVar]; rintro ⟨_,_,s,w⟩; cases s; exact bad w

#print axioms strictBeta
#print axioms unsafeSubstitution

open Yuta.Term.Expr YutaUsage
def probe : E String := do
  let modes : List Grant := [.index,lin,.erased,reuse,.ghostReuse]
  let a := univ 1
  let two := sigma lin lin a a
  let mut n := 0
  let mut ok := 0
  let mut strict := 0
  let mut dup := 0
  let mut reverse := 0
  for m in modes do
    for b in modes do
      for k in [Calls.once,.many] do
        let mut bodies : List (Expr × Expr) := [
          (a,univ 0),(a,var 0),(a,var 1),(two,pack two (var 0) (var 0)),
          (two,pack two (var 0) (var 1)),(two,pack two (var 1) (var 1)),
          (pi .many .index a a,lam .many .index a (var 1)),
          (pi .once .index a a,lam .once .index a (var 1))]
        for r in modes do
          bodies := (sigma r lin a a,pack (sigma r lin a a) (var 0) (univ 0)) :: bodies
        for (ty,body) in bodies do
          for x in [var 0,univ 0] do
            n := n+1
            let src := app (lam k b a body) x
            let dst := Yuta.Term.subst [x] body
            let req : Request := ⟨ctx m,ty⟩
            let after := accepts {} req dst
            if accepts {} req src then
              ok := ok+1
              if body == pack two (var 0) (var 0) && x == var 0 then dup := dup+1
              unless after do throw s!"lost admission {repr src} in {repr m}"
              let usage := fun t => (factorR builtEmpty.foundation.ready (ctx m) ty t).run
              let some u := usage src | throw "no original usage"
              let some v := usage dst | throw "no residual usage"
              let mut fell := false
              for c in [0,1] do
                let i := rank ((u 0).get c)
                let j := rank ((v 0).get c)
                unless j ≤ i && (i > 1 || i == j) do throw "lost bound"
                if j < i then fell := true
              if fell then strict := strict+1
            else if after then reverse := reverse+1
  return s!"{n} beta, {ok} accepted, {strict} strict, {dup} duplicate, {reverse} reverse failures"

#eval show IO Unit from do
  match probe with
  | .error e => throw (IO.userError e)
  | .ok s =>
    unless s == "1300 beta, 224 accepted, 32 strict, 2 duplicate, 366 reverse failures" do
      throw (IO.userError s)
    IO.println s

theorem distinctTypes :
    ∃ a b, Joint {} [] [] true (.univ 0) a Yuta.Metatheory.zero ∧ Joint {} [] [] true (.univ 0) b Yuta.Metatheory.zero ∧ a ≠ b := by
  let b := Expr.app (.lam .once .index (.univ 1) (.univ 1)) (.univ 0)
  have p : Star b (.univ 1) :=
    .cons (.beta (.univ (l := 1)) (.univ (l := 0))) (by simp only [Yuta.Term.subst,mapVars]; exact .refl)
  exact ⟨_,b,.univ,.conv .univ p.join.symm,by unfold b; intro e; cases e⟩

/-- A normalizer may select one type, but no single-valued observation
can enumerate the whole conversion-closed typing relation. -/
theorem noExactTypeResult {β : Type} (den : β → Expr) :
    ¬ Nonempty (Via den (Yuta.Typing.TypesWith Yuta.Typing.Listed
      (Yuta.Typing.Ordered.asSig {}) [] (.univ 0))) := by
  obtain ⟨_,_,p,q,ne⟩ := distinctTypes
  exact fun ⟨r⟩ => ne (r.one p.project.1 q.project.1)

#print axioms noExactTypeResult
#print axioms distinctTypes
end Yuta.Decision.Total.Quantitative
