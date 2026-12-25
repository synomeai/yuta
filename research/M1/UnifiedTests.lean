import research.M1.Unified

namespace M1.Total.Quantitative
open UK2 UK3
open YutaUsage (Mode Fits)

def reuse : Mode := .pass .reuse
def ctx (m : Mode) : Ctx := [⟨m,.univ 1⟩]
def q : Request := ⟨ctx reuse,.univ 1⟩
def drop : Expr := .app (.lam .once reuse (.univ 1) (.univ 0)) (.var 0)
def bill := plus (tail UK3.zero) (plus (times reuse.weight (delta 0)) UK3.zero)

private theorem share {g} (f : Formed {} g) : MayShare {} g ⟨reuse,.univ 1⟩ := by
  unfold MayShare; rw [ite_eq_left (by decide)]
  · exact ⟨_,⟨f,⟨_,.univ⟩,.refl,fun p => Compute.starSettled p (by simp [Compute.settled])⟩,trivial⟩

private theorem dropJoint : Unified {} (ctx reuse) drop (.univ 1) bill := by
  have f : Formed {} (ctx reuse) := .cons .nil (.univ (l := 1))
  have h : Head {} (ctx reuse) (.lam .once reuse (.univ 1) (.univ 0))
      (.pi .once reuse (.univ 1) (.univ 1)) :=
    ⟨f,.lam .univ .univ,fun p => Compute.starSettled p (by simp [Compute.settled])⟩
  have x := Joint.var (d := {}) (g := ctx reuse) (h := ctx reuse) (l := true) (i := 0)
    (b := ⟨reuse,.univ 1⟩) rfl rfl
  simp only [lift,mapVars] at x
  have z := Joint.app (g := ctx reuse) (l := true) (x := .var 0) (v := delta 0)
    (e := .univ 1) (.lam (share f) .univ .univ
    (fun _ => ⟨by decide,by intro e; contradiction⟩)) .refl h
      (by simp only [UK2.subst,mapVars]; exact x)
  simp only [UK2.subst,mapVars] at z
  exact z

theorem strictBeta : accepts {} q drop = true ∧ Star drop (.univ 0) ∧
    accepts {} q (.univ 0) = true ∧
    ∀ u v, Unified {} q.ctx drop q.expected u → Spends {} q.ctx (.univ 0) v →
      Within v u ∧ (u 0).get 0 = .many ∧ (v 0).get 0 = 0 := by
  have frame : FrameOK {} q.ctx := ⟨trivial,share .nil,UK3.zero,by
    change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl⟩
  have sort : Allow {} q.ctx false q.expected UK3.zero := by
    change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl
  have f : Formed {} q.ctx := .cons .nil (.univ (l := 1))
  have budget : InBudget (resources {} q.ctx) bill := by
    intro i; change Fin 1 at i; have : i = ⟨0,by decide⟩ := by omega
    subst i; decide
  refine ⟨(accepts_iff ..).mpr ⟨builtEmpty,f,⟨_,.univ (l := 1)⟩,dropJoint.project.1,
    frame,⟨_,sort⟩,_,dropJoint.project.2,budget⟩,
    .cons (.beta (.univ (l := 0)) (.var (i := 0))) (by simp only [UK2.subst,mapVars]; exact .refl),
    (accepts_iff ..).mpr ⟨builtEmpty,f,⟨_,.univ (l := 1)⟩,.univ,frame,⟨_,sort⟩,
      UK3.zero,by rw [Allow]; rfl,?_⟩,?_⟩
  · intro i; change Fin 1 at i; have : i = ⟨0,by decide⟩ := by omega
    subst i; decide
  · intro u v j s
    have e := (uniqueOutputs builtEmpty j dropJoint).2
    subst u; cases s
    obtain ⟨_,a,w⟩ := preserve builtEmpty (initial dropJoint budget)
      (r := .univ 0) (.cons (.beta (.univ (l := 0)) (.var (i := 0))) (by simp only [UK2.subst,mapVars]; exact .refl))
    cases a.2.1; exact ⟨w,rfl,rfl⟩


def forget : Sub := fun _ => .univ 0
def discardAll : Uses → Uses := fun _ => UK3.zero

theorem unsafeSubstitution :
    Assignment {} forget (ctx lin) (ctx lin) discardAll ∧
    Unified {} (ctx lin) (.var 0) (.univ 1) (delta 0) ∧
    InBudget (resources {} (ctx lin)) (delta 0) ∧
    ¬ Safe {} (ctx lin) (ctx lin) discardAll ∧
    ¬ ∃ v, Account {} (ctx lin) (run forget (.var 0)) (.univ 1) v := by
  have b : InBudget (resources {} (ctx lin)) (delta 0) := by
    intro i; change Fin 1 at i; have : i = ⟨0,by decide⟩ := by omega
    subst i; decide
  have bad : ¬ InBudget (resources {} (ctx lin)) UK3.zero := by
    intro h; exact (by decide : ¬ Fits lin 0) (h ⟨0,by decide⟩)
  have x := Joint.var (d := {}) (g := ctx lin) (h := ctx lin) (l := true) (i := 0)
    (b := ⟨lin,.univ 1⟩) rfl rfl
  simp only [lift,mapVars] at x
  refine ⟨⟨?_,⟨⟨rfl,?_,?_,?_⟩,?_,?_⟩,fun _ _ _ => .univ⟩,x,b,fun h => bad (h _ b),?_⟩
  · intro i a e
    cases i <;> simp [ctx] at e
    subst a
    simp only [lift,mapVars,runUniv]; exact .univ
  · intro _ _; rfl
  · intro a u; funext i
    change 0 = a * 0
    rw [YutaUsage.Rig.mc,YutaUsage.Rig.zm]
  · intro ms b k _ i c
    change FitsArm _ 0 0
    simp [FitsArm,show YutaUsage.rank 0 = 0 by rfl]
  · intro e i z; simp at z
  · exact fun _ _ _ _ _ => .inr rfl
  · rw [runVar]; rintro ⟨_,_,s,w⟩; cases s; exact bad w

#print axioms strictBeta
#print axioms unsafeSubstitution

open UK2.Expr YutaUsage
def probe : E String := do
  let modes : List Mode := [.index,lin,.pass .erased,reuse,.pass .ghostReuse]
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
            let dst := UK2.subst [x] body
            let req : Request := ⟨ctx m,ty⟩
            let after := accepts {} req dst
            if accepts {} req src then
              ok := ok+1
              if body == pack two (var 0) (var 0) && x == var 0 then dup := dup+1
              unless after do throw s!"lost admission {repr src} in {repr m}"
              let usage := fun t => (allowR builtEmpty.foundation.ready (ctx m) true t).run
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
    ∃ a b, Unified {} [] (.univ 0) a UK3.zero ∧ Unified {} [] (.univ 0) b UK3.zero ∧ a ≠ b := by
  let b := Expr.app (.lam .once .index (.univ 1) (.univ 1)) (.univ 0)
  have p : Star b (.univ 1) :=
    .cons (.beta (.univ (l := 1)) (.univ (l := 0))) (by simp only [UK2.subst,mapVars]; exact .refl)
  exact ⟨_,b,.univ,.conv .univ (.joined p.join.symm),by unfold b; intro e; cases e⟩

#print axioms distinctTypes
end M1.Total.Quantitative
