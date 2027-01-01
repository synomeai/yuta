import Yuta.Kernel_Abstraction
import Yuta.Surface_Obligation

/-! Local interpolation at a failed conversion. This construction works
on placed Yuta.Typing.Types judgments. Resource checking of the new code remains
a separate obligation. No new conversion or computation rule is assumed. -/
namespace Yuta.Admission.Interpolation
open Yuta.Term Yuta.Metatheory Yuta.Typing
theorem noUnchanged (d : Sig) (g : Ctx) (i : Nat) :
    ¬ Types d g (.univ 0) (.var i) := by
  intro j
  obtain ⟨w,p,q⟩ := typeUnique (Yuta.Typing.Derivation.univ (l := 0)) j
  have h := (starUniv p).symm.trans (starVar q)
  contradiction

theorem factorJudgment {d : Sig} {g : Ctx} {t a : Expr}
    (ok : Tidy d) (w : Formed d g) (j : Types d g t a) (ty : TypeOf d g a) :
    let m := footprint t ||| footprint a
    let r := shrinkCtx g m
    let u := run r.2 t
    let b := run r.2 a
    Formed d r.1 ∧ Types d r.1 u b ∧ TypeOf d r.1 b ∧
    ∀ (s : Sub), let q := Yuta.Typing.gather (dependencies g m) s
                 run q u = run s t ∧ run q b = run s a := by
  obtain ⟨wf,h,f⟩ := strengthen ok w j ty
  refine ⟨wf,h,f,fun s => ?_⟩
  exact ⟨Types.factor j s (fun i bit => by simp [Nat.testBit_or,bit]),
         Types.factor ty.choose_spec s (fun i bit => by simp [Nat.testBit_or,bit])⟩

open Expr

/- A universe-bounded Leibniz equality. The predicate is an index.
The witness is an explicit linear function, not an erased proof. -/
def predTy (l : Nat) := pi .many .index (univ l) (univ l)
def testAt (a : Expr) := app (var 0) (lift 1 a)
def eqAt (l : Nat) (a b : Expr) :=
  pi .once .index (predTy l) (pi .once lin (testAt a) (lift 1 (testAt b)))
def reflAt (l : Nat) (a : Expr) :=
  lam .once .index (predTy l) (lam .once lin (testAt a) (var 0))
def ident (l : Nat) := lam .many .index (univ l) (var 0)
def move (l : Nat) (e x : Expr) := app (app e (ident l)) x

variable {d : Sig} {g : Ctx} {l : Nat} {a b t e : Expr}

private theorem applyTy {f x A B : Expr} {k m}
    (j : Types d g f (pi k m A B)) (h : Types d g x A) :
    Types d g (app f x) (subst [x] B) :=
  .app j (.refl _) (.cons (by rw [runEmpty]; exact h) .nil)

private theorem predForm : Types d g (predTy l) (univ (l+1)) :=
  by simpa [predTy] using (Yuta.Typing.Derivation.pi (g := g) (d := d) (k := .many) (b := .index) (l := l+1) (r := l+1) .univ .univ)

private theorem testForm (ok : Tidy d) (j : Types d g a (univ l)) :
    Types d (Binder.index (predTy l) :: g) (testAt a) (univ l) := by
  have p : Types d (Binder.index (predTy l) :: g) (var 0) (predTy l) :=
    by simpa [lift,mapVars,predTy,Binder.index] using (Yuta.Typing.Derivation.var (d := d) (g := Binder.index (predTy l)::g) (i := 0) (b := Binder.index (predTy l)) rfl)
  have z := weaken ok j (Binder.index (predTy l))
  rw [← runShift,runUniv,runShift] at z
  simpa [testAt,← runPlug] using applyTy (B := univ l) p z

theorem eqForm (ok : Tidy d) (x : Types d g a (univ l)) (y : Types d g b (univ l)) :
    Types d g (eqAt l a b) (univ (l+1)) := by
  have z := weaken ok (testForm ok y) ⟨lin,testAt a⟩
  rw [← runShift,runUniv,runShift] at z
  have r := Yuta.Typing.Derivation.pi (conversion := true) (k := .once) (b := lin) (r := l) (testForm ok x)
    (e := lift 1 (testAt b)) z
  simpa [eqAt] using Yuta.Typing.Derivation.pi (k := .once) predForm r

theorem reflTyped (ok : Tidy d) (x : Types d g a (univ l)) (p : Join a b) :
    Types d g (reflAt l a) (eqAt l a b) := by
  have q := p.map (fun z => lift 1 (testAt z))
    (fun h => (Par.app .var (h.shifted 1)).shifted 1)
  exact .lam predForm (.lam (testForm ok x)
    (.conv (.var (b := ⟨lin,testAt a⟩) rfl) q))

private theorem substTest (x a : Expr) : subst [x] (testAt a) = app x a := by
  rw [testAt,← runPlug,runApp,runVar,runPlug,dropOne]
  rfl

private theorem substArrow (x a b : Expr) :
    subst [x] (pi .once lin a (lift 1 b)) =
      pi .once lin (subst [x] a) (lift 1 (subst [x] b)) := by
  rw [← runPlug,runPi]
  exact congrArg (pi .once lin _) (runLift _ 1 b)

private theorem substZero (x : Expr) : subst [x] (var 0) = x := by
  rw [← runPlug,runVar]
  rfl

private theorem idJoin (l : Nat) (x : Expr) : Join (app (ident l) x) x := by
  simpa only [ident,substZero] using (Red.beta (t := var 0) (x := x) (a := univ l) (k := .many) (b := .index)).par.join

theorem moveTyped (p : Types d g e (eqAt l a b)) (j : Types d g t a) :
    Types d g (move l e t) b := by
  have i : Types d g (ident l) (predTy l) := by
    apply Yuta.Typing.Derivation.lam (l := l+1) .univ
    simpa [lift,mapVars,Binder.index] using (Yuta.Typing.Derivation.var (d := d)
      (g := Binder.index (univ l)::g) (i := 0) (b := Binder.index (univ l)) rfl)
  unfold eqAt at p
  have f := applyTy p i
  rw [substArrow,substTest,substTest] at f
  have u := applyTy f (j.conv (idJoin l a).symm)
  rw [dropOne] at u
  exact u.conv (idJoin l b)

theorem moveRefl (l : Nat) (a t : Expr) : Star (move l (reflAt l a) t) t := by
  unfold move reflAt
  refine .cons (Red.appL Red.beta).par ?_
  rw [← runPlug,runLam,runVar]
  change Star (app (lam .once lin _ (var 0)) t) t
  refine .cons Red.beta.par ?_
  rw [substZero]; exact .refl

theorem runEqAt (s : Sub) (l : Nat) (a b : Expr) :
    run s (eqAt l a b) = eqAt l (run s a) (run s b) := by
  have h (r : Sub) (x : Expr) : run (up r) (lift 1 x) = lift 1 (run r x) :=
    runLift r 1 x
  simp only [eqAt,predTy,testAt,runPi,runUniv,runApp,runVar,h,up]

def repaired (l : Nat) (t : Expr) := move l (var 0) (lift 1 t)

theorem repairedTyped (ok : Tidy d) (j : Types d g t a) (b : Expr) (l : Nat) :
    Types d (⟨lin,eqAt l a b⟩ :: g) (repaired l t) (lift 1 b) := by
  have p := Yuta.Typing.Derivation.var (resolve := Yuta.Typing.Selected) (conversion := true) (d := d) (g := ⟨lin,eqAt l a b⟩ :: g) (i := 0)
    (b := ⟨lin,eqAt l a b⟩) rfl
  change Types _ _ _ (lift 1 (eqAt l a b)) at p
  rw [← runShift,runEqAt,runShift] at p
  exact moveTyped p (weaken ok j _)

theorem restore (s : Sub) (l : Nat) (a t : Expr) :
    Star (run (Yuta.Metatheory.Sub.put s (reflAt l (run s a))) (repaired l t)) (run s t) := by
  simp only [repaired,move,ident,runApp,runVar,runLam,runUniv,snocLift]
  exact moveRefl l (run s a) (run s t)

theorem opaqueWitness : ¬ Join (move 2 (var 0) (univ 0)) (univ 0) := by
  intro h
  obtain ⟨_,p,q⟩ := h
  have e := (Compute.starSettled p (by simp [move,ident,Compute.settled,Yuta.Term.step])).trans (starUniv q)
  contradiction

private def levelOf (ok : Ready d) (w : Yuta.Typing.Formed d g)
    (x : Expr) (h : TypeOf d g x) : { n : Nat // Types d g x (univ n) } :=
  match Yuta.Typing.asSort ok w (Yuta.Typing.inferType ok w x) with
  | .yes n j => ⟨n,j⟩
  | .no bad => False.elim (bad h)

/-- The open terms use context indices after placement, not source names. -/
structure Repair (d : Sig) (g : Ctx) (t a b : Expr) where
  level : Nat
  source : Types d g a (univ level)
  target : Types d g b (univ level)
  body : Types d g t a

variable {D : Fams} {S : Scope} {site : Option YutaUsage.Grant}

def fromGap (T : Yuta.Admission.Table D) (w : Yuta.Typing.Formed D.sig S.ctx)
    (q : Gap D S t b site)
    (original : ∃ s h, Maps D.sig s S.ctx h ∧ q.requires s) :
    Repair D.sig S.ctx (S.at_ t) q.inferred q.expected :=
  let i := levelOf T.ready w _ q.formed
  let j := levelOf T.ready w _ q.annotation
  have same : i.val = j.val := by
    obtain ⟨s,h,μ,z,p,r⟩ := original
    have u := substitution T.ready.tidy i.property μ
    have v := substitution T.ready.tidy j.property μ
    rw [runUniv] at u v
    exact (typeUnique (multiType T.ready.tidy u p) (multiType T.ready.tidy v r)).levels
  ⟨i.val,i.property,by rw [same]; exact j.property,q.typed⟩

namespace Repair
variable (r : Repair d g t a b)

def witnessType := eqAt r.level a b
def term := repaired r.level t
def originalProof (s : Sub) := reflAt r.level (run s a)

theorem typed (ok : Tidy d) (w : Yuta.Typing.Formed d g) :
    Yuta.Typing.Formed d (⟨lin,r.witnessType⟩ :: g) ∧
    Types d (⟨lin,r.witnessType⟩ :: g) r.term (lift 1 b) :=
  ⟨.cons w (eqForm ok r.source r.target),repairedTyped ok r.body b r.level⟩

/-- Instantiation is well typed for any supplied witness. Reduction to the
old term is a separate assertion, proved for the canonical witness below. -/
theorem instantiate (ok : Tidy d) {s h e} (μ : Maps d s g h)
    (proof : Types d h e (run s r.witnessType)) :
    Types d h (run (Yuta.Metatheory.Sub.put s e) r.term) (run s b) := by
  unfold witnessType at proof
  rw [runEqAt] at proof
  simp only [term,repaired,move,ident,runApp,runLam,runUniv,runVar,snocLift]
  exact moveTyped proof (substitution ok r.body μ)

theorem roundtrip (ok : Tidy d) {s h} (μ : Maps d s g h) (p : Join (run s a) (run s b)) :
    let e := r.originalProof s
    let x := run (Yuta.Metatheory.Sub.put s e) r.term
    Types d h e (run s r.witnessType) ∧ Types d h x (run s b) ∧ Star x (run s t) := by
  have u := substitution ok r.source μ
  rw [runUniv] at u
  have proof := reflTyped ok u p
  have e : Types d h (r.originalProof s) (run s r.witnessType) := by
    unfold witnessType; rw [runEqAt]; exact proof
  exact ⟨e,r.instantiate ok μ e,restore s r.level a t⟩

end Repair
end Yuta.Admission.Interpolation

namespace Surface.Kernel.Diagnostic
open Yuta.Admission Yuta.Admission.Interpolation Yuta.Term Yuta.Metatheory Yuta.Typing
variable {d : Kernel} {name : String} {t a : Expr} (r : Diagnostic d name t a)

def repair :=
  let T := d.log.tabled.table.2
  fromGap T (r.obligation.built.stands T).formed r.obligation.gap (by
    obtain ⟨s,μ,p⟩ := r.original_satisfies
    exact ⟨s,_,μ.typed,p⟩)

theorem repair_correct :
    let o := r.obligation
    let S := Yuta.Admission.scope (o.before ++ ⟨r.mode,r.ty,none⟩ :: r.base)
    let U := Yuta.Admission.scope (o.before ++ ⟨r.mode,r.ty,some r.value⟩ :: r.base)
    let H := U.ctx
    let g := ⟨lin,r.repair.witnessType⟩ :: S.ctx
    Yuta.Typing.Formed d.fams.sig g ∧
    Types d.fams.sig g r.repair.term (lift 1 o.gap.expected) ∧
    ∃ s, Moved d.fams s S.ctx H ∧ S.map s H = U ∧
      Types d.fams.sig H (r.repair.originalProof s) (run s r.repair.witnessType) ∧
      Types d.fams.sig H (run (Yuta.Metatheory.Sub.put s (r.repair.originalProof s)) r.repair.term)
        (run s o.gap.expected) ∧
      Star (run (Yuta.Metatheory.Sub.put s (r.repair.originalProof s)) r.repair.term) (U.at_ o.body) := by
  let T := d.log.tabled.table.2
  obtain ⟨w,j⟩ := r.repair.typed T.ready.tidy (r.obligation.built.stands T).formed
  obtain ⟨s,μ,eq,p⟩ := r.obligation.realization (v := r.value) T (by
    rw [← r.original]
    exact ⟨d.module.built,by rw [← d.module.eq]; exact ((d.accepts_iff t a).mp r.accepted).2⟩)
  obtain ⟨e,x,red⟩ := r.repair.roundtrip T.ready.tidy μ.typed p
  refine ⟨w,j,s,μ,eq,e,x,?_⟩
  rw [← atMap (S := Yuta.Admission.scope (r.obligation.before ++ ⟨r.mode,r.ty,none⟩ :: r.base))
    s _ r.obligation.body,eq] at red
  exact red

end Surface.Kernel.Diagnostic
