import research.ReuseBoundary

/-! K4b experiment. One external provider, then a pure continuation. -/
namespace Yuta.K2.Conv.Acquisition
open Mixed K1 ReuseBoundary

-- A visible many lambda is a reusable image even in an open context.
-- A variable of the same type need not have this property.
theorem manyImage {Γ : Ctx n} {A : Term n} {t : Term (n+1)}
    {d : Demand n} {p : Plan n}
    (f : Flow Γ (.lam .many b A t) d p) (vis : Visible (modes Γ) d) :
    Fits (modes Γ) .reuse d := liveIff.mpr (f.retained vis)

-- No accepted application can feed a linear dependency directly to a
-- reusable argument, regardless of aliases or the conversion budget.
theorem reusableArgument {Γ : Ctx n} {f F x T A : Term n} {B : Term (n+1)}
    {p q : Plan n} {v : Demand n}
    (a : Accepted Γ (.app f x) T p) (ty : Typed Γ f F)
    (expose : Path F (.pi k b A B)) (many : (hi b).get 0 = .many)
    (img : Flow Γ x v q) : Dup (modes Γ) v := by
  obtain ⟨_,h,ok⟩ := a.use
  cases h with
  | app g path _ r =>
    have mode := (expose.asJoin.symm.trans ((ty.unique g).trans path.asJoin)).contracts.2
    obtain ⟨rfl,_⟩ := r.unique img
    rw [mode] at many
    exact argumentDup many (consumptionUpper ok.2)

-- The acquisition and its old resource context do not occur in the body.
-- The source witness is a closed lambda, not merely arbitrary generated Code.
structure Delivered (A : Term 0) (x : Term 0) (c : Code 0) : Prop where
  value : ∃ k b D t, x = .lam k b D t
  certificate : ∃ X p, Join X A ∧ Accepted .nil x X p ∧ emit (layout .nil) p = some c

def receive (A : Term 0) := Ctx.bind .nil .reuse A

theorem handoff {A x : Term 0} {c : Code 0} {t T : Term 1} {p : Plan 1} {body : Code 1}
    (a : Delivered A x c) (h : Accepted (receive A) t T p)
    (e : emit (layout (receive A)) p = some body) :
    Share A ∧ ∃ U q, Join U (inst T x) ∧ Accepted .nil (inst t x) U q ∧
      emit (layout .nil) q = some (body.replace (fun _ => c)) := by
  have share : Share A := by cases h.context with | bind _ _ _ s => exact s
  obtain ⟨X,r,j,hx,ex⟩ := a.certificate
  obtain ⟨v,sx⟩ := summary_iff.mp hx
  obtain ⟨_,st⟩ := summary_iff.mp h
  have fit : Fits (modes .nil) .reuse v :=
    liveIff.mpr ((repeat_iff _ _).mpr (fun i => Fin.elim0 i))
  obtain ⟨_,eq,s⟩ := ReuseBoundary.insert st sx.typed j sx.flow fit
  refine ⟨share,_,_,eq,summary_iff.mpr ⟨_,s⟩,emitSub e ?_⟩
  intro i _ _
  have hi : i = 0 := by omega
  subst i
  exact ex

-- A single external slot. Direct takes a seed, callback takes a continuation.
-- Both return the same closed value to their consumer. Count invocations,
-- including illegal repeated ones, rather than assuming linearity.
inductive API where | direct | callback

def tick (api : API) (v : Code 1) : Code 1 → Option (Nat × Code 1)
  | .app (.var _) arg => some (1, match api with
    | .direct => v
    | .callback => .app arg v)
  | .app (.lam body) arg => some (0,body.replace (Fin.cases arg Code.var))
  | .app f x => (tick api v f).map fun (n,g) => (n,.app g x)
  | _ => none

def observe (api : API) (v : Code 1) : Nat → Code 1 → Option (Nat × Code 1)
  | 0, _ => none
  | fuel+1, t =>
    match tick api v t with
    | none => some (0,t)
    | some (n,u) => (observe api v fuel u).map fun (m,z) => (n+m,z)

-- Mirror this run in the observable one-slot machine: weakening closed code
-- leaves the provider unreachable, even under further beta steps.
theorem renameReplace {n m l r : Nat} (t : Code n) (a : Ren n m) (b : Ren l r)
    (s : Fin n → Code l) (u : Fin m → Code r)
    (w : ∀ i, (s i).rename b = u (a i)) :
    (t.replace s).rename b = (t.rename a).replace u := by
  induction t generalizing m l r with
  | var i => exact w i
  | app _ _ left right => simp [Code.replace,Code.rename,left a b s u w,right a b s u w]
  | lam t ih =>
    simp only [Code.replace,Code.rename]
    apply congrArg Code.lam
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [up,Fin.cases_succ,← w i]
      have comp {n m l : Nat} (t : Code n) (f : Ren n m) (g : Ren m l) :
          (t.rename f).rename g = t.rename (g ∘ f) := by
        induction t generalizing m l with
        | var => rfl
        | app _ _ a b => simp [Code.rename,a,b]
        | lam _ ih => simp only [Code.rename,ih,up_comp]
      rw [comp,comp]; rfl

theorem tickPure (api : API) (v : Code 1) (t : Code 0) :
    tick api v (t.rename Fin.succ) = t.step.map (fun z => (0,z.rename Fin.succ)) := by
  match t with
  | .var i => exact Fin.elim0 i
  | .lam _ => simp [Code.rename,tick,Code.step]
  | .app (.var i) _ => exact Fin.elim0 i
  | .app (.lam body) x =>
    simp only [Code.rename,tick,Code.step,Option.map_some]
    congr 2
    symm
    apply renameReplace
    intro i
    cases i using Fin.cases <;> rfl
  | .app (.app f y) x =>
    have ih := tickPure api v (.app f y)
    simp only [Code.rename] at ih
    have outer : ((f.app y).app x).step = (f.app y).step.map (fun g => g.app x) := by rw [Code.step]; simp
    rw [Code.rename,Code.rename,tick,ih,outer]
    cases (f.app y).step <;> rfl
    all_goals simp

theorem observePure (api : API) (v : Code 1) (t : Code 0) (fuel : Nat) :
    observe api v (fuel+1) (t.rename Fin.succ) =
      (t.run fuel).map (fun z => (0,z.rename Fin.succ)) := by
  induction fuel generalizing t with
  | zero => rw [observe,tickPure,Code.run]; cases t.step <;> rfl
  | succ fuel ih =>
    rw [observe,tickPure,Code.run]
    cases t.step with
    | none => rfl
    | some u =>
      simp only [Option.map_some,ih]
      cases u.run fuel <;> rfl


private theorem closeBody (body : Code 1) (v : Code 0) : (body.replace (fun _ => v)).rename Fin.succ =
      (body.rename (up Fin.succ)).replace (Fin.cases (v.rename Fin.succ) Code.var) := by
    have h := renameReplace body (up Fin.succ) Fin.succ (fun _ => v)
      (Fin.cases (v.rename Fin.succ) Code.var)
      (by intro i; have : i = 0 := by omega
          subst i
          rfl)
    exact h

-- Count the external event in the same machine that can count zero or two.
theorem callbackOnce (body : Code 1) (v : Code 0) (fuel : Nat) :
    observe .callback (v.rename Fin.succ) (fuel+3) (.app (.var 0) (.lam (body.rename (up Fin.succ)))) =
      ((body.replace (fun _ => v)).run fuel).map (fun z => (1,z.rename Fin.succ)) := by
  have eq := closeBody body v
  rw [observe,tick]
  simp only
  rw [observe,tick]
  simp only
  rw [← eq,observePure]
  cases (body.replace (fun _ => v)).run fuel <;> rfl

-- One strict step on the argument, then ordinary weak-head evaluation.
-- Restricted to the direct primitive and a pre-evaluated seed.
def strictRequest (v seed body : Code 1) (fuel : Nat) : Option (Nat × Code 1) := do
  let (n,x) ← tick .direct v (.app (.var 0) seed)
  let (m,r) ← observe .direct v fuel (.app (.lam (body.rename (up Fin.succ))) x)
  return (n+m,r)

theorem strictOnce (body seed : Code 1) (v : Code 0) (fuel : Nat) :
    strictRequest (v.rename Fin.succ) seed body (fuel+2) =
      ((body.replace (fun _ => v)).run fuel).map (fun z => (1,z.rename Fin.succ)) := by
  have eq := closeBody body v
  unfold strictRequest
  rw [tick]
  simp only [Option.bind_eq_bind,Option.bind]
  rw [observe,tick]
  simp only
  rw [← eq,observePure]
  cases (body.replace (fun _ => v)).run fuel <;> rfl

-- The two interfaces agree even on fuel exhaustion after the initial event.
theorem sameRun (body seed : Code 1) (v : Code 0) (fuel : Nat) :
    strictRequest (v.rename Fin.succ) seed body (fuel+2) =
    observe .callback (v.rename Fin.succ) (fuel+3)
      (.app (.var 0) (.lam (body.rename (up Fin.succ)))) := by
  rw [strictOnce,callbackOnce]

end Yuta.K2.Conv.Acquisition
