import Yuta.Kernel.Runs
import Yuta.Surface.Free

/-! Proof-producing simplification of placed terms before linking.
A plan promises reduction after every typed closing substitution. Its output
is not an open source term and must not replace the original usage check. -/
namespace Yuta.Admission.Free
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing Interpolation
variable {D : Fams} {g : Ctx} {t a b : Expr}

structure Plan (D : Fams) (g : Ctx) (t : Expr) where
  out : Expr
  reduces : ∀ s, Maps D.sig s g [] → Star (run s t) (run s out)

def Plan.keep (t : Expr) : Plan D g t := ⟨t,fun _ _ => .refl⟩

def Plan.app {f x : Expr} (p : Plan D g f) (q : Plan D g x) : Plan D g (.app f x) :=
  ⟨.app p.out q.out,fun s μ => by
    rw [runApp,runApp]; exact Compute.starApp (p.reduces s μ) (q.reduces s μ)⟩

/-- Universal in the two arguments, even when the function itself is not yet known. -/
def ReturnsLast (D : Fams) (g : Ctx) (f : Expr) : Prop :=
  ∀ s, Maps D.sig s g [] → ∀ P x, Star (app (app (run s f) P) x) x

private def detects (T : Tabled D) (w : Yuta.Typing.Formed D.sig g) (f : Expr) :
    Option (PLift (ReturnsLast D g f)) := do
  let .yes ty j _ := Yuta.Typing.inferType T.table.2.ready w f | none
  let K := T.table.1
  let cl := T.table.2.closed
  match ht : ty with
  | .pi k .index (.univ l) (.pi k' m (.var 0) (.var 1)) =>
    return ⟨by
      intro s μ P x
      rw [ht] at j
      have p := substitution K.tidy j μ
      simp only [runPi,runUniv,runVar,up,lift,mapVars] at p
      exact polyErase K cl (k := k) (k' := k') (m := m) (l := l) p P x⟩
  | .pi .once .index (.pi .many .index (.univ l) _) (.pi .once _ (.app (.var 0) A) (.app (.var 1) B)) =>
    let left := subst [univ 0] A
    let right := subst [univ 0,univ 0] B
    let .isTrue same := Yuta.Term.Shared.exprEq ty (eqAt l left right) | none
    let .isTrue src := against K.ready w (a := univ l) ⟨_,Yuta.Typing.Derivation.univ⟩ (Yuta.Typing.inferType T.table.2.ready w left) | none
    return ⟨by
      intro s μ P x
      have p := substitution K.tidy (show Types D.sig g f (eqAt l left right) from same ▸ j) μ
      have h := substitution K.tidy src μ
      rw [runUniv] at h
      rw [runEqAt] at p
      exact erase K cl h p P x⟩
  | _ => none

private def shortcut (T : Tabled D) (w : Yuta.Typing.Formed D.sig g) {x : Expr}
    (q : Plan D g x) : (f : Expr) → Option (Plan D g (app f x))
  | .app p _ => do
    let h ← detects T w p
    return ⟨q.out,fun s μ => by
      rw [runApp,runApp]
      exact (h.down s μ _ _).trans (q.reduces s μ)⟩
  | _ => none

/-- Search the application tree. A head is discarded only with evidence
for its full type. Do not descend under binders with open runtime arguments. -/
def optimize (T : Tabled D) (w : Yuta.Typing.Formed D.sig g) : (x : Expr) → Plan D g x
  | .app f x =>
    let q := optimize T w x
    match shortcut T w q f with
    | some h => h
    | none => (optimize T w f).app q
  | x => .keep x

theorem Plan.typed (p : Plan D g t) (T : Tabled D) (j : Types D.sig g t a)
    {s} (μ : Maps D.sig s g []) : Types D.sig [] (run s p.out) (run s a) :=
  multiType T.table.1.tidy (substitution T.table.1.tidy j μ) (p.reduces s μ)

theorem Plan.sameNF (p : Plan D g t) (T : Tabled D) (j : Types D.sig g t a)
    {s} (μ : Maps D.sig s g []) :
    Yuta.Decision.Total.nf (run s t) (strong T.table.1 .nil (substitution T.table.1.tidy j μ)) =
    Yuta.Decision.Total.nf (run s p.out) (strong T.table.1 .nil (p.typed T j μ)) := by
  obtain ⟨r,n⟩ := Yuta.Decision.Total.reaches (strong T.table.1 .nil (substitution T.table.1.tidy j μ))
  obtain ⟨q,k⟩ := Yuta.Decision.Total.reaches (strong T.table.1 .nil (p.typed T j μ))
  obtain ⟨_,l,h⟩ := confluence r ((p.reduces s μ).trans q)
  exact (Compute.starSettled l n).trans (Compute.starSettled h k).symm

open Surface.Machine in
theorem Plan.sameView (p : Plan D g t) (T : Tabled D) (j : Types D.sig g t a)
    {s} (μ : Maps D.sig s g []) {v u}
    (before : Holds D true v (run s t)) (after : Holds D true u (run s p.out))
    (n : Nat) (b : Yuta.Observation.View) :
    viewAt (families D.sig) n v = .ok b ↔ viewAt (families D.sig) n u = .ok b :=
  before.sameView after (strong T.table.1 .nil (substitution T.table.1.tidy j μ))
    (p.reduces s μ).join n b


/-- Keep the original checked term. A linear proof is still owed by the
linker even when its call has disappeared from the candidate. -/
structure Checked (D : Fams) (S : Scope) (t a : Expr) where
  input : CheckedTerm D S t a
  plan : Plan D S.ctx (S.at_ t)

theorem Checked.afterLink {S : Scope} {xs : List Item}
    (c : Checked D S t a) (T : Tabled D) (built : Built D xs)
    (full : Whole xs) (link : Follows D S (scope xs)) :
    ∃ s, Moved D s S.ctx (scope xs).ctx ∧
      Star ((scope xs).at_ t) (run s c.plan.out) ∧
      Types D.sig (scope xs).ctx (run s c.plan.out) ((scope xs).at_ a) ∧
      Shown D (scope xs).ctx (run s c.plan.out) ∧
      ∃ w, Spends (flat D.sig) (scope xs).ctx (run s c.plan.out) w ∧
        Budget (Yuta.Typing.frame D.sig (scope xs).ctx) w := by
  obtain ⟨s,m,e,_⟩ := link.realizes t a
  have μ := m.typed
  rw [wholeCtx full] at μ
  have r := c.plan.reduces s μ
  rw [e] at r
  exact ⟨s,m,r,Built.safe T.table.2 built (link.term T.table.2.ready c.input.2.2.choose_spec) r⟩


/-- Track the actual substitution, including every partial filling. -/
theorem realize {xs ys : List Item} (T : Yuta.Admission.Table D) (b : Built D xs)
    (f : Filling D xs ys) :
    Built D ys ∧ ∃ s, Maps D.sig s (scope xs).ctx (scope ys).ctx ∧
      ∀ x, run s ((scope xs).at_ x) = (scope ys).at_ x := by
  induction f with
  | refl => exact ⟨b,Expr.var,fun i _ e => by rw [idRun]; exact .var e,
      fun _ => by rw [idRun]; rfl⟩
  | step body _ ih =>
    obtain ⟨built,r,prev,h⟩ := ih
    obtain ⟨next,link⟩ := built.fill T body
    have aux := fun {S U : Scope} (w : Follows D S U) =>
      show ∃ s, Maps D.sig s S.ctx U.ctx ∧ ∀ x, run s (S.at_ x) = U.at_ x from by
        cases w with
        | mk m => exact ⟨_,m.typed,fun x => (atMap ..).symm⟩
    obtain ⟨s,μ,e⟩ := aux link
    refine ⟨next,run s ∘ r,fun i c hit => ?_,fun x => ?_⟩
    · rw [← runRun]
      exact substitution T.ready.tidy (prev i c hit) μ
    · rw [← runRun,h,e]

theorem Checked.afterFilling {xs ys : List Item} (c : Checked D (scope xs) t a)
    (T : Tabled D) (b : Built D xs) (f : Filling D xs ys) (full : Whole ys) :
    ∃ s, Maps D.sig s (scope xs).ctx [] ∧
      (∀ x, run s ((scope xs).at_ x) = (scope ys).at_ x) ∧
      Star ((scope ys).at_ t) (run s c.plan.out) ∧
      Types D.sig (scope ys).ctx (run s c.plan.out) ((scope ys).at_ a) ∧
      Shown D (scope ys).ctx (run s c.plan.out) ∧
      ∃ w, Spends (flat D.sig) (scope ys).ctx (run s c.plan.out) w ∧
        Budget (Yuta.Typing.frame D.sig (scope ys).ctx) w := by
  obtain ⟨built,s,μ,h⟩ := realize T.table.2 b f
  rw [wholeCtx full] at μ
  have r := c.plan.reduces s μ
  rw [h] at r
  have j := (f.term T.table.2 b c.input.2.2.choose_spec).2
  exact ⟨s,μ,h,r,built.safe T.table.2 j r⟩

end Yuta.Admission.Free

namespace Surface.Kernel
open Yuta.Admission Yuta.Term

def optimize? (d : Kernel) (t a : Expr) :
    Option (Free.Checked d.fams d.module.scope (d.entry t) (d.entry a)) :=
  if h : d.accepts t a then
    some ⟨((d.accepts_iff t a).mp h).2,
      Free.optimize d.log.tabled d.module.known.formed (d.module.scope.at_ (d.entry t))⟩
  else none

end Surface.Kernel
