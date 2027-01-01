import Yuta.Surface_Parts
import Yuta.Kernel_Runs

/-! The closed module is a telescope consisting only of definitions.
Rebuild its substitution from the checked entries. Every earlier image
is already closed, including images of proofs used under binders. -/
namespace Surface.Reread
open Yuta.Term Yuta.Metatheory Yuta.Admission

private theorem scopedOfShift (t : Expr) :
    ∀ n, mapVars (shift 1) n t = t → Yuta.Admission.within n t = true := by
  induction t using Expr.rec (motive_2 := fun ts =>
      ∀ n, ts.map (mapVars (shift 1) n) = ts → withinAll n ts = true) with
  | var i =>
    intro n h
    simp only [mapVars,shift] at h
    split at h
    · simp [Yuta.Admission.within,‹i < n›]
    · simp only [Expr.var.injEq] at h; omega
  | nil | global | univ => intros; rfl
  | cons => simp_all [withinAll]
  | _ =>
    intro n h
    simp [mapVars] at h
    simp only [Yuta.Admission.within,Bool.and_eq_true]
    grind

private theorem scopedOfTyped {D t a} (h : _root_.Yuta.Typing.Types D [] t a) : Yuta.Admission.within 0 t = true :=
  scopedOfShift t 0 (show lift 1 t = t from
    (runShift 1 ▸ _root_.Yuta.Typing.typedFixed h (fun i => Expr.var (i+1)) (by simp) : lift 1 t = t))

private structure ClosedSpine (s : Sub) where
  sub : Sub
  eq : sub = s
  cells : List Cell
  reads : Yuta.Admission.Reads sub cells 0

private def spine {D : Yuta.Admission.Fams} : (is : List Yuta.Admission.Item) → Yuta.Admission.Built D is →
    Yuta.Admission.Whole is → ClosedSpine (scope is).sub
  | [],_,_ => ⟨Expr.var,rfl,[],by simp [Yuta.Admission.Reads]⟩
  | i::is,b,w =>
    have tail : Yuta.Admission.Built D is ∧ ItemOK D (scope is) i := by
      cases b with | cons a ok => exact ⟨a,ok⟩
    have rest : Yuta.Admission.Whole is := fun x m => w x (.tail _ m)
    let p := spine is tail.1 rest
    match e : i.body with
    | none => by have := w i (.head _); simp [e] at this
    | some t =>
      let u : Thunk Expr := .mk fun _ => placeFrom p.sub p.cells 0 t
      have eq : u.get = (scope is).at_ t :=
        (placeFromIs p.sub t p.cells 0 p.reads).trans (by rw [p.eq]; rfl)
      have sh : Yuta.Admission.within 0 u.get = true := by
        have typed := (tail.2.body t e).1
        rw [wholeCtx rest] at typed
        rw [eq]
        exact scopedOfTyped typed
      let cell : Cell := ⟨0,.mk fun _ => ⟨u.get,.pure true,sh.symm⟩,
        .pure (.make (.univ 0))⟩
      ⟨putLazy p.sub u,by rw [scope,Scope.add,e,putLazyIs,p.eq,eq]; rfl,
        cell::p.cells,by
          intro j c h
          cases j with
          | zero =>
            cases h
            exact ⟨Nat.le_refl _,(lift_zero _).symm⟩
          | succ j => exact p.reads j c h⟩

/-- An execution strategy for the exact substitution already in the kernel. -/
def entriesOf (d : Kernel) : {s : Sub // s = d.module.scope.sub} :=
  if h : d.isClosed then
    let p := spine d.module.items d.module.built (d.isClosed_iff.mp h)
    ⟨p.sub,by rw [p.eq,d.module.eq]⟩
  else ⟨d.module.scope.sub,rfl⟩

private def rescope {D : Yuta.Admission.Fams} (m : Yuta.Admission.Module D)
    (s : Sub) (e : s = m.scope.sub) : Yuta.Admission.Module D :=
  let scope := {m.scope with sub := s}
  have eq : scope = m.scope := by unfold scope; rw [e]
  ⟨m.items,scope,eq.trans m.eq,m.built,eq.symm ▸ m.known,m.entries,m.stored⟩

private theorem rescope_eq {D : Yuta.Admission.Fams} (m : Yuta.Admission.Module D)
    (s : Sub) (e : s = m.scope.sub) : rescope m s e = m := by
  subst s
  rfl

def shareEntries (d : Kernel) : Kernel :=
  let s := entriesOf d
  {d with module := rescope d.module s.val s.property}

theorem shareEntries_eq (d : Kernel) : shareEntries d = d := by
  unfold shareEntries
  dsimp only
  rw [rescope_eq]

#print axioms shareEntries_eq
end Surface.Reread
