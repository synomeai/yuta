import Yuta.Surface.Parts
import Yuta.Surface.Runs

/-! The closed module is a telescope consisting only of definitions.
Rebuild its substitution from the checked entries. Every earlier image
is already closed, including images of proofs used under binders. -/
namespace Surface.Reread
open UK2 UK3 OneContext

private theorem scopedOfShift (t : Expr) :
    ∀ n, mapVars (shift 1) n t = t → OneContext.within n t = true := by
  induction t using Expr.rec (motive_2 := fun ts =>
      ∀ n, ts.map (mapVars (shift 1) n) = ts → withinAll n ts = true) with
  | var i =>
    intro n h
    simp only [mapVars,shift] at h
    split at h
    · simp [OneContext.within,‹i < n›]
    · simp only [Expr.var.injEq] at h; omega
  | nil | global | univ => intros; rfl
  | cons => simp_all [withinAll]
  | _ =>
    intro n h
    simp [mapVars] at h
    simp only [OneContext.within,Bool.and_eq_true]
    grind

private theorem scopedOfTyped {D t a} (h : _root_.Param.Types D [] t a) : OneContext.within 0 t = true :=
  scopedOfShift t 0 (show lift 1 t = t from
    (runShift 1 ▸ _root_.Param.typedFixed h (fun i => Expr.var (i+1)) (by simp) : lift 1 t = t))

private structure ClosedSpine (s : Sub) where
  sub : Sub
  eq : sub = s
  cells : List Cell
  reads : OneContext.Reads sub cells 0

private def spine {D : OneContext.Fams} : (is : List OneContext.Item) → OneContext.Built D is →
    OneContext.Whole is → ClosedSpine (scope is).sub
  | [],_,_ => ⟨Expr.var,rfl,[],by simp [OneContext.Reads]⟩
  | i::is,b,w =>
    have tail : OneContext.Built D is ∧ ItemOK D (scope is) i := by
      cases b with | cons a ok => exact ⟨a,ok⟩
    have rest : OneContext.Whole is := fun x m => w x (.tail _ m)
    let p := spine is tail.1 rest
    match e : i.body with
    | none => by have := w i (.head _); simp [e] at this
    | some t =>
      let u : Thunk Expr := .mk fun _ => placeFrom p.sub p.cells 0 t
      have eq : u.get = (scope is).at_ t :=
        (placeFromIs p.sub t p.cells 0 p.reads).trans (by rw [p.eq]; rfl)
      have sh : OneContext.within 0 u.get = true := by
        have typed := (tail.2.body t e).1
        rw [wholeCtx rest] at typed
        rw [eq]
        exact scopedOfTyped typed
      let cell : Cell := ⟨0,.mk fun _ => ⟨u.get,true,fun _ => sh⟩,
        .pure ⟨.univ 0,true,fun _ => rfl⟩,sh.symm⟩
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
  if h : d.module.items.all (·.body.isSome) = true then
    let p := spine d.module.items d.module.built (List.all_eq_true.mp h)
    ⟨p.sub,by rw [p.eq,d.module.eq]⟩
  else ⟨d.module.scope.sub,rfl⟩

private def rescope {D : OneContext.Fams} (m : OneContext.Module D)
    (s : Sub) (e : s = m.scope.sub) : OneContext.Module D :=
  let scope := {m.scope with sub := s}
  have eq : scope = m.scope := by unfold scope; rw [e]
  ⟨m.items,scope,eq.trans m.eq,m.built,eq.symm ▸ m.known⟩

private theorem rescope_eq {D : OneContext.Fams} (m : OneContext.Module D)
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

attribute [local csimp] UK2.Shared.comparison_eq

private def sameBodies : List OneContext.Item → List OneContext.Item → Bool
  | [],[] => true
  | i::is,j::js => i.body == j.body && sameBodies is js
  | _,_ => false

/-- Only the bodies, including the positions of holes, determine the substitution. -/
private theorem sameSub (xs ys : List OneContext.Item) (h : sameBodies xs ys = true) :
    (scope xs).sub = (scope ys).sub := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [sameBodies]
  | cons i is ih =>
    cases ys with
    | nil => contradiction
    | cons j js =>
      simp only [sameBodies,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨b,t⟩ := h
      cases u : j.body <;> simp [scope,Scope.add,b,u,Scope.bind,Scope.put,Scope.at_,ih js t]

/-- A single part may already have computed the entire linked substitution. -/
def validationKernel (b : Built) : Kernel :=
  let d := b.world.env.kernel
  match b.parts with
  | [p] =>
    let m := p.part.world.env.kernel.module
    if h : sameBodies m.items d.module.items then
      have e : m.scope.sub = d.module.scope.sub := by
        rw [m.eq,d.module.eq]
        exact sameSub _ _ h
      {d with module := rescope d.module m.scope.sub e}
    else shareEntries d
  | _ => shareEntries d

theorem validationKernel_eq (b : Built) : validationKernel b = b.world.env.kernel := by
  unfold validationKernel
  split <;> simp only [shareEntries_eq]
  split <;> simp [rescope_eq]

#print axioms shareEntries_eq
end Surface.Reread
