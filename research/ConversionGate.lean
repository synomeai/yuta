import Candidate.Elaborate

/-! Preflight only. No extension of Has or of the checker. -/
namespace Yuta.Pilot.Gate
open Expr Conversion Checker

inductive Spine : Expr → Expr → Prop where
  | refl : Spine a a
  | step : Head a b → Spine b c → Spine a c

def Meet (a b : Expr) := ∃ z, Spine a z ∧ Spine b z

theorem Spine.path (p : Spine a b) : Path a b := by
  induction p with
  | refl => exact .refl
  | step h _ ih => exact .step (.head h) ih

theorem stable (p : Meet a b) (σ : Sub) : Meet (subst σ a) (subst σ b) := by
  have sub {x y} (s : Spine x y) : Spine (subst σ x) (subst σ y) := by
    induction s with
    | refl => exact .refl
    | step h _ ih => exact .step (h.sub σ) ih
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,sub l,sub r⟩

theorem contracts (p : Meet a b) (l : Has g a (.sort u) []) (r : Has g b (.sort u) []) :
    Allowed g param a u ↔ Allowed g param b u := by
  obtain ⟨_,x,y⟩ := p
  exact Elab.Join.allowed ⟨_,x.path,y.path⟩ l r

def Rigid (a : Expr) := ∀ {z}, Head a z → False

theorem fixed (h : Rigid a) (p : Spine a z) : a = z := by
  cases p with
  | refl => rfl
  | step s _ => exact (h s).elim

theorem rigidMeet (l : Rigid a) (r : Rigid b) (m : Meet a b) : a = b := by
  obtain ⟨_,x,y⟩ := m
  exact (fixed l x).trans (fixed r y).symm

theorem piRigid (p : Meet (.pi k b a t) (.pi j s f v)) :
    k = j ∧ b = s ∧ a = f ∧ t = v := by
  have h := rigidMeet (by intro _ w; cases w) (by intro _ w; cases w) p
  exact Expr.pi.inj h

theorem sigmaRigid (p : Meet (.sigma b s a t) (.sigma b' s' a' t')) :
    b = b' ∧ s = s' ∧ a = a' ∧ t = t' := by
  have h := rigidMeet (by intro _ w; cases w) (by intro _ w; cases w) p
  exact Expr.sigma.inj h

def arg : Binder := ⟨.erase,.unrestricted,⟨true,false⟩⟩
def lin : Binder := ⟨.exist,.linear,{}⟩
def N := Expr.const "Nat"
def U := Expr.sort (.type 0)
def aliasCode := Code.app (.lam .unrestricted arg (.sort (.type 0)) (.var 0)) .nat
def A := raw aliasCode

theorem formed : Accept [] A U :=
  check_sound (code := aliasCode) (fuel := 8) rfl

-- The domain in latent after substituting the identity family.
example : Meet N A := ⟨N,.refl,.step .beta .refl⟩
example : ¬ Meet (.pi .linear lin N A) (.pi .linear lin N N) := by
  intro m
  have e := (piRigid m).2.2.2
  contradiction

-- The wider R4 relation can also compute under a result binder.
example : Nonempty (Elab.Join (.pi .linear lin N A) (.pi .linear lin N N)) :=
  ⟨⟨_,.step (.result (.head .beta)) .refl,.refl⟩⟩

-- If conversion is only an argument check, (λx : A. x) n would
-- be given A, but its reduct n cannot have A under the old rules.
def ctx : Ctx := [(lin,N)]
def fn := Expr.lam lin A (.var 0)

theorem exactFn : Has ctx fn (.pi .unrestricted lin A A) [] := by
  have ok : Allowed ctx lin A (.type 0) := by
    exact ⟨.inl rfl, by intro h; contradiction,fun _ => ⟨by decide,.expand .beta .nat⟩⟩
  have f : Has ctx A U [] := by
    obtain ⟨_,d,h,p⟩ := formed
    have h' : Has [] A U [] := h.perm p
    exact h'.ren (h := ctx) (ρ := Nat.succ) (fun v => .there v)
  exact .lam f ok (f.ren (ρ := Nat.succ) (fun v => .there v)) (.var .here) (fun _ => rfl)

theorem exactInput : Has ctx (.var 0) N [0] := .var .here
theorem reduces : Head (.app fn (.var 0)) (.var 0) := .beta

theorem noRetype : ¬ Has ctx (.var 0) A d := by
  intro h
  generalize eg : ctx = g at h
  generalize et : A = t at h
  generalize ex : Expr.var 0 = e at h
  induction h <;> cases ex
  case var s =>
    subst_vars
    cases s
  case perm _ _ ih => exact ih eg et rfl

end Yuta.Pilot.Gate
