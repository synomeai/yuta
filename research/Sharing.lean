import research.Congruence
import research.Context

/-! R4-H1. Sharing of a type, not promotion of an expression.
    Use these observations only with independent formation evidence. -/
namespace Yuta.Pilot.Sharing
open Expr RawEq

-- The param branch consults the published result contract of a type
-- or family. It never infers a capability from its implementation.
def permits (g : Ctx) : Key → Bool
  | .sort _ => true
  | .name c 0 => c == "Nat"
  | .pi calls _ => calls == .unrestricted
  | .sigma l r => l.usage == .unrestricted && r.usage == .unrestricted
  | .param i _ => (g[i]?.map fun p => p.1.requires.share).getD false
  | _ => false

def Structural (g : Ctx) (a : Expr) := ∃ k, key a = some k ∧ permits g k = true
def Share (g : Ctx) (a : Expr) := ∃ z, Path true a z ∧ Structural g z
def Transport (g : Ctx) (a : Expr) := ∃ z, Conv true a z ∧ Structural g z

variable {a b z : Expr} {g h : Ctx}

theorem Structural.path (p : Structural g a) (r : Path true a b) : Structural g b := by
  obtain ⟨k,w,h⟩ := p
  exact ⟨k,r.keyStable w,h⟩

-- A1 reducing to a structural witness and A2 closing such witnesses
-- under conversion agree, without normalizing the whole type.
theorem equivalent : Share g a ↔ Transport g a := by
  constructor
  · rintro ⟨z,p,w⟩
    exact ⟨z,⟨_,p,.refl⟩,w⟩
  · rintro ⟨z,⟨_,l,r⟩,w⟩
    exact ⟨_,l,w.path r⟩

theorem Share.move (p : Share g a) (eq : Conv true a b) : Share g b := by
  obtain ⟨z,w,r⟩ := equivalent.mp p
  exact equivalent.mpr ⟨z,eq.symm.trans w,r⟩

theorem invariant (eq : Conv true a b) : Share g a ↔ Share g b :=
  ⟨fun p => p.move eq,fun p => p.move eq.symm⟩

theorem visible (w : key a = some K) : Share g a ↔ permits g K = true := by
  constructor
  · rintro ⟨z,p,k,r,h⟩
    cases Option.some.inj ((p.keyStable w).symm.trans r)
    exact h
  · exact fun h => ⟨_,.refl,K,w,h⟩

theorem oneShot : ¬ Share g (.pi .linear param a b) := by
  rw [visible (K := .pi .linear param) rfl]
  simp [permits]

theorem sigma : Share g (.sigma l r a b) ↔
    l.usage = .unrestricted ∧ r.usage = .unrestricted := by
  rw [visible (K := .sigma l r) rfl]
  simp [permits]

theorem sameContracts (p : ∀ i : Nat, g[i]?.map Prod.fst = h[i]?.map Prod.fst)
    (q : Share g a) : Share h a := by
  obtain ⟨z,r,k,e,v⟩ := q
  refine ⟨z,r,k,e,?_⟩
  cases k with
  | param i _ =>
    have w := p i
    cases l : g[i]? <;> cases t : h[i]? <;> simp [permits,l,t] at w v ⊢
    rw [← w]; exact v
  | name c arity => cases arity <;> simp_all [permits]
  | _ => exact v

-- Trusted input at the boundary is a typed expression. A positive
-- observation alone is not a typing proof.
structure CheckedShare (g : Ctx) (a : Expr) : Prop where
  wf : R4.WF g
  form : R4.Form g a
  share : Share g a

theorem CheckedShare.change (p : CheckedShare g a) (r : R4.Context.Same g h)
    (ty : R4.Form h b) (eq : Conv true a b) : CheckedShare h b :=
  ⟨r.right,ty,sameContracts r.rel.lookup (p.share.move eq)⟩

-- Head evaluator: descend only through function and scrutinee positions.
def step : (a : Expr) → Option {b // Par true a b}
  | .app (.lam _ _ _) _ => some ⟨_,.beta (.refl _) (.refl _)⟩
  | .app f _ => do
    let p ← step f
    return ⟨_,.app p.property (.refl _)⟩
  | .unpack (.pair _ _ _) _ => some ⟨_,.split rfl (.refl _) (.refl _) (.refl _)⟩
  | .unpack x _ => do
    let p ← step x
    return ⟨_,.unpack p.property (.refl _)⟩
  | _ => none

-- none denotes an inconclusive result, never a negative proof.
def observe (fuel : Nat) (g : Ctx) (a : Expr) : Option Bool :=
  match key a with
  | some k => some (permits g k)
  | none =>
    match fuel, step a with
    | k+1, some p => observe k g p.val
    | _, _ => none

theorem exactWhenKnown (q : observe fuel g a = some result) :
    Share g a ↔ result = true := by
  induction fuel generalizing a with
  | zero =>
    unfold observe at q
    split at q
    · cases q; exact visible (by assumption)
    · contradiction
  | succ k ih =>
    unfold observe at q
    split at q
    · cases q; exact visible (by assumption)
    · cases h : step a with
      | none => simp [h] at q
      | some p =>
        simp [h] at q
        exact (invariant p.property.conv).trans (ih q)

-- For an abstract provider, after substitution the remaining obligation
-- is exactly the instantiated result, not the provider's calling mode.
theorem atAlias (p : Conv true a z) (σ : Sub) :
    Share h (subst σ a) ↔ Share h (subst σ z) := invariant (p.sub σ)

theorem familyResult (p : Conv true a (.app (.var i) x)) (σ : Sub) :
    Share h (subst σ a) ↔ Share h (.app (σ i) (subst σ x)) := atAlias p σ

-- For the concrete heads admitted above, substitution cannot change
-- the decision. For abstract heads require the contract at actual uses.
theorem substOfSupply (σ : Sub) (p : Share g a)
    (supply : ∀ z i arity, Path true a z → key z = some (.param i arity) →
      permits g (.param i arity) = true → Share h (subst σ z)) :
    Share h (subst σ a) := by
  obtain ⟨z,r,k,w,ok⟩ := p
  apply (atAlias (h := h) (z := z) (a := a) ⟨_,r,.refl⟩ σ).mpr
  cases k with
  | param i arity => exact supply z i arity r w ok
  | name c arity =>
    cases arity with
    | succ => contradiction
    | zero =>
      cases z <;> simp [key] at w
      · subst_vars; exact ⟨_,.refl,.name _ 0,rfl,ok⟩
      · unfold push at w; split at w <;> simp at w
  | sort level =>
    cases z <;> simp [key] at w
    · exact ⟨_,.refl,.sort _,rfl,rfl⟩
    · unfold push at w; split at w <;> simp at w
  | pi k b =>
    cases z <;> simp [key] at w
    · obtain ⟨rfl,rfl⟩ := w; exact ⟨_,.refl,.pi _ _,rfl,ok⟩
    · unfold push at w; split at w <;> simp at w
  | sigma l d =>
    cases z <;> simp [key] at w
    · unfold push at w; split at w <;> simp at w
    · obtain ⟨rfl,rfl⟩ := w; exact ⟨_,.refl,.sigma _ _,rfl,ok⟩
  | _ => contradiction

end Yuta.Pilot.Sharing
