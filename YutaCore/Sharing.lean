import YutaCore.Formation

/-! Structural permissions from the core review. They matter inside types,
even where the enclosing term contributes no demand. -/
namespace YutaCore
variable {n m : Nat}

def PassMode.many : PassMode → Bool
  | .reuse | .ghostReuse => true
  | _ => false

def unrestricted : Mode → Bool
  | .index => true
  | .pass b => PassMode.many b

def shareable {n : Nat} : Term n → Bool
  | .univ _ | .pi .many .. => true
  | .sigma b c .. => unrestricted b && unrestricted c
  | _ => false

section
variable {a b : Term n}

theorem sharePath (p : Path a b) (ok : shareable a = true) : shareable b = true := by
  induction p with
  | trans _ _ l r => exact r (l ok)
  | @pi _ _ _ _ _ k _ _ _ _ _ => cases k <;> exact ok
  | _ => first | exact ok | contradiction

def CanShare (a : Term n) := ∃ z, Path a z ∧ shareable z = true

theorem moveShare (p : Join a b) (ok : CanShare a) : CanShare b := by
  obtain ⟨_,x,y⟩ := p
  obtain ⟨_,u,h⟩ := ok
  obtain ⟨_,l,r⟩ := confluence x u
  exact ⟨_,y.trans l,sharePath r h⟩

end
def Allows (b : Mode) (a : Term n) : Prop :=
  match b with
  | .index => True
  | .pass u => PassMode.many u = true → CanShare a

def Valid : {n : Nat} → Term n → Prop
  | _, .univ _ | _, .var _ => True
  | _, .lam _ b a t | _, .pi _ b a t => Allows b a ∧ Valid a ∧ Valid t
  | _, .app f x => Valid f ∧ Valid x
  | _, .sigma b c a t => Allows b a ∧ Allows c t ∧ Valid a ∧ Valid t
  | _, .pack s x y | _, .split s x y => Valid s ∧ Valid x ∧ Valid y

theorem allowsSub {a : Term n} {b : Mode} (h : Allows b a) (s : Sub n m) :
    Allows b (sub s a) := by
  cases b with
  | index => trivial
  | pass u =>
    intro hu
    obtain ⟨z,r,k⟩ := h hu
    exact ⟨_,r.subst s,by cases z <;> first | exact k | contradiction | (rename_i c _ _ _; cases c <;> exact k)⟩

theorem allowsRen {a : Term n} {b : Mode} (h : Allows b a) (r : Ren n m) :
    Allows b (ren r a) := by
  cases b with
  | index => trivial
  | pass u =>
    intro hu
    obtain ⟨z,p,k⟩ := h hu
    exact ⟨_,p.rename r,by cases z <;> first | exact k | contradiction | (rename_i c _ _ _; cases c <;> exact k)⟩

theorem validRen {t : Term n} (v : Valid t) (r : Ren n m) : Valid (ren r t) := by
  induction t generalizing m <;> simp only [Valid,ren] at * <;>
    solve | trivial | grind [allowsRen]

theorem liftValid {s : Sub n m} (ok : ∀ i, Valid (s i)) : ∀ i, Valid (under s i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact True.intro
  | succ i => exact validRen (ok i) Fin.succ

theorem validSub {t : Term n} (v : Valid t) {s : Sub n m}
    (ok : ∀ i, Valid (s i)) : Valid (sub s t) := by
  induction t generalizing m <;> simp only [Valid,sub] at *
  case var i => exact ok i
  case lam ih jh | pi ih jh =>
    exact ⟨allowsSub v.1 _,ih v.2.1 ok,jh v.2.2 (liftValid ok)⟩
  case app ih jh => exact ⟨ih v.1 ok,jh v.2 ok⟩
  case sigma ih jh =>
    exact ⟨allowsSub v.1 _,allowsSub v.2.1 _,ih v.2.2.1 ok,jh v.2.2.2 (liftValid ok)⟩
  case pack ih jh kh => exact ⟨ih v.1 ok,jh v.2.1 ok,kh v.2.2 ok⟩
  case split ih jh kh =>
    exact ⟨ih v.1 ok,jh v.2.1 (liftValid ok),kh v.2.2 (liftValid (liftValid ok))⟩

theorem allowsPath {a b : Term n} {u : Mode} (h : Allows u a)
    (p : Path a b) : Allows u b := by
  cases u with
  | index => trivial
  | pass _ => exact fun hu => moveShare p.join (h hu)

theorem validSingle {x : Term n} (v : Valid x) : ∀ i, Valid (single x i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact v
  | succ => exact True.intro

-- Includes reduction beneath binders. Claims only structural share permission.
theorem validPath {t u : Term n} (p : Path t u) (h : Valid t) : Valid u := by
  induction p with
  | refl => exact h
  | trans _ _ l r => exact r (l h)
  | pi a _ l r | lam a _ l r =>
    simp only [Valid] at h ⊢
    exact ⟨allowsPath h.1 a,l h.2.1,r h.2.2⟩
  | app _ _ l r =>
    simp only [Valid] at h ⊢
    exact ⟨l h.1,r h.2⟩
  | sigma a b l r =>
    simp only [Valid] at h ⊢
    exact ⟨allowsPath h.1 a,allowsPath h.2.1 b,l h.2.2.1,r h.2.2.2⟩
  | pack _ _ _ l r s | split _ _ _ l r s =>
    simp only [Valid] at h ⊢
    exact ⟨l h.1,r h.2.1,s h.2.2⟩
  | beta =>
    simp only [Valid] at h
    exact validSub h.1.2.2 (validSingle h.2)
  | openPair =>
    simp only [Valid] at h
    apply validSub h.2.2
    intro i
    cases i using Fin.cases with
    | zero => exact h.1.2.2
    | succ j => exact validSingle h.1.2.1 j

/-- Every declared type must itself have valid internal contracts. -/
inductive ValidCtx : {n : Nat} → Ctx n → Prop where
  | nil : ValidCtx .nil
  | bind : ValidCtx Γ → Valid A → Allows b A → ValidCtx (.bind Γ b A)

end YutaCore
