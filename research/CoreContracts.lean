import K10.Zero.Rescan

namespace Yuta.CoreReview
open K10 K10.Z K10.Z.Conv
variable {n m : Nat}

-- A logical counterpart to the bounded contracts check.
def Allows (b : Mode) (a : Term n) : Prop :=
  match b with
  | .index => True
  | .pass u => K7.many u = true → CanShare a

def Valid : {n : Nat} → Term n → Prop
  | _, .univ _ | _, .var _ => True
  | _, .lam _ b a t | _, .pi _ b a t => Allows b a ∧ Valid a ∧ Valid t
  | _, .app f x => Valid f ∧ Valid x
  | _, .sigma b c a t => Allows b a ∧ Allows c t ∧ Valid a ∧ Valid t
  | _, .pack s x y | _, .split s x y => Valid s ∧ Valid x ∧ Valid y

theorem allowsOfCheck {a : Term n} {b : Mode} (e : permits b a = true) : Allows b a := by
  cases b with
  | index | copied => trivial
  | pass u =>
    intro h
    exact ⟨norm a,reduces 64 a,by simpa [permits,h] using e⟩

theorem checkedValid {t : Term n} (ok : contracts t = true) : Valid t := by
  induction t <;> simp only [Valid,contracts,Bool.and_eq_true] at * <;>
    solve | trivial | grind [allowsOfCheck]

theorem allowsSub {a : Term n} {b : Mode} (h : Allows b a) (s : Sub n m) :
    Allows b (sub s a) := by
  cases b with
  | index | copied => trivial
  | pass u =>
    intro hu
    obtain ⟨z,r,k⟩ := h hu
    exact ⟨_,r.subst s,by cases z <;> first | exact k | contradiction | (rename_i c _ _ _; cases c <;> exact k)⟩

theorem allowsRen {a : Term n} {b : Mode} (h : Allows b a) (r : Ren n m) :
    Allows b (ren r a) := by
  cases b with
  | index | copied => trivial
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
  | index | copied => trivial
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

-- No rescan or post-substitution permission assumption is needed here.
theorem fromInputs {t : Term n} {s : Sub n m}
    (src : contracts t = true) (imgs : ∀ i, contracts (s i) = true)
    {u : Term m} (p : Path (sub s t) u) : Valid u :=
  validPath p (validSub (checkedValid src) (fun i => checkedValid (imgs i)))

end Yuta.CoreReview
