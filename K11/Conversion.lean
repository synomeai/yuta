import K10.Zero.Theory

namespace Yuta.K11
open K10.Z K10.Z.Conv

def lambdaHead : Term n → Bool
  | .lam .. => true
  | _ => false
def pairHead : Term n → Bool
  | .pack .. => true
  | _ => false

-- Fixed points of a finite reducer need not be normal (self-application).
def normal : {n : Nat} → Term n → Bool
  | _,.univ _ | _,.var _ => true
  | _,.lam _ _ a b | _,.pi _ _ a b | _,.sigma _ _ a b => normal a && normal b
  | _,.app f x => !lambdaHead f && normal f && normal x
  | _,.pack a x y => normal a && normal x && normal y
  | _,.split s m t => !pairHead s && normal s && normal m && normal t

theorem rigid {a b : Term n} (p : Path a b) (h : normal a = true) : a = b := by
  induction p with
  | refl => rfl
  | trans _ _ i j =>
    have e := i h
    exact e.trans (j (e ▸ h))
  | lam _ _ i j | pi _ _ i j | sigma _ _ i j =>
    simp only [normal,Bool.and_eq_true] at h
    rw [i h.1,j h.2]
  | app _ _ i j =>
    simp only [normal,Bool.and_eq_true] at h
    rw [i h.1.2,j h.2]
  | pack _ _ _ i j k =>
    simp only [normal,Bool.and_eq_true] at h
    rw [i h.1.1,j h.1.2,k h.2]
  | split _ _ _ i j k =>
    simp only [normal,Bool.and_eq_true] at h
    rw [i h.1.1.2,j h.1.2,k h.2]
  | beta | openPair => contradiction

inductive Verdict | equal | distinct | unknown deriving DecidableEq, Repr

def compareAt (fuel : Nat) (a b : Term n) : Verdict :=
  let x := reduce fuel a
  let y := reduce fuel b
  if x = y then .equal else if normal x && normal y then .distinct else .unknown

theorem verdict (fuel : Nat) (a b : Term n) :
    (compareAt fuel a b = .equal → Join a b) ∧
    (compareAt fuel a b = .distinct → ¬Join a b) := by
  unfold compareAt
  dsimp only
  split
  · rename_i h
    exact ⟨fun _ => ⟨_,reduces fuel a,h.symm ▸ reduces fuel b⟩,by simp⟩
  · rename_i ne
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      refine ⟨by simp,fun _ e => ?_⟩
      obtain ⟨_,l,r⟩ := ((reduces fuel a).join.flip.trans e).trans (reduces fuel b).join
      exact ne ((rigid l h.1).trans (rigid r h.2).symm)
    · simp

theorem consistent (i j : Nat) (a b : Term n)
    (yes : compareAt i a b = .equal) (no : compareAt j a b = .distinct) : False :=
  (verdict j a b).2 no ((verdict i a b).1 yes)

end Yuta.K11
