import K7

namespace Research.K91E
open Yuta.K7 Yuta.K7.Conv
def head : {n : Nat} → Nat → Term n → Term n
  | _,0,t => t
  | _,f+1,.app g x =>
    match head f g with
    | .lam _ _ _ t => head f (inst t x)
    | h => .app h x
  | _,f+1,.split r M t =>
    match head f r with
    | .pack _ x y => head f (unpack t x y)
    | h => .split h M t
  | _,_+1,t => t

theorem path (f : Nat) (x : Term n) : Path x (head f x) := by
  induction f generalizing n x with
  | zero => exact .refl
  | succ f ih =>
    cases x with
    | app g x =>
      apply Path.trans (.app (ih g) .refl)
      rw [head]
      split
      · rename_i e; rw [e]; exact .trans .beta (ih _)
      · exact .refl
    | split r M t =>
      apply Path.trans (.split (ih r) .refl .refl)
      rw [head]
      split
      · rename_i e; rw [e]; exact .trans .openPair (ih _)
      · exact .refl
    | _ => exact .refl

-- false only means unknown. Both procedures produce positive certificates.
@[noinline] def full (f : Nat) (a b : Term n) := decide (reduce f a = reduce f b)
@[noinline] def staged (f : Nat) (a b : Term n) :=
  decide (a = b) || decide (head f a = head f b) || full f a b

theorem positive (f : Nat) (a b : Term n) (h : staged f a b = true) : Join a b := by
  simp only [staged,full,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (e|e)|e
  · exact ⟨b,e ▸ Path.refl,.refl⟩
  · exact ⟨_,(path f a).trans (e ▸ Path.refl),path f b⟩
  · exact ⟨_,(reduces f a).trans (e ▸ Path.refl),reduces f b⟩

def deep : Nat → Term 0
  | 0 => .univ 0
  | n+1 => .app (.lam .many .reuse (.univ 1) (.var 0)) (deep n)
def workloads (n : Nat) : List (String × Term 0 × Term 0) :=
  let a := deep n
  let b := Term.univ (n := 0) 0
  let box := fun x : Term 0 => Term.sigma .linear .linear x (.univ 0)
  [("same",a,deep n),("discard",.app (.lam .many .reuse (.univ 1) (.univ 0)) a,b),
   ("inner",box a,box b),("chain",a,b)]
end Research.K91E
