import Yuta.Kernel.Parameters.Given

/-! Count only lifting, on the tree. Each expression or list constructor
costs one step. Substitution and the shared table are outside this count. -/
namespace Param.Prefix
open UK2
open Param.IdleTest (size listSize)

mutual
def countShift (n d : Nat) : Expr → Expr × Nat
  | .var i => (if i < d then .var i else .var (i-d+n+d),1)
  | .global k => (.global k,1)
  | .univ l => (.univ l,1)
  | .pi k b a t =>
    let x := countShift n d a
    let y := countShift n (d+1) t
    (.pi k b x.1 y.1,1+x.2+y.2)
  | .lam k b a t =>
    let x := countShift n d a
    let y := countShift n (d+1) t
    (.lam k b x.1 y.1,1+x.2+y.2)
  | .sigma b c a t =>
    let x := countShift n d a
    let y := countShift n (d+1) t
    (.sigma b c x.1 y.1,1+x.2+y.2)
  | .app f x =>
    let u := countShift n d f
    let v := countShift n d x
    (.app u.1 v.1,1+u.2+v.2)
  | .pack a x y =>
    let u := countShift n d a
    let v := countShift n d x
    let w := countShift n d y
    (.pack u.1 v.1 w.1,1+u.2+v.2+w.2)
  | .split x m t =>
    let u := countShift n d x
    let v := countShift n (d+1) m
    let w := countShift n (d+2) t
    (.split u.1 v.1 w.1,1+u.2+v.2+w.2)
  | .fam k xs =>
    let r := countList n d xs
    (.fam k r.1,1+r.2)
  | .intro k j xs =>
    let r := countList n d xs
    (.intro k j r.1,1+r.2)
  | .elim k rs m bs x =>
    let u := countShift n d m
    let v := countList n d bs
    let w := countShift n d x
    (.elim k rs u.1 v.1 w.1,1+u.2+v.2+w.2)
def countList (n d : Nat) : List Expr → List Expr × Nat
  | [] => ([],1)
  | x::xs =>
    let u := countShift n d x
    let v := countList n d xs
    (u.1::v.1,1+u.2+v.2)
end

theorem countShift_eq (n d t) :
    countShift n d t = (mapVars (UK3.shift n) d t,size t) := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d,
      countList n d xs = (xs.map (mapVars (UK3.shift n) d),listSize xs)) generalizing d <;>
    simp only [countShift,countList,size,listSize,mapVars,List.map_nil,List.map_cons, *] <;> rfl

theorem size_shift (n d t) : size (mapVars (UK3.shift n) d t) = size t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d,
      listSize (xs.map (mapVars (UK3.shift n) d)) = listSize xs) generalizing d with
  | var i => rw [mapVars]; split <;> rfl
  | _ => simp [mapVars,size,listSize, *]

theorem size_lift (n t) : size (lift n t) = size t := size_shift n 0 t

def countUp (i : Nat) (t : Expr) := if i == 0 then (t,0) else countShift i 0 t

theorem countUp_eq (i t) : (countUp i t).1 = up i t := by
  unfold countUp up
  split
  · rfl
  rw [countShift_eq]; rfl

theorem countUp_le (i t) : (countUp i t).2 ≤ size t := by
  unfold countUp
  split <;> simp [countShift_eq]

variable {α : Type}

def counted (f : Form) (A : α → Expr) (i : Nat) : List α → Expr → Expr × Nat
  | [],t => countUp i t
  | x::xs,t =>
    let a := countUp i (A x)
    let r := counted f A (i+1) xs t
    (f.bind a.1 r.1,a.2+r.2)

def previous (f : Form) (A : α → Expr) : List α → Expr → Expr × Nat
  | [],t => (t,0)
  | x::xs,t =>
    let r := previous f A xs t
    let u := countShift 1 0 r.1
    (f.bind (A x) u.1,r.2+u.2)

theorem counted_eq (f A i) (xs : List α) (t : Expr) :
    (counted f A i xs t).1 = build f A i xs t := by
  induction xs generalizing i <;> simp [counted,build,countUp_eq, *]

theorem counted_le (f A i) (xs : List α) (t : Expr) :
    (counted f A i xs t).2 ≤ size t + (xs.map (fun x => size (A x))).sum := by
  induction xs generalizing i with
  | nil => simpa [counted] using countUp_le i t
  | cons x xs ih =>
    have a := countUp_le i (A x)
    have r := ih (i+1)
    simp only [counted,List.map_cons,List.sum_cons]
    omega

theorem previous_eq (f A) (xs : List α) (t : Expr) :
    (previous f A xs t).1 = original f A xs t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [previous,countShift_eq,ih]; rfl

theorem previous_ge (f A) (xs : List α) (t : Expr) :
    xs.length * size t ≤ (previous f A xs t).2 := by
  suffices h : size t ≤ size (previous f A xs t).1 ∧
      xs.length * size t ≤ (previous f A xs t).2 from h.2
  induction xs with
  | nil => simp [previous]
  | cons x xs ih =>
    simp only [previous,countShift_eq,List.length_cons,Nat.succ_mul]
    cases f <;> simp only [Form.bind,size,size_shift] at * <;> omega

theorem given_cost (c seen Ps ps t) :
    let as := annotations seen Ps ps
    (counted (.pi c) id 0 as t).1 = givenFast c seen Ps ps t ∧
    (counted (.pi c) id 0 as t).2 ≤ size t + (as.map size).sum ∧
    (previous (.pi c) id as t).1 = given c seen Ps ps t ∧
    min Ps.length ps.length * size t ≤ (previous (.pi c) id as t).2 := by
  dsimp only
  rw [counted_eq,givenFast,go_eq,previous_eq,original_given,← annotations_length seen]
  exact ⟨rfl,counted_le ..,rfl,previous_ge ..⟩

end Param.Prefix
