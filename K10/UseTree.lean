import K7

/- A skeleton of the derivation, not a new source language. Edges carry
   contracts chosen before substitution. Binding and projection retain slots. -/
namespace Yuta.K10.UseTree
open K7 K1 Mixed
inductive Edge where
  | index
  | pass (b : Mode)
  deriving DecidableEq

def weight : Edge → D
  | .index => 0
  | .pass b => hi b

inductive Tree : Nat → Type where
  | nil : Tree n
  | var (i : Fin n) : Tree n
  | add (x y : Tree n) : Tree n
  | scale (e : Edge) (x : Tree n) : Tree n
  | bind (x : Tree (n+1)) : Tree n

variable {n m p : Nat}

def rename {n m : Nat} (ρ : Ren n m) : Tree n → Tree m
  | .nil => .nil
  | .var i => .var (ρ i)
  | .add x y => .add (rename ρ x) (rename ρ y)
  | .scale e x => .scale e (rename ρ x)
  | .bind x => .bind (rename (up ρ) x)

def liftSub (s : Fin n → Tree m) : Fin (n+1) → Tree (m+1) :=
  Fin.cases (.var 0) (fun i => rename Fin.succ (s i))

def subst {n m : Nat} (s : Fin n → Tree m) : Tree n → Tree m
  | .nil => .nil
  | .var i => s i
  | .add x y => .add (subst s x) (subst s y)
  | .scale e x => .scale e (subst s x)
  | .bind x => .bind (subst (liftSub s) x)

section
variable {R : Type} [Rig R]
def extend (v : Fin n → R) : Fin (n+1) → R := Fin.cases 0 v

def eval (w : Edge → R) {n : Nat} (v : Fin n → R) : Tree n → R
  | .nil => 0
  | .var i => v i
  | .add x y => eval w v x + eval w v y
  | .scale e x => w e * eval w v x
  | .bind x => eval w (extend v) x

theorem renamed (w : Edge → R) (v : Fin m → R) (ρ : Ren n m) (x : Tree n) :
    eval w v (rename ρ x) = eval w (v ∘ ρ) x := by
  induction x generalizing m with
  | bind x ih =>
    simp only [rename,eval,ih]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  | _ => simp_all [rename,eval,Function.comp]

theorem substitution (w : Edge → R) (v : Fin m → R) (s : Fin n → Tree m) (x : Tree n) :
    eval w v (subst s x) = eval w (fun i => eval w v (s i)) x := by
  induction x generalizing m with
  | bind x ih =>
    simp only [subst,eval,ih]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp only [liftSub,Fin.cases_succ,renamed]; rfl
  | _ => simp_all [subst,eval]

def uses (w : Edge → R) (x : Tree n) : Vec R n := fun j => eval w (basis j) x

theorem expand (w : Edge → R) (v : Fin n → R) (x : Tree n) :
    eval w v x = total (fun i => v i * uses w x i) := by
  induction x with
  | nil =>
    simp only [uses,eval,Rig.mc _ (0 : R),Rig.zm,totalZero]
  | var j =>
    simp only [uses,eval,basis]
    simpa only [basis,eq_comm, Rig.mc] using (select v j).symm
  | add x y hx hy =>
    simp only [eval,uses,Rig.dist,totalPlus]
    rw [hx v,hy v]; rfl
  | scale e x ih =>
    simp only [uses,eval]
    rw [ih,← factor]
    apply congrArg total
    funext i
    unfold uses
    rw [← Rig.ma,Rig.mc (w e),Rig.ma]
  | bind x ih =>
    rw [eval,ih,total]
    simp only [extend,Fin.cases_zero,Fin.cases_succ,Rig.zm,Rig.za]
    apply congrArg total
    funext i
    simp only [uses,eval]
    have h : (basis i.succ : Vec R _) = extend (basis i) := by
      funext j
      cases j using Fin.cases <;> simp [extend,basis,Ne.symm (Fin.succ_ne_zero i)]
    rw [h]

def columns (w : Edge → R) (s : Fin n → Tree m) : Mat R m n := fun i j => uses w (s j) i

theorem matrix (w : Edge → R) (s : Fin n → Tree m) (x : Tree n) :
    uses w (subst s x) = act (columns w s) (uses w x) := by
  funext i
  unfold uses
  rw [substitution,expand]
  rfl
end

def demand (x : Tree n) := uses weight x
def mentions (x : Tree n) := uses (fun _ => (1 : Q)) x

theorem underIndex (x : Tree n) : demand (.scale .index x) = fun _ => 0 := by
  funext i
  exact Rig.zm _

theorem stillMentioned (x : Tree n) : mentions (.scale .index x) = mentions x := by
  funext i
  exact Rig.om _

theorem runtimeSub (s : Fin n → Tree m) (x : Tree n) :
    (fun i => (demand (subst s x) i).get 1) =
    act (fun i j => (demand (s j) i).get 1) (fun j => (demand x j).get 1) := by
  unfold demand
  rw [matrix]
  exact channel _ _ _

theorem safeSub {G : Env n} {H : Env m} {s : Fin n → Tree m} {x : Tree n}
    (h : Maps G H (columns weight s)) (ok : OK G (demand x)) :
    OK H (demand (subst s x)) := by
  unfold demand
  rw [matrix]
  exact h _ ok

def erase {n : Nat} : Tree n → Tree n
  | .nil => .nil
  | .var i => .var i
  | .add x y => .add (erase x) (erase y)
  | .scale e x => if (weight e).get 1 = 0 then .nil else .scale e (erase x)
  | .bind x => .bind (erase x)

theorem eraseRen (ρ : Ren n m) (x : Tree n) : erase (rename ρ x) = rename ρ (erase x) := by
  induction x generalizing m <;> simp_all [rename,erase] <;> split <;> rfl

theorem eraseSub (s : Fin n → Tree m) (x : Tree n) :
    erase (subst s x) = subst (fun i => erase (s i)) (erase x) := by
  induction x generalizing m with
  | bind x ih =>
    simp only [subst,erase,ih]
    have h : (fun i => erase (liftSub s i)) = liftSub (fun j => erase (s j)) := by
      funext i
      cases i using Fin.cases <;> simp [liftSub,erase,eraseRen]
    rw [h]
  | _ => simp_all [subst,erase] <;> split <;> rfl

-- A zero logical column cannot reintroduce a charge, even if the inserted
-- expression itself uses exclusive resources.
theorem chargeIrrelevant (x : Tree n) (s t : Fin n → Tree m)
    (agree : ∀ j, (demand x j).get 0 ≠ 0 → demand (s j) = demand (t j)) :
    demand (subst s x) = demand (subst t x) := by
  unfold demand
  rw [matrix,matrix]
  funext i
  apply congrArg total
  funext j
  by_cases h : (demand x j).get 0 = 0
  · have z : demand x j = 0 := by
      apply Grade.ext
      intro k
      have b := (demand x j).ordered 0 k (by omega)
      rw [h] at b
      change (demand x j).get k = (0 : Q)
      generalize (demand x j).get k = a at *
      cases a <;> first | rfl | contradiction
    unfold demand at z
    rw [z,Rig.mc _ 0,Rig.zm,Rig.mc _ 0,Rig.zm]
  · exact congrArg (fun a => a * uses weight x j) (congrFun (agree j h) i)

private theorem nonzeroAdd (a b : Q) (h : a ≠ 0 ∨ b ≠ 0) : a + b ≠ 0 := by
  cases a <;> cases b <;> first | decide | contradiction | simp_all

private theorem nonzeroMul (a b : Q) (h : a ≠ 0) (k : b ≠ 0) : a * b ≠ 0 := by
  cases a <;> cases b <;> first | decide | contradiction

-- Stronger than equality of runtime counts: identical projected use trees.
theorem runtimeIrrelevant (x : Tree n) (s t : Fin n → Tree m)
    (agree : ∀ j, (demand x j).get 1 ≠ 0 → erase (s j) = erase (t j)) :
    erase (subst s x) = erase (subst t x) := by
  induction x generalizing m with
  | nil => rfl
  | var j =>
    apply agree j
    simp only [demand,uses,eval,basis,ite_true]
    decide
  | add x y hx hy =>
    simp only [subst,erase]
    rw [hx s t (fun j h => agree j (nonzeroAdd (demand x j |>.get 1)
      (demand y j |>.get 1) (.inl h))), hy s t (fun j h => agree j
      (nonzeroAdd (demand x j |>.get 1) (demand y j |>.get 1) (.inr h)))]
  | scale e x ih =>
    simp only [subst,erase]
    split
    · rfl
    · rename_i h
      rw [ih s t (fun j k => agree j (nonzeroMul ((weight e).get 1) ((demand x j).get 1) h k))]
  | bind x ih =>
    simp only [subst,erase]
    apply congrArg Tree.bind
    apply ih
    intro j h
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      have eq : (basis i.succ : Vec D _) = extend (basis i) := by
        funext k
        cases k using Fin.cases <;> simp [basis,extend,Ne.symm (Fin.succ_ne_zero i)]
      simp only [demand,uses,eq] at h
      simp only [liftSub,Fin.cases_succ,eraseRen,agree i h]
end Yuta.K10.UseTree
