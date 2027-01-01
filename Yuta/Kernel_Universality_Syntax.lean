import Yuta.Kernel_Universality_Initial

/-! Test initiality on binding syntax, not just on the counter.
The signature marks a unary binder and a binary application. The
interpretation of names under that binder is specified separately. -/
namespace Universality.Syntax

structure Alg (T : Type) where
  var : Nat → T
  app : T → T → T
  lam : T → T

variable {T X : Type} (A : Alg T)
def Hom (B : Alg X) (f : T → X) :=
  (∀ i, f (A.var i) = B.var i) ∧
  (∀ x y, f (A.app x y) = B.app (f x) (f y)) ∧
  ∀ x, f (A.lam x) = B.lam (f x)

/-- Only endomorphisms need an initial uniqueness assumption. -/
structure Free where
  fold : ∀ (X : Type) (B : Alg X), {f // Hom A B f}
  rigid : ∀ f, Hom A A f → f = id

variable (I : Free A)

-- Every closed predicate is the whole carrier, by uniqueness of endomorphisms.
theorem casesOf (P : T → Prop) (v : ∀ i, P (A.var i))
    (a : ∀ x y, P x → P y → P (A.app x y)) (l : ∀ x, P x → P (A.lam x))
    (t : T) (init : Free A) : P t := by
  let B : Alg (Subtype P) := ⟨fun i => ⟨_,v i⟩,fun x y => ⟨_,a _ _ x.2 y.2⟩,
    fun x => ⟨_,l _ x.2⟩⟩
  let b := init.fold _ B
  have e : Subtype.val ∘ b.val = id :=
    init.rigid _ ⟨fun i => congrArg Subtype.val (b.property.1 i),
      fun x y => congrArg Subtype.val (b.property.2.1 x y),
      fun x => congrArg Subtype.val (b.property.2.2 x)⟩
  exact (congrArg P (congrFun e t)).mp (b.val t).2

theorem hom_unique {B : Alg X} {f g : T → X} (h : Hom A B f) (k : Hom A B g)
    (init : Free A) : f = g :=
  funext fun t => casesOf A (fun x => f x = g x)
    (fun i => (h.1 i).trans (k.1 i).symm)
    (fun x y u v => by rw [h.2.1,k.2.1,u,v])
    (fun x u => by rw [h.2.2,k.2.2,u]) t init

def reader (get : X → T) (fresh : X) (raise : X → X) : Alg ((Nat → X) → T) where
  var i r := get (r i)
  app a b r := A.app (a r) (b r)
  lam a r := A.lam (a (fun | 0 => fresh | i+1 => raise (r i)))

def rename := I.fold _ (reader A A.var 0 Nat.succ)
def weaken (x : T) := (rename A I).val x Nat.succ
def replace := I.fold _ (reader A id (A.var 0) (weaken A I))
def up (s : Nat → T) : Nat → T
  | 0 => A.var 0
  | i+1 => weaken A I (s i)

theorem projected (s r : Nat → T) :
    r = up A I s ↔ r 0 = A.var 0 ∧ r ∘ Nat.succ = weaken A I ∘ s := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨x,y⟩
    funext i
    cases i with
    | zero => exact x
    | succ i => exact congrFun y i

theorem action (f : T → (Nat → T) → T) :
    f = (replace A I).val ↔
    (∀ i s, f (A.var i) s = s i) ∧
    (∀ x y s, f (A.app x y) s = A.app (f x s) (f y s)) ∧
    ∀ x s, f (A.lam x) s = A.lam (f x (up A I s)) := by
  let b := replace A I
  constructor
  · rintro rfl
    exact ⟨fun i => congrFun (b.property.1 i),fun x y => congrFun (b.property.2.1 x y),
      fun x => congrFun (b.property.2.2 x)⟩
  · rintro ⟨v,a,l⟩
    exact hom_unique A ⟨fun i => funext (v i),fun x y => funext (a x y),fun x => funext (l x)⟩ b.property I

theorem identity (x : T) : (replace A I).val x A.var = x := by
  let b := replace A I
  obtain ⟨v,a,l⟩ := (action A I b.val).mp rfl
  have e : up A I A.var = A.var := by
    symm
    exact (projected ..).mpr ⟨rfl,funext fun i => (congrFun ((rename A I).property.1 i) Nat.succ).symm⟩
  apply casesOf A (fun t => b.val t A.var = t) _ _ _ x I
  · exact fun i => v i _
  · intro p q hp hq
    rw [a,hp,hq]
  · intro p hp
    rw [l,e,hp]

inductive Term where
  | name : Nat → Term
  | call : Term → Term → Term
  | abs : Term → Term

def terms : Alg Term := ⟨.name,.call,.abs⟩
def fold (B : Alg X) : Term → X
  | .name i => B.var i
  | .call a b => B.app (fold B a) (fold B b)
  | .abs a => B.lam (fold B a)

def initial : Free terms where
  fold _ B := ⟨fold B,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  rigid f h := by
    funext x
    induction x with
    | name i => exact h.1 i
    | call a b u v => exact (h.2.1 a b).trans (by rw [u,v]; rfl)
    | abs a u => exact (h.2.2 a).trans (congrArg Term.abs u)

-- The same initial algebra accepts an interpretation that ignores scope.
theorem capture :
    let s := fun _ : Nat => Term.name 0
    let t := Term.abs (.name 1)
    (replace terms initial).val t s = .abs (.name 1) ∧
      (initial.fold _ (reader terms id (.name 0) id)).val t s = .abs (.name 0) := ⟨rfl,rfl⟩
def bump (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

theorem renameLaws :
    let R := (rename A I).val
    (∀ i r, R (A.var i) r = A.var (r i)) ∧
    (∀ x y r, R (A.app x y) r = A.app (R x r) (R y r)) ∧
    ∀ x r, R (A.lam x) r = A.lam (R x (bump r)) := by
  let b := rename A I
  exact ⟨fun i => congrFun (b.property.1 i),fun x y => congrFun (b.property.2.1 x y),
    fun x => congrFun (b.property.2.2 x)⟩

theorem renameTwice (x : T) (r s : Nat → Nat) :
    (rename A I).val ((rename A I).val x r) s = (rename A I).val x (s ∘ r) := by
  obtain ⟨v,a,l⟩ := renameLaws A I
  refine casesOf A (fun t => ∀ r s, (rename A I).val ((rename A I).val t r) s = (rename A I).val t (s ∘ r)) ?_ ?_ ?_ x I r s
  · intro i r s; rw [v,v,v]; rfl
  · intro p q hp hq r s; rw [a,a,hp,hq,a]
  · intro p hp r s
    have e : bump s ∘ bump r = bump (s ∘ r) := by funext i; cases i <;> rfl
    rw [l,l,hp,e,l]

theorem before (x : T) (r : Nat → Nat) (s : Nat → T) :
    (replace A I).val ((rename A I).val x r) s = (replace A I).val x (s ∘ r) := by
  let F := (replace A I).val
  obtain ⟨v,a,l⟩ := renameLaws A I
  obtain ⟨w,b,m⟩ := (action A I F).mp rfl
  refine casesOf A (fun t => ∀ r s, F ((rename A I).val t r) s = F t (s ∘ r)) ?_ ?_ ?_ x I r s
  · intro i r s; rw [v,w,w]; rfl
  · intro p q hp hq r s; rw [a,b,hp,hq,b]
  · intro p hp r s
    have e : up A I s ∘ bump r = up A I (s ∘ r) := by funext i; cases i <;> rfl
    rw [l,m,hp,e,m]

theorem after (x : T) (s : Nat → T) (r : Nat → Nat) :
    (rename A I).val ((replace A I).val x s) r =
      (replace A I).val x (fun i => (rename A I).val (s i) r) := by
  let F := (replace A I).val
  obtain ⟨v,a,l⟩ := renameLaws A I
  obtain ⟨w,b,m⟩ := (action A I F).mp rfl
  refine casesOf A (fun t => ∀ s r, (rename A I).val (F t s) r = F t (fun i => (rename A I).val (s i) r)) ?_ ?_ ?_ x I s r
  · intro i s r; rw [w,w]
  · intro p q hp hq s r; rw [b,a,hp,hq,b]
  · intro p hp s r
    have e : (fun i => (rename A I).val (up A I s i) (bump r)) = up A I (fun i => (rename A I).val (s i) r) := by
      funext i
      cases i with
      | zero => exact v 0 (bump r)
      | succ i =>
        exact (renameTwice A I (s i) Nat.succ (bump r)).trans
          (renameTwice A I (s i) r Nat.succ).symm
    rw [m,l,hp,e,m]

theorem fusion (x : T) (r s : Nat → T) :
    let F := (replace A I).val
    F (F x r) s = F x (fun i => F (r i) s) := by
  let F := (replace A I).val
  obtain ⟨v,a,l⟩ := (action A I F).mp rfl
  refine casesOf A (fun t => ∀ r s, F (F t r) s = F t (fun i => F (r i) s)) ?_ ?_ ?_ x I r s
  · intro i r s; rw [v,v]
  · intro p q hp hq r s; rw [a,a,hp,hq,a]
  · intro p hp r s
    have e : (fun i => F (up A I r i) (up A I s)) = up A I (fun i => F (r i) s) := by
      funext i
      cases i with
      | zero => exact v 0 (up A I s)
      | succ i =>
        exact (before A I (r i) Nat.succ (up A I s)).trans
          (after A I (r i) s Nat.succ).symm
    rw [l,l,hp,e,l]

end Universality.Syntax
