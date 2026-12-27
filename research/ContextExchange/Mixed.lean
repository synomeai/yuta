import research.ContextExchange.Regulated

/-! One operation on an indexed value and a second abstract carrier.
Each base has a usage contract, shared by its children. -/
namespace Yuta.ContextExchange.Mixed
open YutaUsage

structure Family where
  Base : Type
  Child : Base → Type
  Key : Type
  mode : Base → Mode
  see : ∀ x, Child x → Key → Bool

inductive Port where | base | child | key | result
def ports (j : Fin 2) : Port := if j = 0 then .child else .key
inductive Op : {k : Nat} → (Fin k → Port) → Port → Type where
  | see : Op ports .result
inductive Wire : Port → Port → Type where
  | parent : Wire .child .base
def S : Schema := ⟨Port,fun _ => Bool,@Op⟩
def R : Rules S := ⟨Wire⟩

variable (A B : Family)
def X : Port → Type
  | .base => A.Base
  | .child => Sigma A.Child
  | .key => A.Key
  | .result => Bool
def view : (i : Port) → X A i → Bool
  | .result,b => b
  | .base,_ | .child,_ | .key,_ => false
def project : {i j : Port} → Wire i j → X A i → X A j
  | _,_,.parent,p => p.1
def permit : (i : Port) → X A i → D → Prop
  | .base,x => Fits (A.mode x)
  | .child,p => Fits (A.mode p.1)
  | .key,_ | .result,_ => fun _ => True

def world : World R where
  X := X A
  view := view A
  run := fun o xs => match o with
    | .see => A.see (xs 0).1 (xs 0).2 (xs 1)
  forget := project A
  permits := permit A

def Condition :=
  ∃ g : A.Key → B.Key, ∀ x, ∃ y,
    (∀ u, Fits (B.mode y) u → Fits (A.mode x) u) ∧
    ∀ p : A.Child x, ∃ q : B.Child y, ∀ k, A.see x p k = B.see y q (g k)

def args (x : A.Base) (p : A.Child x) (k : A.Key) : ∀ j, X A (ports j) :=
  fun j => if h : j = 0 then by rw [h]; exact ⟨x,p⟩
    else by unfold ports; rw [ite_eq_right h]; exact k

theorem necessary (h : Migrate (world A) (world B)) : Condition A B := by
  obtain ⟨f,law,P,c,ok⟩ := h
  refine ⟨f Port.key,fun x => ⟨f Port.base x,law.budget Port.base x,?_⟩⟩
  intro p
  have e : (f Port.child ⟨x,p⟩ : Sigma B.Child).1 = (f Port.base x : B.Base) :=
    law.square Wire.parent ⟨x,p⟩
  rw [← e]
  refine ⟨(f Port.child ⟨x,p⟩).2,fun k => ?_⟩
  let a := args A x p k
  have r : ∀ j, P ⟨ports j,a j,f (ports j) (a j)⟩ := fun j => c (Layer.input (M := (world A).toModel) (N := (world B).toModel) (a := diag (world A).toModel) (b := f) (P := P) (i := ports j) (a j))
  have fact := c (Layer.call (M := (world A).toModel) (N := (world B).toModel)
    (a := diag (world A).toModel) (b := f) (P := P) (d := ports) (i := Port.result)
    Op.see a (fun j => f (ports j) (a j)) r)
  exact ok _ fact

theorem sufficient (h : Condition A B) : Migrate (world A) (world B) := by
  obtain ⟨g,h⟩ := h
  let b (x : A.Base) := Classical.choose (h x)
  have pay (x : A.Base) : ∀ u, Fits (B.mode (b x)) u → Fits (A.mode x) u :=
    (Classical.choose_spec (h x)).1
  have v (x : A.Base) (p : A.Child x) : ∃ q : B.Child (b x), ∀ k,
      A.see x p k = B.see (b x) q (g k) := (Classical.choose_spec (h x)).2 p
  let f : ∀ i, X A i → X B i
    | .base,x => b x
    | .child,p => ⟨b p.1,Classical.choose (v p.1 p.2)⟩
    | .key,k => g k
    | .result,x => x
  refine ⟨f,⟨?_,?_⟩,(fun r => f r.1 r.2.1 = r.2.2),?_,?_⟩
  · intro i j w p
    change Wire i j at w
    cases w
    rfl
  · intro i x
    change Port at i
    cases i with
    | base => exact pay x
    | child => exact pay x.1
    | key | result => exact fun _ u => u
  · intro q d
    cases d with
    | input => rfl
    | call o x y z =>
      change Op _ _ at o
      cases o
      have e : f .child (x 0) = y 0 := z 0
      have l : g (x 1) = y 1 := z 1
      change A.see (x 0).1 (x 0).2 (x 1) = B.see (y 0).1 (y 0).2 (y 1)
      rw [← e,← l]
      exact Classical.choose_spec (v (x 0).1 (x 0).2) (x 1)
  · rintro ⟨i,x,y⟩ e
    change Port at i
    cases i
    · rfl
    · rfl
    · rfl
    · exact e

theorem exactMixed : Migrate (world A) (world B) ↔ Condition A B :=
  ⟨necessary A B,sufficient A B⟩

def old : Family :=
  ⟨Bool,fun _ => Unit,Bool,fun _ => .pass .linear,fun x _ k => x && !k⟩
def new : Family :=
  ⟨Bool,fun _ => Unit,Bool,fun x => if x then .pass .linear else .pass .reuse,fun x _ k => x && !k⟩

/-- Identical ungraded tables. Every separate parent has a legal solution.
They require incompatible images of the *same* old key. -/
theorem jointGap :
    Exchange (world old).toModel (world new).toModel ∧
    (∀ x : Bool, ∃ g : Bool → Bool, ∃ y : Bool,
      (∀ u, Fits (new.mode y) u → Fits (old.mode x) u) ∧
      ∀ k : Bool, old.see x () k = new.see y () (g k)) ∧
    ¬ Migrate (world old) (world new) := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨diag (world old).toModel,(fun r => r.2.1 = r.2.2),?_,?_⟩
    · intro r h
      cases h with
      | input => rfl
      | call o x y z =>
        change Op _ _ at o
        cases o
        have e : x = y := funext z
        cases e
        rfl
    · rintro ⟨i,x,y⟩ e
      change x = y at e
      cases e
      change Port at i
      cases i <;> rfl
  · intro x
    refine ⟨fun k => !(x && !k),true,fun _ p => p,?_⟩
    intro k
    cases x <;> cases k <;> rfl
  · rw [exactMixed]
    rintro ⟨g,p⟩
    have force (x : Bool) : x = !(g false) := by
      obtain ⟨y,pay,e⟩ := p x
      change Bool at y
      cases y with
      | false => exact False.elim ((by decide : ¬ Fits (.pass .linear) 0) (pay 0 (by decide)))
      | true =>
        obtain ⟨q,h⟩ := e ()
        have eq : (x && !false) = (true && !(g false)) := h false
        simpa using eq
    exact Bool.false_ne_true ((force false).trans (force true).symm)

end Yuta.ContextExchange.Mixed
