import Yuta.Surface_ContextExchange_Fibres

/-! One operation on an indexed value and a second abstract carrier.
Each base has a usage contract, shared by its children. -/
namespace Yuta.ContextExchange.Mixed
open YutaUsage

structure Family where
  Base : Type
  Child : Base → Type
  Key : Type
  mode : Base → Grant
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

def args (x : A.Base) (p : A.Child x) (k : A.Key) : ∀ j, X A (ports j) :=
  fun j => if h : j = 0 then by rw [h]; exact ⟨x,p⟩
    else by unfold ports; rw [ite_eq_right h]; exact k

/-- Choose one key map before selecting any parent or child. -/
theorem exactMixed : Migrate (world A) (world B) ↔
    ∃ g : A.Key → B.Key, Nested A.Child B.Child
      (fun x y => ∀ u, Fits (B.mode y) u → Fits (A.mode x) u)
      (fun p q => ∀ k, A.see p.1 p.2 k = B.see q.1 q.2 (g k)) := by
  constructor
  · rintro ⟨f,law,ok⟩
    refine ⟨f Port.key,(nested_iff ..).mpr ⟨f Port.base,f Port.child,
      law.budget Port.base,law.square Wire.parent,?_⟩⟩
    intro p k
    exact ok.observe (@Client.call S (world A).X 2 ports Port.result Op.see
      (fun j => .input (args A p.1 p.2 k j)))
  · rintro ⟨g,h⟩
    obtain ⟨b,c,pay,square,test⟩ := (nested_iff ..).mp h
    let f : ∀ i, X A i → X B i
      | .base => b
      | .child => c
      | .key => g
      | .result => id
    refine ⟨f,⟨?_,?_⟩,Compatible.ofHom ?_ ?_⟩
    · intro i j w p
      change Wire i j at w
      cases w
      exact square p
    · intro i x
      change Port at i
      cases i with
      | base => exact pay x
      | child =>
        change ∀ u, Fits (B.mode (c x).1) u → _
        rw [square x]
        exact pay x.1
      | key | result => exact fun _ u => u
    · intro i x
      change Port at i
      cases i <;> rfl
    · intro k d i o x
      change Op _ _ at o
      cases o
      exact test (x 0) (x 1)

def old : Family :=
  ⟨Bool,fun _ => Unit,Bool,fun _ => .linear,fun x _ k => x && !k⟩
def new : Family :=
  ⟨Bool,fun _ => Unit,Bool,fun x => if x then .linear else .reuse,fun x _ k => x && !k⟩

/-- Identical ungraded tables. Every separate parent has a legal solution.
They require incompatible images of the *same* old key. -/
theorem jointGap :
    Exchange (world old).toModel (world new).toModel ∧
    (∀ x : Bool, ∃ g : Bool → Bool, ∃ y : Bool,
      (∀ u, Fits (new.mode y) u → Fits (old.mode x) u) ∧
      ∀ k : Bool, old.see x () k = new.see y () (g k)) ∧
    ¬ Migrate (world old) (world new) := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨diag (world old).toModel,Compatible.ofHom ?_ ?_⟩
    · intro i x
      change Port at i
      cases i <;> rfl
    · intro k d i o x
      change Op _ _ at o
      cases o
      rfl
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
      | false => exact False.elim ((by decide : ¬ Fits (.linear) 0) (pay 0 (by decide)))
      | true =>
        obtain ⟨q,h⟩ := e ()
        have eq : (x && !false) = (true && !(g false)) := h false
        simpa using eq
    exact Bool.false_ne_true ((force false).trans (force true).symm)

end Yuta.ContextExchange.Mixed
