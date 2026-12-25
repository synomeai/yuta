import research.B64Compose.Chain

namespace B64Compose
open YutaCore YutaUsage B64Derive

-- Abstract execution before erasure. Other values can travel through
-- wires but the analyser never tries to call them.
inductive Shape where
  | other
  | pair (b d : Mode) (l r : Shape)
  deriving DecidableEq, Repr

def shape : Full → Shape
  | .pair b d l r => .pair b d (shape l) (shape r)
  | _ => .other

def infer : {n : Nat} → Plan n → List Shape → Option Shape
  | _, .missing, _ => some .other
  | _, .var i, env => env[i.val]?
  | _, .pack b d p q, env => do
    return .pair b d (← infer p env) (← infer q env)
  | _, .split b d p q, env => do
    let some (.pair a c l r) := infer p env | none
    if a == b && c == d then infer q (r::l::env) else none
  | _, .app .., _ | _, .lam .., _ => none

variable {n : Nat} {Γ : Ctx n} {A B : Term n} {g : List Full} {a b : Shape}

theorem inferSound {p : Plan n} (ok : infer p (g.map shape) = some a) :
    ∃ y, Before g p y ∧ shape y = a := by
  induction p generalizing g a with
  | missing => cases ok; exact ⟨_,.missing,rfl⟩
  | var i =>
    refine ⟨_,.var,?_⟩
    simp only [infer,List.getElem?_map] at ok
    unfold B64Derive.get
    cases h : g[i.val]? <;> simp [h] at ok ⊢
    exact ok
  | lam | app => contradiction
  | pack x y p q l r =>
    cases u : infer p (g.map shape) <;> cases v : infer q (g.map shape) <;>
      simp [infer,u,v] at ok
    obtain ⟨_,p1,rfl⟩ := l u
    obtain ⟨_,p2,rfl⟩ := r v
    exact ⟨_,.pair p1 p2,ok⟩
  | split x y p q l r =>
    cases u : infer p (g.map shape) with
    | none => simp [infer,u] at ok
    | some z =>
      obtain ⟨v,p1,rfl⟩ := l u
      cases v <;> simp [infer,u,shape] at ok
      rename_i b d fst snd
      obtain ⟨⟨rfl,rfl⟩,ok⟩ := ok
      obtain ⟨_,p2,eq⟩ := r (g := snd::fst::g) ok
      exact ⟨_,.split p1 p2,eq⟩

def classify (a : Shape) : Inv := fun x => shape x = a

def predict (env : List Shape) : {A B : Term n} → Chain Γ A B → Shape → Option Shape
  | _,_,.nil,a => some a
  | _,_,.cons s p,a => (infer s.plan (a::env)).bind (predict env p)

theorem predictSound {p : Chain Γ A B} (ok : predict (g.map shape) p a = some b) :
    Chain.Ready g p (classify a) (classify b) := by
  induction p generalizing a with
  | nil => cases ok; exact .nil (fun _ h => h)
  | cons s rest ih =>
    cases e : infer s.plan (a::g.map shape) with
    | none => simp [predict,e] at ok
    | some m =>
      simp [predict,e] at ok
      refine .cons (Q := classify m) ?_ (fun _ h => h) (ih ok)
      intro x hx
      unfold classify at hx
      exact inferSound (g := x::g) (by simpa [hx] using e)

theorem predicted {p : Chain Γ A B} {h x v w} (base : Ambient Γ g h)
    (input : Packet x v w) (ok : predict (g.map shape) p (shape x) = some b) :
    ∃ y z, shape y = b ∧ Packet y z w ∧
      ∃ m, ∀ k ≥ m, Chain.drive k h p v = .ok z :=
  Chain.automatic base (predictSound ok) input rfl

end B64Compose
