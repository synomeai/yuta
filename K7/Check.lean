import K7.Infer
import K2.Capture

namespace Yuta.K7
open Mixed K1

-- Fuel is only for type comparison. Never use the reduced program to count uses.
def reduce : {n : Nat} → Nat → Term n → Term n
  | _, 0, t => t
  | _, _+1, .univ i => .univ i
  | _, _+1, .var i => .var i
  | _, f+1, .pi k u A B => .pi k u (reduce f A) (reduce f B)
  | _, f+1, .lam k u A t => .lam k u (reduce f A) (reduce f t)
  | _, f+1, .sigma b c A B => .sigma b c (reduce f A) (reduce f B)
  | _, f+1, .pack S x y => .pack (reduce f S) (reduce f x) (reduce f y)
  | _, f+1, .app g x =>
    match reduce f g with
    | .lam _ _ _ t => reduce f (inst t (reduce f x))
    | h => .app h (reduce f x)
  | _, f+1, .split r M t =>
    match reduce f r with
    | .pack _ x y => reduce f (unpack t x y)
    | z => .split z (reduce f M) (reduce f t)
termination_by structural _ f _ => f

def many : Mode → Bool
  | .reuse | .ghostReuse => true
  | _ => false

def live : Mode → Bool
  | .linear | .reuse => true
  | _ => false

-- Conservative for abstract families. An erased linear field still prevents copying.
def shareable : Term n → Bool
  | .univ _ | .pi .many .. => true
  | .sigma b c .. => many b && many c
  | _ => false

def permits (view : View) (u : Mode) (A : Term n) :=
  !many u || shareable (view A)

def contracts (view : View) : {n : Nat} → Term n → Bool
  | _, .var _ | _, .univ _ => true
  | _, .pi _ u A t | _, .lam _ u A t =>
    permits view u A && contracts view A && contracts view t
  | _, .app f x => contracts view f && contracts view x
  | _, .sigma u v A B =>
    permits view u A && permits view v B && contracts view A && contracts view B
  | _, .pack S x y => contracts view S && contracts view x && contracts view y
  | _, .split r M t => contracts view r && contracts view M && contracts view t

def contextOK (view : View) : {n : Nat} → Ctx n → Bool
  | _, .nil => true
  | _, .bind g b A =>
    contextOK view g && permits view b A && contracts view A &&
    match view <$> inferWith view g A with
    | some (.univ _) => true
    | _ => false

def within (b : Mode) (d : D) := decide (∀ c,
  rank ((lo b).get c) ≤ rank (d.get c) ∧ rank (d.get c) ≤ rank ((hi b).get c))

inductive Plan : Nat → Type where
  | missing : Plan n
  | var : Fin n → Plan n
  | lam : Bool → Plan (n+1) → Plan n
  | app : Plan n → Plan n → Plan n
  | pack : Bool → Bool → Plan n → Plan n → Plan n
  | split : Bool → Bool → Plan n → Plan (n+2) → Plan n

def scan (view : View) {n : Nat} (Γ : Ctx n) : Term n → Option (Demand n × Plan n)
  | .univ _ | .pi .. | .sigma .. => some (fun _ => 0,.missing)
  | .var i => some (basis i,.var i)
  | .lam k b A t => do
    let (d,p) ← scan view (.bind Γ b A) t
    guard (within b (d 0))
    let rest := fun i : Fin n => d i.succ
    guard (k = .many → Dup (modes Γ) rest)
    return (rest,.lam (live b) p)
  | .app f x => do
    let .pi _ b _ _ ← view <$> inferWith view Γ f | none
    let (u,p) ← scan view Γ f
    let (v,q) ← scan view Γ x
    return (fun i => u i + hi b * v i,if live b then .app p q else p)
  | .pack S x y => do
    let .sigma b c _ _ := view S | none
    let (u,p) ← scan view Γ x
    let (v,q) ← scan view Γ y
    return (fun i => hi b * u i + hi c * v i,.pack (live b) (live c) p q)
  | .split r _ t => do
    let .sigma b c A B ← view <$> inferWith view Γ r | none
    let (u,p) ← scan view Γ r
    let (v,q) ← scan view (.bind (.bind Γ b A) c B) t
    guard (within c (v 0) && within b (v 1))
    return (fun i => u i + v i.succ.succ,.split (live b) (live c) p q)

def checkWith (view : View) (Γ : Ctx n) (t : Term n) : Option (Term n × Plan n) := do
  guard (contextOK view Γ && contracts view t)
  let A ← inferWith view Γ t
  let (v,p) ← scan view Γ t
  guard (decide (Below (lo ∘ modes Γ) v ∧ Below v (hi ∘ modes Γ)))
  return (A,p)

def check (fuel : Nat) (Γ : Ctx n) (t : Term n) :=
  checkWith (fun a => reduce fuel a) Γ t

end Yuta.K7
