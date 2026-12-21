import YutaCore.Grades
import YutaCore.Sharing

/-! Resource derivations over the original term. A plan keeps erased application
sites so a later evaluator can decide when a suspended computation starts. -/
namespace YutaCore

def Mode.low : Mode → D
  | .pass .linear => 1
  | .pass .erased => pair 1 0 (by decide)
  | _ => 0

def Mode.weight : Mode → D
  | .index => 0
  | .pass .linear => 1
  | .pass .erased => pair 1 0 (by decide)
  | .pass .ghostReuse => pair .many 0 (by decide)
  | .pass .reuse => pair .many .many (by decide)

def Fits (b : Mode) (d : D) : Prop :=
  ∀ c, rank (b.low.get c) ≤ rank (d.get c) ∧ rank (d.get c) ≤ rank (b.weight.get c)

instance (b : Mode) (d : D) : Decidable (Fits b d) := by unfold Fits; infer_instance

def Mode.live : Mode → Bool
  | .pass .linear | .pass .reuse => true
  | _ => false

def Mode.consumes : Mode → Bool
  | .index => false
  | .pass _ => true

abbrev Demand (n : Nat) := Fin n → D

/-- missing is a type-only position. An erased consuming argument still
has a subplan for accounting, but is not read by the runtime projection. -/
inductive Plan : Nat → Type where
  | missing : Plan n
  | var (i : Fin n) : Plan n
  | lam (b : Mode) (body : Plan (n+1)) : Plan n
  | app (b : Mode) (fn arg : Plan n) : Plan n
  | pack (b c : Mode) (x y : Plan n) : Plan n
  | split (b c : Mode) (pair : Plan n) (body : Plan (n+2)) : Plan n
  deriving DecidableEq, Repr

def Plan.demand : {n : Nat} → Plan n → Demand n
  | _, .missing, _ => 0
  | _, .var j, i => if i = j then 1 else 0
  | _, .lam _ p, i => p.demand i.succ
  | _, .app b p q, i => p.demand i + b.weight * q.demand i
  | _, .pack b c p q, i => b.weight * p.demand i + c.weight * q.demand i
  | _, .split _ _ p q, i => p.demand i + q.demand i.succ.succ

def Plan.reads : {n : Nat} → Plan n → Fin n → Bool
  | _, .missing, _ => false
  | _, .var j, i => i == j
  | _, .lam _ p, i => p.reads i.succ
  | _, .app b p q, i => p.reads i || (b.live && q.reads i)
  | _, .pack b c p q, i => (b.live && p.reads i) || (c.live && q.reads i)
  | _, .split _ _ p q, i => p.reads i || q.reads i.succ.succ

def Budget (Γ : Ctx n) (d : Demand n) := ∀ i, Fits (modes Γ i) (d i)

-- A reusable closure cannot even capture one logical use of a linear slot.
def Capture (Γ : Ctx n) (k : Calls) (p : Plan (n+1)) :=
  k = .many → ∀ i, (modes Γ i).weight.get 0 = .many ∨ (p.demand i.succ).get 0 = 0

/-- The Bool is true at consuming positions, including erased evidence.
Only an index argument can skip the whole argument derivation. -/
inductive Uses : {n : Nat} → Ctx n → Bool → Term n → Plan n → Prop where
  | skip : Uses Γ false t .missing
  | univ : Uses Γ true (.univ i) .missing
  | pi : Uses Γ true (.pi k b a t) .missing
  | sigma : Uses Γ true (.sigma b c a t) .missing
  | var : Uses Γ true (.var i) (.var i)
  | lam : Uses (.bind Γ b A) true t p → Fits b (p.demand 0) → Capture Γ k p →
      Uses Γ true (.lam k b A t) (.lam b p)
  | app : Typed Γ f F → Path F (.pi k b A B) →
      Uses Γ true f p → Uses Γ b.consumes x q →
      Uses Γ true (.app f x) (.app b p q)
  | pack : Path S (.sigma b c A B) →
      Uses Γ b.consumes x p → Uses Γ c.consumes y q →
      Uses Γ true (.pack S x y) (.pack b c p q)
  | split : Typed Γ r R → Path R (.sigma b c A B) →
      Uses Γ true r p → Uses (.bind (.bind Γ b A) c B) true t q →
      Fits b (q.demand 1) → Fits c (q.demand 0) →
      Uses Γ true (.split r M t) (.split b c p q)

/-- A logical acceptance judgment. Emitting runnable code is a separate gate. -/
structure Accepted (Γ : Ctx n) (t A : Term n) (p : Plan n) : Prop where
  typed : HasType Γ t A
  context : ValidCtx Γ
  source : Valid t
  expected : Valid A
  usage : Uses Γ true t p
  budget : Budget Γ p.demand

end YutaCore
