import K7.Check

namespace Yuta.K7
open Mixed

-- Project to compact de Bruijn slots. A split binds exactly the live fields.
inductive Code where
  | var (i : Nat)
  | lam (body : Code)
  | app (f x : Code)
  | pack (x y : Option Code)
  | split (r body : Code)
  deriving Repr

abbrev Layout (n : Nat) := Fin n → Option Nat

def extend (keep : Bool) (ρ : Layout n) : Layout (n+1) :=
  if keep then Fin.cases (some 0) (fun i => (ρ i).map Nat.succ) else Fin.cases none ρ

def layout : {n : Nat} → Ctx n → Layout n
  | _, .nil => Fin.elim0
  | _, .bind Γ b _ => extend (live b) (layout Γ)

def directLayout : {n : Nat} → Ctx n → Layout n
  | _, .nil => Fin.elim0
  | _, .bind Γ b _ =>
    if live b then slot (some 0) (fun i => (directLayout Γ i).map Nat.succ)
    else slot none (directLayout Γ)

@[csimp] theorem layout_direct : @layout = @directLayout := by
  funext n g
  induction g with
  | nil => rfl
  | bind g b a ih =>
    rw [layout,directLayout,ih]
    unfold extend
    split <;> funext i <;> cases i using Fin.cases <;> rfl

def emit {n : Nat} (ρ : Layout n) : Plan n → Option Code
  | .missing => none
  | .var i => (ρ i).map .var
  | .lam b p => do
    let c ← emit (extend b ρ) p
    return if b then .lam c else c
  | .app p q => return .app (← emit ρ p) (← emit ρ q)
  | .pack b c p q => do
    let x ← if b then some <$> emit ρ p else some none
    let y ← if c then some <$> emit ρ q else some none
    return .pack x y
  | .split b c r t => return .split (← emit ρ r) (← emit (extend c (extend b ρ)) t)

def compile (fuel : Nat) (Γ : Ctx n) (t : Term n) : Option Code := do
  let (_,p) ← check fuel Γ t
  emit (layout Γ) p

-- Pure strict reference machine. No operation or permission can be minted here.
inductive Value where
  | atom (id : Nat)
  | closure (body : Code) (env : List Value)
  | pair (first second : Option Value)
  deriving Repr

def push (x : Option Value) (env : List Value) : List Value :=
  match x with | some v => v :: env | none => env

def run : Nat → List Value → Code → Option Value
  | 0, _, _ => none
  | _+1, env, .var i => env[i]?
  | _+1, env, .lam t => some (.closure t env)
  | f+1, env, .app g x => do
    let .closure body saved ← run f env g | none
    let v ← run f env x
    run f (v :: saved) body
  | f+1, env, .pack x y => do
    let a ← match x with | none => some none | some p => some <$> run f env p
    let b ← match y with | none => some none | some q => some <$> run f env q
    return .pair a b
  | f+1, env, .split r t => do
    let .pair x y ← run f env r | none
    run f (push y (push x env)) t

theorem openPack {f : Nat} {env : List Value} {x y t : Code} {a b : Value}
    (l : run f env x = some a) (r : run f env y = some b) :
    run (f+2) env (.split (.pack (some x) (some y)) t) =
      run (f+1) (b :: a :: env) t := by
  simp [run,l,r,push]

end Yuta.K7
