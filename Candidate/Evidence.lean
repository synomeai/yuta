import Candidate.Rules

namespace Yuta.Pilot.Checker
open Expr

inductive Error where
  | expectedSigma | unbound | mismatch | expectedSort | expectedPi | usage | capture
  | provider | phase | missingFact | exhausted | conversionRequired
  deriving Repr, DecidableEq

abbrev Result (α : Type) := Except Error α
structure Cert (p : Prop) : Type where
  down : p
abbrev Evidence (p : Prop) := Except Error (Cert p)

def entry : (g : Ctx) → (i : Nat) → Result { p : Binder × Expr // Slot g i p.1 p.2 }
  | [], _ => .error .unbound
  | (b,a)::_, 0 => .ok ⟨(b,rename Nat.succ a),.here⟩
  | _::g, i+1 => do
    let p ← entry g i
    return ⟨(p.val.1,rename Nat.succ p.val.2),.there p.property⟩

def reduce : (e : Expr) → Option {z // Head e z}
  | .app (.lam _ _ body) x => some ⟨instantiate body x,.beta⟩
  | .app f x => do
    let z ← reduce f
    return ⟨.app z.val x,.left z.property⟩
  | _ => none

def provider (runtime : Bool) : Nat → (a : Expr) → Except Error (Cert (Provider runtime a))
  | 0, _ => .error .exhausted
  | _+1, .sort (.type _) => .ok ⟨.type⟩
  | _+1, .sort .prop =>
    if h : runtime = false then .ok ⟨.prop h⟩ else .error .provider
  | k+1, .pi _ _ _ t => do
    let h ← provider runtime k t
    return ⟨.fn h.down⟩
  | k+1, .app f x => do
    let some z := reduce (.app f x) | throw .provider
    let h ← provider runtime k z.val
    return ⟨.expand z.property h.down⟩
  | _+1, _ => .error .provider

instance (b : Binder) (c : Cap) : Decidable (asks b c) := by
  cases c <;> unfold asks <;> infer_instance

def fact : Nat → (g : Ctx) → (c : Cap) → (a : Expr) → Except Error (Cert (Fact g c a))
  | 0, _, _, _ => .error .exhausted
  | _+1, _, _, .const "Nat" => .ok ⟨.nat⟩
  | _+1, _, .value, .sigma .. => .ok ⟨.sigmaV⟩
  | _+1, _, .share, .sigma b s _ _ =>
    if h : b.usage = .unrestricted ∧ s.usage = .unrestricted then .ok ⟨.sigmaS h.1 h.2⟩
    else .error .missingFact
  | _+1, _, .share, .sort _ => .ok ⟨.sort⟩
  | _+1, _, .share, .pi .unrestricted _ _ _ => .ok ⟨.fn⟩
  | k+1, g, .value, .pi _ b a t => do
    let h ← fact k ((b,a)::g) .value t
    return ⟨.result h.down⟩
  | _+1, g, c, .var i => do
    let p ← entry g i
    if w : asks p.val.1 c then return ⟨.param p.property w⟩
    else throw .missingFact
  | k+1, g, c, .lam b a t => do
    let h ← fact k ((b,a)::g) c t
    return ⟨.family h.down⟩
  | k+1, g, c, .app f x => do
    if let some z := reduce (.app f x) then
      let h ← fact k g c z.val
      return ⟨.expand z.property h.down⟩
    else
      let h ← fact k g c f
      return ⟨.atIndex h.down⟩
  | _+1, _, _, _ => .error .missingFact

def whenNeeded {P Q : Prop} [Decidable P] (check : Unit → Except Error (Cert Q)) :
    Evidence (P → Q) :=
  if h : P then (check ()).map fun v => ⟨fun _ => v.down⟩
  else .ok ⟨fun p => False.elim (h p)⟩

def supply (fuel : Nat) (g : Ctx) (b : Binder) (x : Expr) : Except Error (Cert (Supply g b x)) := do
  let v ← whenNeeded (P := asks b .value) fun _ => fact fuel g .value x
  let s ← whenNeeded (P := asks b .share) fun _ => fact fuel g .share x
  return ⟨fun c => by cases c; exact v.down; exact s.down⟩

def allowed (fuel : Nat) (g : Ctx) (b : Binder) (a : Expr) (u : Universe) :
    Except Error (Cert (Allowed g b a u)) := do
  let basic ← whenNeeded (P := b.requires ≠ {}) fun _ => do
    if h : b.phase = .erase then
      let p ← provider b.requires.value fuel a
      pure (Cert.mk (And.intro h p.down))
    else throw .provider
  let copy ← whenNeeded (P := b.usage = .unrestricted) fun _ =>
    fact fuel g .share a
  let repr ← whenNeeded (P := b.phase = .exist) fun _ => do
    if h : u ≠ .prop then
      let p ← fact fuel g .value a
      pure (Cert.mk (And.intro h p.down))
    else throw .phase
  return ⟨⟨by by_cases h : b.requires = {}; exact .inl h; exact .inr (basic.down h),copy.down,repr.down⟩⟩
end Yuta.Pilot.Checker
