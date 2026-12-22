import Std

-- Generated from verified local tables in Examples/B32/Plan.
namespace PlannedCircuit

def gate0 : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

def gate1 : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => true

def gate2 : Bool → Bool → Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => false

def circuit (a b c d e f : Bool) := (gate2 (gate1 (gate0 a d) (gate0 b e)) (gate0 c f))

theorem realizes : ∀ a b c d e f : Bool,
    circuit a b c d e f = true ↔ (a,b,c) = (d,e,f) := by decide

end PlannedCircuit
