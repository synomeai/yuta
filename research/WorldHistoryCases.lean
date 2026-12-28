import research.WorldHistory
import research.WorldGuarantee
namespace Z3

-- E2: two setters look identical at the instant of writing.
namespace ArrayCell
inductive Op where
  | write (v : Bool) | get

def step (p : Bool × Option Bool) : Op → Bool × Option Bool
  | .write v => (v,none)
  | .get => (p.1,some p.1)
def out (h : List Op) := (h.foldl step (false,none)).2

theorem writes :
    (∀ h, out (h++[.write false]) = out (h++[.write true])) ∧
    act out (.write false) ≠ act out (.write true) := by
  constructor
  · intro h; simp [out,step]
  · intro eq
    have bad := (operation ..).mp eq [] [.get]
    contradiction
end ArrayCell

-- E5: arbitrary exact generation numbers cannot be folded into a wrapping counter.
namespace Generation
inductive Op where
  | reopen | test (id : Nat)
  deriving DecidableEq

def out (h : List Op) : Option Bool :=
  match h.getLast? with
  | some (.test i) => some (decide (h.count .reopen = i))
  | _ => none

def epoch (n : Nat) := List.replicate n Op.reopen

theorem probe (m n : Nat) :
    out (epoch m ++ [.test n]) = some (decide (m = n)) := by
  simp [out,epoch,List.count_append]

theorem unbounded {S J : Type} {mem : List Op → S} {op : Op → J}
    (mach : Machine out mem op) : Function.Injective (mem ∘ epoch) := by
  intro m n e
  have t := (distinguish ..).mp ((lower mach).1 _ _ e) [.test n]
  simpa [probe] using t

theorem tags (m n : Nat) (eq : act out (.test m) = act out (.test n)) : m = n := by
  have t := (operation ..).mp eq (epoch m) []
  simpa [probe] using t

theorem noWrap (k : Nat) (hk : k > 0) :
    ¬ ∃ d : Nat → State out, ∀ n, d (n%k) = save out (epoch n) := by
  rintro ⟨d,h⟩
  have e : save out (epoch k) = save out (epoch 0) := by rw [← h,← h 0]; simp
  have z := unbounded (canonical out) (a₁ := k) (a₂ := 0) e
  omega
end Generation

-- E8: observing only expiry, two pending timers can require many ticks to separate.
namespace Timer
def out (d : Nat) (h : List Unit) := decide (d ≤ h.length)
theorem delay (k : Nat) :
    (∀ t : List Unit, t.length ≤ k → out (k+2) t = out (k+2) (()::t)) ∧
    save (out (k+2)) [] ≠ save (out (k+2)) [()] := by
  constructor
  · intro t h
    have a : ¬ k + 2 ≤ t.length := by omega
    have b : ¬ k + 2 ≤ t.length + 1 := by omega
    simp [out,a,b]
  · intro eq
    have t := (distinguish ..).mp eq (List.replicate (k+1) ())
    simp [out] at t
end Timer

-- E9: a version bit can be removed exactly when every byte has one meaning.
namespace Codec
def encode (w : Bool × Bool) := xor w.1 w.2
def interpret (w : Bool × Bool) := [w.2]
def out (h : List Bool) := if h.length ≥ 2 then h.head? else none
theorem conflict :
    ¬ ∃ d : Bool → State out, ∀ w, d (encode w) = save out (interpret w) := by
  intro h
  have t := (upgrade encode interpret out).mp h (false,false) (true,true) rfl [false]
  contradiction
end Codec

-- E10: returning no data for both rejection and success loses the operation guard.
namespace Handoff
inductive Op where
  | drain | switch
def step (p : Bool × Option Unit) : Op → Bool × Option Unit
  | .drain => (true,some ())
  | .switch => (p.1,if p.1 then some () else none)
def out (h : List Op) := (h.foldl step (false,some ())).2
theorem guard :
    out [] = out [.drain] ∧ save out [] ≠ save out [.drain] ∧
    save (fun _ : List Op => ()) [] = save (fun _ : List Op => ()) [.drain] := by
  refine ⟨rfl,?_,(distinguish ..).mpr (fun _ => rfl)⟩
  intro eq
  have t := (distinguish ..).mp eq [.switch]
  contradiction
end Handoff
#print axioms Generation.noWrap
#print axioms Timer.delay
end Z3

-- Z2's ambiguity persists even if both competing summaries support online update.
namespace Z3.Policy
abbrev Device := Fin 3
def failed (h : List Device) := (h.getLast?).getD 0
def choose (view : Device → Bool) (h : List Device) := view (failed h)
def online (view : Device → Bool) :
    Machine (choose view) (choose view) (@id Device) where
  step i _ := view i
  output := id
  update h a := by simp [choose,failed]
  correct _ := rfl

def works {S : Type} (s : List Device → S) :=
  ∃ use : S → Device, ∀ h, use (s h) ≠ failed h

theorem policies : works (choose Z2.left) ∧ works (choose Z2.right) := by
  obtain ⟨⟨l,p⟩,⟨r,q⟩⟩ := Z2.alternatives
  exact ⟨⟨l,fun h => Ne.symm (p (failed h) trivial)⟩,⟨r,fun h => Ne.symm (q (failed h) trivial)⟩⟩

theorem noLeastOnline {S : Type} (s : List Device → S)
    (l : ∀ x y, choose Z2.left x = choose Z2.left y → s x = s y)
    (r : ∀ x y, choose Z2.right x = choose Z2.right y → s x = s y) : ¬ works s := by
  rintro ⟨u,e⟩
  apply Z2.noLeast (fun i => s [i]) (fun i j => l [i] [j]) (fun i j => r [i] [j])
  exact ⟨u,fun i _ => Ne.symm (e [i])⟩

-- Reporting all admissible actions is stronger than selecting one.
theorem exactMenu (i j : Device)
    (e : save (fun h => Z2.other (failed h)) [i] =
         save (fun h => Z2.other (failed h)) [j]) : i = j := by
  have t := (distinguish ..).mp e []
  have p : (i ≠ i) = (j ≠ i) := congrFun t i
  exact (Classical.byContradiction fun ne => (Eq.mpr p (Ne.symm ne)) rfl)
#print axioms noLeastOnline
end Z3.Policy

namespace Z3
-- An extra, non-updatable bit can be discarded during migration.
def flag (h : List Unit) := decide (h.length = 2)
theorem convertibleOnly :
    (∃ d : Bool → State (fun _ : List Unit => ()), ∀ h, d (flag h) = save (fun _ => ()) h) ∧
    ¬ Nonempty (Machine (fun _ => ()) flag (@id Unit)) := by
  refine ⟨(migrate ..).mpr (fun _ _ _ _ => rfl),?_⟩
  intro h
  have bad := ((implementable ..).mp h).2 [] [()] () () rfl rfl
  contradiction

-- A transition system and its initial state alone do not choose the observer.
def parity (h : List Unit) := h.length % 2
def flip (_ : Unit) (s : Nat) := (s+1)%2

def observe (p : Nat → Bool) :
    Machine (p ∘ parity) parity (@id Unit) where
  step := flip
  output := p
  correct _ := rfl
  update h _ := by
    simp [flip,parity,Nat.add_mod]

theorem observers :
    save ((fun _ => false) ∘ parity) [] = save ((fun _ => false) ∘ parity) [()] ∧
    save ((fun n => decide (n=0)) ∘ parity) [] ≠
      save ((fun n => decide (n=0)) ∘ parity) [()] := by
  refine ⟨(distinguish ..).mpr (fun _ => rfl),?_⟩
  intro h
  have bad := (distinguish ..).mp h []
  contradiction
end Z3
