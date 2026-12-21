import YutaB7
namespace Yuta.B7.Tests
open Game
def bits := [false,true]
def bit (mask i : Nat) := mask.testBit i
def small (d s g : Nat) : Arena Bool where
  safe x := bit s x.toNat
  goal x := bit g x.toNat
  next x a b := bit d (4*x.toNat + 2*a + b.toNat)
  actions := [0,1]
def batch (d : Nat) :=
  (List.range 4).flatMap fun s => (List.range 4).map fun g =>
    let game := small d s g
    audit game bits (synth game bits)
def results := (List.range 256).flatMap batch
#eval (results.length,results.count true)
#guard results.length == 4096 && results.all id

-- ask the provider, retry with a fallback on failure, always release before reissuing.
inductive Node | ready | waiting | fallback | done | lost deriving DecidableEq, Repr
open Node
def nodes := [ready,waiting,fallback,done,lost]
def flow (backup : Bool) : Arena Node where
  safe x := x != lost
  goal x := x == done
  actions := [0,1,2]
  next x c b := match x,c with
    | ready,0 => waiting
    | waiting,1 => if b then done else fallback
    | fallback,0 => waiting
    | fallback,2 => if backup then done else lost
    | done,0 => ready
    | _,_ => lost
def showPlan (b : Bool) :=
  let p := synth (flow b) nodes
  nodes.map fun s => (s,p.inside s,p.rank s,p.choose s)
#eval showPlan true
#eval showPlan false
theorem covers : ∀ s, s ∈ nodes := by intro s; cases s <;> simp [nodes]
#guard (certify (flow true) nodes covers).isSome
#guard (certify (flow false) nodes covers).isSome
#guard (synth (flow true) nodes).inside ready
#guard !(synth (flow false) nodes).inside ready
end Yuta.B7.Tests

namespace Yuta.B7.Tests
open Game
def manual (g : Arena Bool) (s : Bool) : Bool :=
  -- With only two states every reachable state is zero or one hop away.
  -- A reachable non-goal must force a goal on the very next transition:
  -- otherwise it has a self-loop, or neither state is a goal.
  [0,1].any fun first => [0,1].any fun second =>
    let command := fun x : Bool => if x then first else second
    bits.all fun x =>
      let reach := x == s || bits.any fun b => g.next s (command s) b == x
      !reach || (g.safe x && (g.goal x || bits.all fun b => g.goal (g.next x (command x) b)))
def comparisons := (List.range 256).flatMap fun d =>
  (List.range 4).flatMap fun s => (List.range 4).flatMap fun f =>
    let g := small d s f
    let p := synth g bits
    bits.map fun i => (p.inside i,manual g i)
#eval (comparisons.length, comparisons.count (true,true), comparisons.count (false,false))
#guard comparisons.all fun (a,b) => a == b

-- Generate executable code with explicit local proofs, independently of the search.
open Node
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
def checked (b : Bool) : Certificate Node (flow b) where
  plan := synth (flow b) nodes
  legal := by simp [flow]
  yes := by intro s; cases b <;> cases s <;> decide
  no := by intro s; cases b <;> cases s <;> decide

theorem service (b : Nat → Bool) :
    wins (flow true) (runCPU (machine (flow true) (checked true).plan) ready b) :=
  compiled _ _ _ (by decide) b
theorem noService {M : Type} (m : M) (choose : Node → M → Nat)
    (up : Node → M → Bool → M) (law : ∀ x u, choose x u ∈ (flow false).actions) :
    ¬ wins (flow false) (fun n => (controllerRun (flow false) (checked false).plan
        (ready,m) choose up n).1) :=
  impossible _ _ _ (by decide) m choose up law

def retry : Plan Node where
  inside _ := true
  rank _ := 0
  choose x := if x == waiting then 1 else 0
def waitOnly := state (flow false) retry ready (fun _ => false)
theorem liveLock (k : Nat) :
    waitOnly (2*k+1) = waiting ∧ waitOnly (2*k+2) = fallback := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    have h := ih.2
    have tick (n : Nat) : waitOnly (n+1) = (flow false).next (waitOnly n) (retry.choose (waitOnly n)) false := rfl
    rw [tick (2*k+2+1),tick (2*k+2),h]
    exact ⟨rfl,rfl⟩
end Yuta.B7.Tests
#print axioms Yuta.B7.Tests.service
#print axioms Yuta.B7.Tests.noService

namespace Yuta.B7.Tests
open Game Node
def poll (b : Nat → Bool) := state (flow false) retry ready b

theorem neverLost (b : Nat → Bool) (n : Nat) : poll b n ≠ lost := by
  induction n with
  | zero => intro e; cases e
  | succ n ih =>
    change (flow false).next (poll b n) (retry.choose (poll b n)) (b n) ≠ lost
    cases e : poll b n <;> cases v : b n <;> simp [flow,retry] <;> contradiction

theorem exactSupply (b : Nat → Bool) :
    wins (flow false) (poll b) ↔
    Trace.often (fun i => poll b i = waiting ∧ b i = true) := by
  have hit (i : Nat) :
      (flow false).goal (poll b (i+1)) = true ↔ poll b i = waiting ∧ b i = true := by
    change (flow false).goal ((flow false).next (poll b i) (retry.choose (poll b i)) (b i)) = true ↔ _
    cases poll b i <;> cases b i <;> decide
  constructor
  · intro h n
    obtain ⟨k,u,z⟩ := h.2 (n+1)
    cases k with
    | zero => omega
    | succ k => exact ⟨k,by omega,(hit k).mp z⟩
  · intro h
    refine ⟨fun n => ?_,?_⟩
    · simpa [flow] using neverLost b n
    · intro n
      obtain ⟨k,u,z⟩ := h n
      exact ⟨k+1,by omega,(hit k).mpr z⟩

def mistimed (n : Nat) := decide (n % 2 = 0)
theorem wrongTime :
    Trace.often (fun i => mistimed i = true) ∧ ¬ wins (flow false) (poll mistimed) := by
  have same (n : Nat) : poll mistimed n = waitOnly n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (flow false).next (poll mistimed n) (retry.choose (poll mistimed n)) (mistimed n) =
         (flow false).next (waitOnly n) (retry.choose (waitOnly n)) false
      rw [ih]
      by_cases odd : n%2 = 1
      · rw [show mistimed n = false from by simp [mistimed]; omega]
      · cases n with
        | zero => rfl
        | succ n =>
          have z : waitOnly (n+1) = fallback := by
            rw [show n+1 = 2*(n/2)+2 by omega]; exact (liveLock _).2
          rw [z]; rfl
  refine ⟨fun i => ⟨2*i,by omega,by simp [mistimed]⟩,?_⟩
  intro w
  obtain ⟨k,h,e⟩ := w.2 1
  rw [same] at e
  by_cases odd : k%2 = 1
  · rw [show k = 2*(k/2)+1 by omega,(liveLock _).1] at e; cases e
  · rw [show k = 2*((k-1)/2)+2 by omega,(liveLock _).2] at e; cases e
end Yuta.B7.Tests
#print axioms Yuta.B7.Tests.exactSupply
#print axioms Yuta.B7.Tests.wrongTime
