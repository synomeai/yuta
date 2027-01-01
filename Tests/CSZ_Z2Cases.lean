import Yuta.Kernel_CSZ_Z2
namespace Z2

theorem collision {W V : Type} {ok : W → Prop} {see : W → V}
    (x y : W) (e : see x = see y) (yes : ok x) (no : ¬ ok y) : ¬ Checks ok see :=
  fun h => no (((Yuta.Information.factor see ok).mp h x y e).mp yes)

-- E1. A carry must survive when the specified result is an unbounded sum.
theorem carry : ¬ Executes (fun _ => True) (fun p : Nat × Nat => (p.1+p.2)%2)
    (fun p n => n = p.1+p.2) := by
  rintro ⟨f,h⟩
  have x : f 0 = 0 := h (0,0) trivial
  have y : f 0 = 2 := h (1,1) trivial
  omega

-- E2. Audit the original length claim, then discard it for reads.
abbrev Access := List Nat × Nat × Nat
def valid (w : Access) := w.2.1 = w.1.length ∧ w.2.2 < w.2.1
def readView (w : Access) := (w.1,w.2.2)
theorem bounds :
    (¬ Checks valid readView) ∧
    Executes valid readView (fun w a => w.1[w.2.2]? = some a) := by
  refine ⟨collision ([7],1,0) ([7],2,0) rfl (by simp [valid]) (by simp [valid]),?_⟩
  refine ⟨fun p => (p.1[p.2]?).getD 0,fun w h => ?_⟩
  have lt := Nat.lt_of_lt_of_eq h.2 h.1
  simp [readView,List.getElem?_eq_getElem lt]

-- E3. Sorting must preserve multiplicity, even when length and order agree.
def sortedCopy (ys : List Nat) := ys.Pairwise (· ≤ ·) ∧ List.Perm [1,0] ys
theorem multiplicity : ¬ Checks sortedCopy (fun ys => (ys.length,ys.Pairwise (· ≤ ·))) := by
  refine collision [0,1] [0,0] (by simp) ⟨by simp,.swap ..⟩ ?_
  intro h
  have e := h.2.count_eq 1
  contradiction

-- E4. Distinct names can refer to the same location.
def distinct (p : Nat × Nat) := p.1 ≠ p.2
theorem alias : ¬ Checks distinct (fun _ => (7,7)) :=
  collision (0,1) (0,0) rfl (by simp [distinct]) (by simp [distinct])

-- E5. Closing a current handle requires its generation.
def current (p : Nat × Nat) := p.1 = p.2
theorem stale : ¬ Checks current Prod.snd :=
  collision (1,1) (0,1) rfl rfl (by simp [current])

-- E6. Two returns are insufficient if one loan is returned twice.
theorem loans : ¬ Checks (List.Perm [0,1] : List Nat → Prop) List.length :=
  collision [0,1] [0,0] rfl (.refl _) (fun h => by have := h.count_eq 1; contradiction)

-- E7. A final unlocked state alone cannot witness mutual exclusion.
def safe (ns : List Nat) := ∀ k ∈ ns, k ≤ 1
theorem overlap : ¬ Checks safe (fun ns => ns.getLast?) :=
  collision [1,0] [1,2,1,0] rfl (by simp [safe]) (by simp [safe])

-- E8. With no deadline, no fixed observation horizon decides eventual reply.
def reply (t : Nat → Bool) := ∃ i, t i = true
theorem horizon (k : Nat) : ¬ Checks reply (fun t => fun i : Fin k => t i.val) := by
  refine collision (fun i => decide (i ≥ k)) (fun _ => false) ?_ ⟨k,by simp⟩ (by simp [reply])
  funext i
  simp [Nat.not_le.mpr i.isLt]

-- E9. Even two bijective codecs can disagree on every old message.
theorem migration : (∀ b : Bool, (!(!b)) = b) ∧ (∀ b : Bool, (!(id b)) ≠ b) := by decide

-- E10. Observing the new driver alone forgets outstanding requests.
def drained (w : Nat × Nat) := w.1 = 0
theorem handoff : ¬ Checks drained Prod.snd :=
  collision (0,1) (1,1) rfl rfl (by simp [drained])
#print axioms bounds
#print axioms horizon
end Z2

namespace Z2
-- Without version tags, a single decoder must respect collisions across versions.
theorem crossVersion {A B : Type} [Nonempty A] (old new : A → B) :
    (∃ decode : B → A, ∀ a, decode (old a) = a ∧ decode (new a) = a) ↔
    ∀ x y : Bool × A,
      (if x.1 then new x.2 else old x.2) = (if y.1 then new y.2 else old y.2) →
        x.2 = y.2 := by
  let enc := fun x : Bool × A => if x.1 then new x.2 else old x.2
  have h := exactIff (fun _ => True) enc Prod.snd
  constructor
  · rintro ⟨d,p⟩ x y
    apply h.mp _ x y trivial trivial
    refine ⟨d,?_⟩
    rintro ⟨b,a⟩ _
    cases b
    · exact (p a).1
    · exact (p a).2
  · intro ok
    obtain ⟨d,p⟩ := h.mpr (fun x y _ _ => ok x y)
    exact ⟨d,fun a => ⟨p (false,a) trivial,p (true,a) trivial⟩⟩

-- A driver's active generation need not encode the old queue.
-- A guard demanding a drained queue cannot depend on generation alone.
theorem allowSwitch : Checks drained (fun w => decide (w.1 = 0)) :=
  ⟨fun b => b = true,fun w => by simp [drained]⟩

#print axioms crossVersion
end Z2
