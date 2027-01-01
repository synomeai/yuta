import Yuta.Kernel_JointRows
namespace CompositionOrigin

/-! Can compatibility of a value and a heap be split into independent
tests? This is a question about information, not choice of syntax. -/
namespace Contract
open Yuta.Decision.Requirements (Independent independent_iff)

theorem needIndex : ¬ Independent (fun (v : Bool) (h : Bool → Prop) => h v) := by
  intro h
  have g := (independent_iff _).mp h
  exact Bool.noConfusion (g true false (· = true) (· = false) rfl rfl)
end Contract

namespace Space
/-! Identical observations, different spatial structures. -/
abbrev S := Fin 3
def coins (a b c : S) := a.val + b.val = c.val
def exclusive (a b c : S) := (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c)

variable {A : Type} [Zero A]

/-- Commutativity makes one direction of reassociation sufficient. -/
structure Laws (J : A → A → A → Prop) : Prop where
  zero : ∀ a, J 0 a a
  swap : ∀ {a b c}, J a b c → J b a c
  det : ∀ {a b c d}, J a b c → J a b d → c = d
  cancel : ∀ {a b c d}, J a b c → J a d c → b = d
  positive : ∀ {a b}, J a b 0 → a = 0
  reassoc : ∀ {a b c d x}, J a b x → J x c d → ∃ y, J b c y ∧ J a y d

variable {J : A → A → A → Prop}

theorem Laws.unit (h : Laws J) (a c : A) : J 0 a c ↔ a = c :=
  ⟨h.det (h.zero a), fun e => e ▸ h.zero a⟩

theorem Laws.assoc (h : Laws J) (a b c d : A) :
    (∃ x, J a b x ∧ J x c d) ↔ ∃ y, J b c y ∧ J a y d := by
  refine ⟨fun ⟨_,u,v⟩ => h.reassoc u v, ?_⟩
  rintro ⟨_,u,v⟩
  obtain ⟨x,p,q⟩ := h.reassoc (h.swap u) (h.swap v)
  exact ⟨x,h.swap p,h.swap q⟩

/-- Reading a token stays enabled after any compatible extension. -/
theorem Laws.localRead (h : Laws J) (a b c : A) (j : J a b c) (ne : a ≠ 0) : c ≠ 0 :=
  fun e => ne (h.positive (e ▸ j))

theorem ambiguity :
    Laws coins ∧ Laws exclusive ∧ coins 1 1 2 ∧ ¬ ∃ c, exclusive 1 1 c := by
  refine ⟨?_,?_,rfl,?_⟩
  · constructor <;> unfold coins S <;> try (intros; omega)
    intro a b c d x u v
    exact ⟨⟨b.val+c.val,by omega⟩,rfl,by simp; omega⟩
  · constructor <;> unfold exclusive <;> try grind
    intro a b c d x h g
    by_cases e : a = 0
    · exact ⟨d,by grind,by grind⟩
    · exact ⟨0,by grind,by grind⟩
  · unfold exclusive; simp

/-- If every fragment has a probe, their conjunction needs no
primitive join test. Subtraction is the operational assumption. -/
theorem splitByTests (a b w : Nat) :
    a + b = w ↔ a ≤ w ∧ ∀ n, (n ≤ w - a ↔ n ≤ b) := by
  constructor
  · intro e; constructor <;> intros <;> omega
  · rintro ⟨g,h⟩
    have := h b
    have := h (w-a)
    omega

theorem incomplete :
    (∀ n, n ≤ 1 → (n ≤ 2 - 1 ↔ n ≤ 3 - 1)) ∧
    1 + 1 = (2 : Nat) ∧ 1 + 1 ≠ (3 : Nat) := by
  refine ⟨?_,rfl,by decide⟩
  intro n e; omega
end Space

namespace Pool
/-! Slots are either available, owned by a reachable handle, or lost.
Only the specified transitions are allowed. -/
structure S where
  free : Nat
  live : Nat
  lost : Nat
def total (s : S) := s.free + s.live + s.lost
inductive Step : S → S → Prop where
  | alloc : Step ⟨a+1,b,c⟩ ⟨a,b+1,c⟩
  | release : Step ⟨a,b+1,c⟩ ⟨a+1,b,c⟩
  | forget : Step ⟨a,b+1,c⟩ ⟨a,b,c+1⟩

inductive Reach : S → S → Prop where
  | refl : Reach s s
  | one : Step s t → Reach s t
  | seq : Reach s t → Reach t u → Reach s u

theorem bounds {s t} (r : Reach s t) : total s = total t ∧ s.lost ≤ t.lost := by
  induction r with
  | refl => exact ⟨rfl,Nat.le_refl _⟩
  | one h => cases h <;> simp [total] <;> omega
  | seq _ _ h k => exact ⟨h.1.trans k.1,Nat.le_trans h.2 k.2⟩

def bank (s : S) : S := ⟨s.free + s.live,0,s.lost⟩
theorem collect (s : S) : Reach s (bank s) ∧ Reach (bank s) s := by
  obtain ⟨a,b,c⟩ := s
  unfold bank
  induction b generalizing a with
  | zero => exact ⟨.refl,.refl⟩
  | succ b ih =>
    have e := ih (a+1)
    simp only [Nat.add_right_comm a 1 b,Nat.add_succ] at e ⊢
    exact ⟨.seq (.one .release) e.1,.seq e.2 (.one .alloc)⟩

theorem lose (a c n : Nat) : Reach ⟨a+n,0,c⟩ ⟨a,0,c+n⟩ := by
  induction n generalizing c with
  | zero => exact .refl
  | succ n ih =>
    rw [show c + (n+1) = c+1+n by omega]
    exact .seq (.one .alloc) (.seq (.one .forget) (ih (c+1)))

theorem exactReach (s t : S) :
    Reach s t ↔ total s = total t ∧ s.lost ≤ t.lost := by
  refine ⟨bounds,fun h => .seq (collect s).1 (.seq ?_ (collect t).2)⟩
  have e := lose (t.free+t.live) s.lost (t.lost-s.lost)
  unfold total at h
  rwa [show t.free+t.live+(t.lost-s.lost) = s.free+s.live by omega,
    show s.lost+(t.lost-s.lost) = t.lost by omega] at e

/-- All equality-valued invariants, without assuming additivity. -/
theorem universal {D : Type} (f : S → D) :
    (∀ s t, Step s t → f s = f t) ↔ ∃ g : Nat → D, ∀ s, f s = g (total s) := by
  constructor
  · intro h
    have ext {s t} (e : Reach s t) : f s = f t := by
      induction e with
      | refl => rfl
      | one p => exact h _ _ p
      | seq _ _ a b => exact a.trans b
    refine ⟨fun n => f ⟨n,0,0⟩,fun s => Eq.symm (ext ((exactReach _ _).mpr ?_))⟩
    simp [total]
  · rintro ⟨g,h⟩ s t e
    rw [h,h,(bounds (.one e)).1]
end Pool
end CompositionOrigin
