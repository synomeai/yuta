import Yuta.Kernel_Information
import Std

/-! Operations may change sorts. Only primitive tests and single
operations are supplied. Paths, refinement and contracts are derived. -/
namespace CompositionOrigin

structure Language (I : Type) (X : I → Type) where
  Op : I → I → Type
  act : {i j : I} → Op i j → X i → X j
  Test : I → Type
  read : {i : I} → Test i → X i → Prop

namespace Language
variable {I : Type} {X : I → Type} (L : Language I X) {i j k : I}

inductive Path : I → I → Type where
  | done {i : I} : Path i i
  | cons {i j k : I} : L.Op i j → Path j k → Path i k

def run {i j : I} : Path L i j → X i → X j
  | .done, x => x
  | .cons a p, x => run p (L.act a x)

def seq {i j k : I} : Path L i j → Path L j k → Path L i k
  | .done, q => q
  | .cons a p, q => .cons a (seq p q)

theorem run_seq (p : L.Path i j) (q : L.Path j k) (x : X i) :
    L.run (L.seq p q) x = L.run q (L.run p x) := by
  induction p <;> simp_all [seq,run]

def pull (p : L.Path i j) (Q : X j → Prop) (x : X i) := Q (L.run p x)

theorem pull_seq (p : L.Path i j) (q : L.Path j k) (Q : X k → Prop) :
    L.pull (L.seq p q) Q = L.pull p (L.pull q Q) := by
  funext x
  simp [pull,run_seq]

def Refines (x y : X i) := ∀ ⦃j⦄ (p : L.Path i j) (t : L.Test j),
  L.read t (L.run p x) → L.read t (L.run p y)

def Preserves (R : ∀ i, X i → X i → Prop) :=
  (∀ ⦃i⦄ (x y : X i), R i x y → ∀ t, L.read t x → L.read t y) ∧
  (∀ ⦃i j⦄ (o : L.Op i j) (x y : X i), R i x y → R j (L.act o x) (L.act o y))

theorem stable : L.Preserves (fun _ => L.Refines) :=
  ⟨fun _ _ _ h t => h .done t, fun _ _ a _ _ h _ p t => h (.cons a p) t⟩

theorem greatest {R} (h : L.Preserves R) {x y : X i} (e : R i x y) : L.Refines x y := by
  intro j p t
  induction p with
  | done => exact h.1 _ _ e t
  | cons a p ih => exact ih (h.2 a _ _ e) t

theorem run_refines (p : L.Path i j) {x y : X i} (h : L.Refines x y) :
    L.Refines (L.run p x) (L.run p y) := by
  intro k q t
  simpa only [L.run_seq] using h (L.seq p q) t

/-- It suffices to check the new test at its own sort. -/
def Redundant (Q : X j → Prop) := ∀ x y, L.Refines x y → Q x → Q y

theorem redundant_iff (Q : X j → Prop) :
    (∀ ⦃i⦄ (p : L.Path i j) (x y : X i), L.Refines x y → L.pull p Q x → L.pull p Q y) ↔
    L.Redundant Q :=
  ⟨fun h => h .done, fun h _ p _ _ e => h _ _ (L.run_refines p e)⟩

/-- A property with no new distinctions is a union of intersections
of positive client tests. The unions need not be finite or executable. -/
theorem basis (Q : X i → Prop) :
    L.Redundant Q ↔ ∀ y, Q y ↔ ∃ x, Q x ∧ L.Refines x y := by
  constructor
  · intro h y
    exact ⟨fun a => ⟨y,a,fun _ _ _ b => b⟩,fun ⟨x,a,e⟩ => h x y e a⟩
  · exact fun h x y e a => (h y).mpr ⟨x,a,e⟩

/-- The information required to preserve every client in both directions. -/
def Same (x y : X i) := L.Refines x y ∧ L.Refines y x

theorem same_iff (x y : X i) :
    L.Same x y ↔ ∀ ⦃j⦄ (p : L.Path i j) (t : L.Test j),
      L.read t (L.run p x) ↔ L.read t (L.run p y) :=
  ⟨fun h _ p t => ⟨h.1 p t,h.2 p t⟩,fun h => ⟨fun _ p t => (h p t).mp,
    fun _ p t => (h p t).mpr⟩⟩

/-- An encoding recovers every future test exactly when each fibre
lies in a single contextual equivalence class. -/
theorem sufficient {M : Type} (send : X i → M) :
    (∀ j (p : L.Path i j) (t : L.Test j), ∃ answer : M → Prop,
      ∀ x, answer (send x) ↔ L.read t (L.run p x)) ↔
    ∀ x y, send x = send y → L.Same x y := by
  constructor
  · intro h x y e
    exact (L.same_iff x y).mpr fun j p t =>
      (Yuta.Information.factor send _).mp (h j p t) x y e
  · intro h j p t
    exact (Yuta.Information.factor send _).mpr fun x y e =>
      (L.same_iff x y).mp (h x y e) p t

/-- Recover the observable quotient of an operation from all its
backward tests. With separating tests this determines the operation. -/
theorem recover (p q : L.Path i j) :
    (∀ x, L.Same (L.run p x) (L.run q x)) ↔
    ∀ ⦃k⦄ (r : L.Path j k) (t : L.Test k),
      L.pull (L.seq p r) (L.read t) = L.pull (L.seq q r) (L.read t) := by
  simp only [same_iff,pull_seq,funext_iff,pull,eq_iff_iff]
  constructor
  · exact fun h _ r t x => h x r t
  · exact fun h x _ r t => h r t x

/-- Multi-input substitution is covered when fixing all but one
argument produces an admissible operation in each slot. -/
theorem twoSlots (f : X i → X j → X k)
    (left : ∀ b, ∃ p : L.Path i k, ∀ a, L.run p a = f a b)
    (right : ∀ a, ∃ p : L.Path j k, ∀ b, L.run p b = f a b)
    {a a' : X i} {b b' : X j} (u : L.Refines a a') (v : L.Refines b b') :
    L.Refines (f a b) (f a' b') := by
  obtain ⟨p,h⟩ := left b
  obtain ⟨q,g⟩ := right a'
  intro m r t e
  have d := L.run_refines p u r t
  have z := L.run_refines q v r t
  simp only [h,g] at d z
  exact z (d e)

end Language

/-! The grammar alone cannot choose terminal observations. Two Bool
bits with identity-only transitions suffice. -/
namespace Terminal
abbrev Bits := Bool × Bool

def experiments (access : Bool → Bool) : Language Unit (fun _ => Bits) where
  Op _ _ := Unit
  act _ x := x
  Test _ := Bool
  read i x := (if access i then x.1 else x.2) = true

theorem unchanged (access) {i j} (p : (experiments access).Path i j) (x : Bits) :
    (experiments access).run p x = x := by
  induction p with
  | done => rfl
  | cons _ _ h => exact h

theorem notForced :
    (experiments (fun _ => true)).Same (i := ()) (true,true) (true,false) ∧
    ¬ (experiments id).Same (i := ()) (true,true) (true,false) := by
  constructor
  · rw [Language.same_iff]
    intro j p t
    rw [unchanged,unchanged]
    rfl
  · intro h
    exact Bool.noConfusion (show false = true from h.1 .done false rfl)

/-- Redundant as information, not expressible as a single probe. -/
theorem notSingle :
    let conjunction := fun x : Bits => x.1 = true ∧ x.2 = true
    (experiments id).Redundant (j := ()) conjunction ∧
    ¬ ∃ (p : (experiments id).Path () ()) (t : Bool),
      ∀ x, conjunction x ↔ (experiments id).read (i := ()) t ((experiments id).run p x) := by
  intro conjunction
  constructor
  · exact fun _ _ e h => ⟨e .done true h.1,e .done false h.2⟩
  · rintro ⟨p,t,e⟩
    simp only [unchanged] at e
    change Bool at t
    cases t
    · exact Bool.noConfusion ((e (false,true)).mpr rfl).1
    · exact Bool.noConfusion ((e (true,false)).mpr rfl).2
end Terminal
end CompositionOrigin
