import research.UK0.Elimination
import research.ElimPrinciples

/- A semantic experiment for direct finite trees. Positions are those of
   actual Direct declarations. Runtime branches have no source indices. -/
namespace B64Elim
open InductiveReview UK0 YutaRun.Direct YutaCore YutaUsage

variable {d : Decl} {A X B T : Type}

-- A source payload may contain erased fields. Constructor shape is live.
def eraseTree (e : A → X) : Tree d A → Tree d X
  | .roll j a k => .roll j (e ∘ a) (fun i => eraseTree e (k i))

-- The indexed interface rules out simultaneous access to the original
-- subtree and its transformed value. It does not enforce use inside a method.
inductive Port (d : Decl) (X B : Type) : Bool → Type where
  | keep (t : Tree d X) : Port d X B false
  | down (v : B) : Port d X B true

abbrev Code (r : Route d) (X B : Type) :=
  ∀ j, (Data d j → X) → (∀ i, Port d X B (r j i)) → B

def choose (t : Tree d X) : (b : Bool) → (b = true → B) → Port d X B b
  | false, _ => .keep t
  | true, f => .down (f rfl)

def supply (r : Route d) (j : Tag d) (k : Kid d j → Tree d X)
    (rec : ∀ i, r j i = true → B) (i : Kid d j) : Port d X B (r j i) :=
  choose (k i) (r j i) (rec i)

def run (r : Route d) (code : Code r X B) : Tree d X → B :=
  eliminate r (fun _ => B) (fun j a k rec => code j a (supply r j k rec))

-- p may descend for proof only, even when r keeps a live subtree.
structure System (d : Decl) (A X B : Type) where
  p : Route d
  r : Route d
  M : Tree d A → Type
  source : Methods p M
  erase : A → X
  project : ∀ t, M t → B
  code : Code r X B

namespace System
variable (s : System d A X B)

def observed (t : Tree d A) : B :=
  s.project t (eliminate s.p s.M s.source t)

def erased (t : Tree d A) := run s.r s.code (eraseTree s.erase t)

def branch (j : Tag d) (a : Data d j → A) (k : Kid d j → Tree d A)
    (results : Kid d j → B) :=
  s.code j (s.erase ∘ a) (supply s.r j (fun i => eraseTree s.erase (k i))
    (fun i _ => results i))

theorem erasedStep (j : Tag d) (a : Data d j → A) (k : Kid d j → Tree d A) :
    s.erased (.roll j a k) = s.branch j a k (fun i => s.erased (k i)) := rfl

-- Only reachable child results are required in the necessary direction.
def Commutes : Prop :=
  ∀ j a k, s.observed (.roll j a k) = s.branch j a k (fun i => s.observed (k i))

theorem eraseIff : s.Commutes ↔ ∀ t, s.observed t = s.erased t := by
  constructor
  · intro h t
    induction t with
    | roll j a k ih => rw [h,erasedStep,funext ih]
  · intro h j a k
    rw [h,erasedStep,funext (fun i => h (k i))]

theorem independent (h : s.Commutes) {t u : Tree d A}
    (same : eraseTree s.erase t = eraseTree s.erase u) : s.observed t = s.observed u := by
  rw [s.eraseIff.mp h, s.eraseIff.mp h]
  exact congrArg (run s.r s.code) same

end System

-- Count each identity separately at all positions, including repeated
-- identities. Never infer conservation from total size alone.
def addRow (j : Tag d) (a : Data d j → Nat) (k : Kid d j → Nat) : Nat :=
  ((List.finRange (row d j).length).map fun i =>
    if h : (row d j).get i = .param then a ⟨i,h⟩
    else k ⟨i,by cases ht : (row d j).get i <;> simp_all⟩).sum

def stock (weight : X → T → Nat) (t : Tree d X) (id : T) : Nat :=
  fold (fun j a k => addRow j (fun i => weight (a i) id) k) t

namespace System
variable (s : System d A X B) (weight : X → T → Nat) (out : B → T → Nat)

def input (t : Tree d A) (id : T) := stock weight (eraseTree s.erase t) id

-- An untransformed child contributes its stock. A transformed child
-- contributes the resources of the recursive result passed to this branch.
def incoming (j : Tag d) (a : Data d j → A) (k : Kid d j → Tree d A) (id : T) :=
  addRow j (fun i => weight (s.erase (a i)) id) fun i =>
    if s.r j i then out (s.observed (k i)) id else s.input weight (k i) id

def Balanced : Prop :=
  ∀ j a k id, out (s.observed (.roll j a k)) id = s.incoming weight out j a k id

theorem balanceIff : s.Balanced weight out ↔
    ∀ t id, out (s.observed t) id = s.input weight t id := by
  have aux (j : Tag d) (a : Data d j → A) (k : Kid d j → Tree d A) (id : T)
      (ih : ∀ i, out (s.observed (k i)) id = s.input weight (k i) id) :
      s.incoming weight out j a k id = s.input weight (.roll j a k) id := by
    unfold incoming
    simp only [ih,ite_self]
    rfl
  constructor
  · intro h t id
    induction t with
    | roll j a k ih => exact (h j a k id).trans (aux j a k id ih)
  · intro h j a k id
    exact (h _ id).trans (aux j a k id (fun i => h (k i) id)).symm

theorem joint : s.Commutes ∧ s.Balanced weight out ↔
    ∀ t, s.observed t = s.erased t ∧ ∀ id, out (s.erased t) id = s.input weight t id := by
  rw [eraseIff,balanceIff]
  constructor
  · rintro ⟨h,b⟩ t
    exact ⟨h t,by rw [← h t]; exact b t⟩
  · intro h
    exact ⟨fun t => (h t).1,fun t => by rw [(h t).1]; exact (h t).2⟩
end System
end B64Elim

namespace B64Elim
open YutaCore YutaUsage GradeContracts

/-- Exact budget on the original child. This is independent of the
    budget of a new result and of any zero-demand index. -/
theorem uniqueConsumer (b : Mode) (keep down : D)
    (h : b = .pass .linear ∨ b = .pass .erased) :
    Fits b (keep + down) ↔
    ∃ r, ElimPrinciples.charge b.weight r = (keep,down) ∧
      ∀ r', ElimPrinciples.charge b.weight r' = (keep,down) → r' = r := by
  rw [← GradeContracts.fits]
  apply ElimPrinciples.determined
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

-- Connect logical obligations and runtime silence to existing accepted plans.
theorem checkedSlots {n : Nat} {Γ : Ctx n} {t A : Term n} {p : Plan n}
    (h : Accepted Γ t A p) (i : Fin n) :
    (modes Γ i = .index → p.demand i = 0 ∧ p.reads i = false) ∧
    (modes Γ i = .pass .erased → p.demand i = erased ∧ p.reads i = false) ∧
    (modes Γ i = .pass .linear → p.demand i = 1) := by
  refine ⟨fun e => ⟨?_,h.silent i (by rw [e]; rfl)⟩,
    fun e => ⟨?_,h.silent i (by rw [e]; rfl)⟩,fun e => ?_⟩ <;>
    rw [h.exact i (by rw [e]; rfl),e] <;> rfl

-- A branch can be called zero or two times. Checking a captured resource
-- just once is insufficient. The demand here is per invocation.
theorem noFixedCapture (a : D) :
    ¬ (∀ n : Q, Fits (.pass .linear) ((pair n n (Nat.le_refl _)) * a)) := by
  intro h
  specialize h 0
  have bad := (h 1).1
  change 1 ≤ 0 at bad
  omega

theorem noDischargeByErasure :
    ¬ Fits (.pass .linear) erased ∧ ¬ Fits (.pass .erased) 0 ∧
    ¬ Fits (.pass .linear) (1 + erased) ∧ Fits (.pass .linear) (1 + 0) := by decide

end B64Elim

namespace B64Elim.System
open InductiveReview UK0 YutaRun.Direct
variable {d : Decl} {A X B T : Type}
variable (s : System d A X B) (weight : X → T → Nat) (out : B → T → Nat)

-- A sufficient, compositional test. Independently quantify over typed
-- child results, including ones the closed program might never produce.
def Local : Prop :=
  ∀ j a k (ih : ∀ i, s.M (k i)),
    let v := fun i => s.project (k i) (ih i)
    let b := s.branch j a k v
    s.project (.roll j a k) (s.source j a k (fun i _ => ih i)) = b ∧
    ∀ id, out b id = addRow j (fun i => weight (s.erase (a i)) id)
      (fun i => if s.r j i then out (v i) id else s.input weight (k i) id)

theorem certify (h : s.Local weight out) :
    ∀ t, s.observed t = s.erased t ∧ ∀ id, out (s.erased t) id = s.input weight t id := by
  apply (s.joint weight out).mp
  constructor
  · intro j a k
    exact (h j a k (fun i => eliminate s.p s.M s.source (k i))).1
  · intro j a k id
    have step := h j a k (fun i => eliminate s.p s.M s.source (k i))
    exact (congrArg (fun b => out b id) step.1).trans (step.2 id)
end B64Elim.System
