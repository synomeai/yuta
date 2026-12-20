import K2

/-! K4.6c. Abstract carriers are rigid variables in the client's scope. -/
namespace Yuta.K2.Conv.AbstractClient
open Mixed

-- S, Answer, addKey : S → S, askKey : S → Answer.
-- Keys are parameters of the two imported operations.
def types := Ctx.bind (.bind .nil .ghostReuse (.univ 0)) .ghostReuse (.univ 0)
def addTy : Term 2 := .pi .many .linear (.var 1) (.var 2)
def api := Ctx.bind (.bind types .reuse addTy) .reuse
  (.pi .many .linear (.var 2) (.var 2))
def client : Term 4 := .lam .many .linear (.var 3) (.app (.var 1) (.app (.var 2) (.var 0)))
def resultTy : Term 4 := .pi .many .linear (.var 3) (.var 3)
def code : Code 2 := .lam (.app (.var 1) (.app (.var 2) (.var 0)))

theorem checked : ∃ p, Accepted api client resultTy p :=
  ⟨.bind true (.app (.var 1) (.app (.var 2) (.var 0))), checkSound (fuel := 8) rfl⟩
theorem emitted : compile 8 api client = some code := by rfl

structure SetOps (S : Type) where
  add : Nat → S → S
  ask : Nat → S → Bool
  law : ∀ k q s, ask q (add k s) = (q == k || ask q s)

variable {S T : Type}

-- First-order interpretation of the emitted fragment. No operation can
-- inspect the representation except through the supplied interface.
def eval (o : SetOps S) (k q : Nat) (s : S) : Code 3 → Option (Sum S Bool)
  | .var 0 => some (.inl s)
  | .app (.var 1) t => do
    let .inl a ← eval o k q s t | none
    return .inr (o.ask q a)
  | .app (.var 2) t => do
    let .inl a ← eval o k q s t | none
    return .inl (o.add k a)
  | _ => none

def run (o : SetOps S) (k q : Nat) (s : S) : Option Bool := do
  let .lam t ← compile 8 api client | none
  let .inr b ← eval o k q s t | none
  return b

theorem behavior (o : SetOps S) (k q : Nat) (s : S) :
    run o k q s = some (q == k || o.ask q s) := by
  simp [run,emitted,code,eval,Option.bind,o.law]

def Related (a : SetOps S) (b : SetOps T) (s : S) (t : T) :=
  ∀ q, a.ask q s = b.ask q t

variable {a : SetOps S} {b : SetOps T} {s : S} {t : T}

theorem Related.add (h : Related a b s t) (k : Nat) :
    Related a b (a.add k s) (b.add k t) := by
  intro q
  rw [a.law,b.law,h q]

theorem Related.history (h : Related a b s t) (ks : List Nat) :
    Related a b (ks.foldl (fun x k => a.add k x) s) (ks.foldl (fun x k => b.add k x) t) := by
  induction ks generalizing s t with
  | nil => exact h
  | cons k ks ih => exact ih (h.add k)

theorem exchange (h : Related a b s t) (k q : Nat) : run a k q s = run b k q t := by
  rw [behavior,behavior,h q]

-- An arbitrary conversion must justify preservation of the observations.
structure Migration (a : SetOps S) (b : SetOps T) where
  move : S → T
  preserves : ∀ s, Related a b s (move s)

theorem afterMove (m : Migration a b) (x : S) (ks : List Nat) (k q : Nat) :
    run a k q (ks.foldl (fun z i => a.add i z) x) =
    run b k q (ks.foldl (fun z i => b.add i z) (m.move x)) :=
  exchange ((m.preserves x).history ks) k q

-- Distinct variables cannot meet by beta reduction.
theorem rigid {n : Nat} {i : Fin n} {z : Term n} (p : Path (.var i) z) : z = .var i := by
  cases p with
  | refl => rfl
  | step e => cases e

theorem sameSlot {n : Nat} (i j : Fin n) : Join (.var i) (.var j) ↔ i = j := by
  constructor
  · rintro ⟨_,p,q⟩
    exact Term.var.inj ((rigid p).symm.trans (rigid q))
  · rintro rfl; exact .refl _

-- Slots are local; the module layer must track which abstract type
-- each occurrence denotes, including deliberate sharing via aliases.
structure Scope {I Origin : Type} {n : Nat} (origin : I → Origin) (slot : I → Fin n) : Prop where
  exactOrigins : ∀ i j, slot i = slot j ↔ origin i = origin j

theorem sameOrigin {I Origin : Type} {n : Nat} {origin : I → Origin} {slot : I → Fin n}
    (h : Scope origin slot) (i j : I) :
    Join (.var (slot i)) (.var (slot j)) ↔ origin i = origin j :=
  (sameSlot _ _).trans (h.exactOrigins i j)

-- Pilot for a resolved import table. Origin equality is supplied by the
-- module layer. Restrict this experiment to abstract Type 0 declarations.
variable {m n p : Nat} {O : Type}

def checkScope [DecidableEq O] (g : Ctx n) (origin : Fin m → O)
    (slot : Fin m → Fin n) : Bool :=
  decide (∀ i, modes g (slot i) = .ghostReuse ∧ lookup g (slot i) = .univ 0 ∧
    ∀ j, slot i = slot j ↔ origin i = origin j)

theorem checkScopeExact [DecidableEq O] (g : Ctx n) (origin : Fin m → O)
    (slot : Fin m → Fin n) :
    checkScope g origin slot = true ↔
    (∀ i, modes g (slot i) = .ghostReuse ∧ lookup g (slot i) = .univ 0) ∧ Scope origin slot := by
  simp only [checkScope,decide_eq_true_eq]
  exact ⟨fun h => ⟨fun i => ⟨(h i).1,(h i).2.1⟩,⟨fun i => (h i).2.2⟩⟩,
    fun ⟨h,s⟩ i => ⟨(h i).1,(h i).2,s.exactOrigins i⟩⟩

-- Keep the origin assignment fixed when combining already resolved scopes.
-- Only slots actually used for abstract types need this extra condition.
theorem reindex {origin : Fin m → O} {slot : Fin m → Fin n}
    (h : Scope origin slot) (ρ : Ren n p) :
    Scope origin (ρ ∘ slot) ↔ ∀ i j, ρ (slot i) = ρ (slot j) → slot i = slot j := by
  constructor
  · exact fun g i j e => (h.exactOrigins i j).mpr ((g.exactOrigins i j).mp e)
  · intro safe
    exact ⟨fun i j => Iff.trans ⟨safe i j,congrArg ρ⟩ (h.exactOrigins i j)⟩

-- Equality patterns alone miss a permutation of two distinct providers.
-- The owner table must come from the authoritative declaration environment.
def checkImports [DecidableEq O] (g : Ctx n) (owners : Fin n → Option O)
    (origin : Fin m → O) (slot : Fin m → Fin n) : Bool :=
  checkScope g origin slot && decide (∀ i, owners (slot i) = some (origin i))

theorem importSound [DecidableEq O] {g : Ctx n} {owners : Fin n → Option O}
    {origin : Fin m → O} {slot : Fin m → Fin n}
    (h : checkImports g owners origin slot = true) :
    (∀ i, owners (slot i) = some (origin i)) ∧
    (∀ i j, Join (.var (slot i)) (.var (slot j)) ↔ origin i = origin j) := by
  simp only [checkImports,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.2,sameOrigin ((checkScopeExact _ _ _).mp h.1).2⟩

end Yuta.K2.Conv.AbstractClient
