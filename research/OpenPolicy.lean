import research.PolicyRefinement
import research.InternalCompletion

/-! B4.3c. A partial proposal constrains the same dependent family of
completions regardless of the order in which choices reach the receiver. -/
namespace OpenPolicy
open PolicyRefinement
variable {S C A O : Type}

-- Type and implementation are data. The last fields are checked against
-- these exact data, including the receiver's fixed policy and start state.
structure Draft (S A O : Type) where
  State : Type
  start : State
  step : Machine State A O
  invariant : State → Prop
  bound : S → State → Prop

structure Evidence (p : Policy S A O) (s : S) (d : Draft S A O) where
  rel : S → d.State → Prop
  init : rel s d.start
  inside : ∀ t c, rel t c → d.invariant c ∧ d.bound t c
  closed : Simulation p d.step rel

abbrev Complete (p : Policy S A O) (s : S) :=
  Σ d : Draft S A O, Evidence p s d

-- Any dependent presentation of residual choices can be used if it maps
-- back to a full draft. This law does not assume the map is surjective.
def residual {X : Type u} (p : Policy S A O) (s : S) (fill : X → Draft S A O) (x : X) :=
  Evidence p s (fill x)

theorem resume {X : Type u} {Y : Type v} (p : Policy S A O) (s : S)
    (fill : X → Draft S A O) (more : Y → X) (y : Y) :
    residual p s (fill ∘ more) y = residual p s fill (more y) := rfl

-- A product step exists only when the actual reply is allowed.
inductive Joint (p : Policy S A O) (s : S) (d : Draft S A O) : S → d.State → Prop
  | initial : Joint p s d s d.start
  | advance {t c} : Joint p s d t c → (a : A) → {u : S} →
      p t a (d.step c a).1 u → Joint p s d u (d.step c a).2

variable {p : Policy S A O} {s : S} {d : Draft S A O}

-- When the response fixes the public successor, every valid certificate
-- contains all product-reachable pairs.
theorem least (det : NextUnique p) (e : Evidence p s d) {t c}
    (h : Joint p s d t c) : e.rel t c := by
  induction h with
  | initial => exact e.init
  | advance _ a ok ih =>
    obtain ⟨_,other,next⟩ := e.closed _ _ ih a
    cases det _ _ _ _ _ other ok
    exact next

-- No requirement to invent a relation up front. In particular, silently
-- dropping illegal transitions in Joint would be unsound without totality.
theorem residual_iff (det : NextUnique p) (s : S) (d : Draft S A O) :
    Nonempty (Evidence p s d) ↔
    ∀ t c, Joint p s d t c →
      (d.invariant c ∧ d.bound t c) ∧ ∀ a, ∃ u, p t a (d.step c a).1 u := by
  constructor
  · rintro ⟨e⟩ t c reach
    have h := least det e reach
    refine ⟨e.inside t c h, fun a => ?_⟩
    obtain ⟨u,ok,_⟩ := e.closed t c h a
    exact ⟨u,ok⟩
  · intro ok
    refine ⟨⟨Joint p s d,.initial,fun t c h => (ok t c h).1,?_⟩⟩
    intro t c h a
    obtain ⟨u,valid⟩ := (ok t c h).2 a
    exact ⟨u,valid,.advance h a valid⟩

theorem guarantee (e : Evidence p s d) (xs : List A) :
    Permitted p s xs (observe d.step d.start xs) :=
  trace_sound e.closed e.init xs

-- A previous certificate can be transported if all steps it uses agree.
-- A changed reachable step can still pass by checking a new proof.
def transfer (e : Evidence p s d) (g : Machine d.State A O)
    (same : ∀ t c, e.rel t c → ∀ a, g c a = d.step c a) :
    Evidence p s {d with step := g} where
  rel := e.rel
  init := e.init
  inside := e.inside
  closed := by
    intro t c h a
    change ∃ u, p t a (g c a).1 u ∧ e.rel u (g c a).2
    rw [same t c h a]
    exact e.closed t c h a

-- Completion constraints can refer to the chosen evidence as well as the
-- draft. Their arrival order is independent of well-formedness order.
def remains (qs : List (Complete p s → Prop)) (x : Complete p s) : Prop :=
  ∀ q ∈ qs, q x

theorem order_independent {qs rs : List (Complete p s → Prop)}
    (order : qs.Perm rs) (x : Complete p s) :
    remains qs x ↔ remains rs x :=
  ⟨fun h q m => h q (order.mem_iff.mpr m), fun h q m => h q (order.mem_iff.mp m)⟩

-- Precisely the safe way to infer a required fact from an outer
-- approximation. Nonemptiness must come from a real completion.
theorem required (qs : List (Complete p s → Prop)) (upper fact : Complete p s → Prop)
    (cover : ∀ x, remains qs x → upper x) (witness : ∃ x, remains qs x)
    (all : ∀ x, upper x → fact x) :
    (∃ x, remains qs x) ∧ ∀ x, remains qs x → fact x :=
  ⟨witness,fun x h => all x (cover x h)⟩

end OpenPolicy

-- A separate object-language test of the dependency pattern, not an
-- embedding of the full simulation theorem. A single transition:
-- C : U, x : C, f : C ⊸ C, I : C → U, h : I x, k : I (f x).
namespace OpenPolicy.Core
open YutaCore YutaUsage YutaCheck InternalCompletion

def fnTy {n} (i : Fin n) : Term n := .pi .once lin (.var i) (.var i.succ)
def predTy {n} (i : Fin n) : Term n := .pi .many .index (.var i) (.univ 0)
def atX {n} (i x : Fin n) : Term n := .app (.var i) (.var x)
def after {n} (i f x : Fin n) : Term n := .app (.var i) (.app (.var f) (.var x))

def gamma : Ctx 6 :=
  .bind (.bind (.bind (.bind (.bind carrier lin (.var 0))
    lin (fnTy 1)) .index (predTy 2)) era (atX 0 2)) era (after 1 2 3)

-- Residual targets after each successive choice in gamma.
def target : Term 6 :=
  .sigma .index lin (.univ 0) (
  .sigma lin lin (.var 0) (
  .sigma lin lin (fnTy 1) (
  .sigma .index era (predTy 2) (
  .sigma era era (atX 0 2) (after 1 2 3)))))

def tailC : Term 6 :=
  .sigma lin lin (.var 5) (
  .sigma lin lin (fnTy 6) (
  .sigma .index era (predTy 7) (
  .sigma era era (atX 0 2) (after 1 2 3))))
def tailX : Term 6 :=
  .sigma lin lin (fnTy 5) (
  .sigma .index era (predTy 6) (
  .sigma era era (atX 0 6) (after 1 2 7)))
def tailF : Term 6 :=
  .sigma .index era (predTy 5) (
  .sigma era era (atX 0 5) (after 1 5 6))
def tailI : Term 6 := .sigma era era (atX 2 4) (after 3 4 5)

def offer (i j : Fin 6) : Term 6 :=
  .pack target (.var 5) (
  .pack tailC (.var 4) (
  .pack tailX (.var 3) (
  .pack tailF (.var 2) (
  .pack tailI (.var i) (.var j)))))

def attemptCore (i j : Fin 6) := check 12 gamma (offer i j) target
def capture : Plan 6 :=
  .pack .index lin .missing (.pack lin lin (.var 4) (.pack lin lin (.var 3)
    (.pack .index era .missing (.pack era era (.var 1) (.var 0)))))

theorem accepted : Accepted gamma (offer 1 0) target capture :=
  sound (fuel := 12) (by rfl)

example : attemptCore 0 1 = .error (.rejected .mismatch) := by rfl
example : attemptCore 1 1 = .error (.rejected .mismatch) := by rfl

-- Changing only f to an identity of the same type changes I (f x).
-- The old tail can no longer be attached.
def changed : Term 6 :=
  .pack target (.var 5) (.pack tailC (.var 4)
    (.pack tailX (.lam .once lin (.var 5) (.var 0))
      (.pack tailF (.var 2) (.pack tailI (.var 1) (.var 0)))))

example : check 12 gamma changed target = .error (.rejected .mismatch) := by rfl
example : capture.demand 0 = era.weight ∧ capture.demand 1 = era.weight ∧
    capture.demand 2 = 0 ∧ capture.demand 3 = lin.weight ∧
    capture.demand 4 = lin.weight ∧ capture.demand 5 = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Grade.ext <;> decide
example : YutaRun.emit capture =
    some (.pair .absent (.pair (.slot 4) (.pair (.slot 3) (.pair .absent .absent)))) := by rfl

end OpenPolicy.Core
