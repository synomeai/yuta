import research.DerivationMinimum
import research.History
import Yuta.Surface.NativeRun

/-! A typed application interface for whole modules. The client chooses an
argument and a result annotation. It can observe rejection, and at every
accepted prefix the existing native view at any evaluation and view depth.
Quotient operations use representatives directly, never a history table. -/
namespace Yuta.TypedExecution
open Foundation Admission Term Surface Surface.Machine
variable {d : Kernel} (whole : Whole d.module.items)

abbrev State (d : Kernel) := (t : Expr) × d.Call t
abbrev Probe := Expr × Expr

/-- The written argument and annotation go through the existing public checker. -/
def applyArg (s : State d) (p : Probe) : Option (State d) :=
  let t := Expr.app s.1 p.1
  (d.compileCall t p.2).map fun c => ⟨t,c⟩

theorem enabled (s : State d) (p : Probe) :
    let t := Expr.app s.1 p.1
    (applyArg s p).isSome = true ↔
      (fixedAt 0 t && fixedAt 0 p.2) = true ∧
      CheckedTerm d.fams d.module.scope (d.entry t) (d.entry p.2) := by
  intro t
  simp only [applyArg, Option.isSome_map, Kernel.compileCall_iff, Kernel.accepts_iff, t]

def observe (s : State d) (n l : Nat) : E Observation.View :=
  d.directAt whole s.2 n >>= viewAt d.families l

abbrev system := History.model (observe whole) applyArg
abbrev Key := Small (system whole)
abbrev key := save (system whole)

/-- One query runs the existing closure. No quantification over depths at runtime. -/
def read (k : Key whole) := (reduced (system whole)).view k

def advance (k : Key whole) (p : Probe) : Option (Key whole) :=
  Quotient.lift (fun s => (applyArg s p).map (key whole))
    (fun _ _ h => History.single (observe whole) applyArg ((saved _).mpr h) p) k

theorem exactRun : Exact (system whole) (key whole) (History.model (read whole) (advance whole)) where
  now _ := rfl
  next _ _ _ := Option.map_eq_some_iff

/-- Equality here is equality of the answers at *all* finite typed probes,
including failure on an intermediate application. -/
theorem key_iff (x y : State d) :
    key whole x = key whole y ↔ ∀ ps,
      History.ask (observe whole) applyArg x ps = History.ask (observe whole) applyArg y ps :=
  History.test _ _

/-- A competing implementation can choose any carrier, even a non-quotient. -/
theorem minimal {C : Type} (code : State d → C) (r : System C Probe (Nat → Nat → E Observation.View))
    (h : Exact (system whole) code r) : Information.Keeps code (key whole) :=
  fun _ _ e => lower _ h e

/-- The quotient also preserves repeated application, not just one step. -/
theorem replay (s : State d) (ps : List Probe) :
    History.ask (read whole) (advance whole) (key whole s) ps =
    History.ask (observe whole) applyArg s ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [History.ask, History.ask]
    change ((applyArg s p).map (key whole)).bind _ = _
    cases applyArg s p with
    | none => rfl
    | some y => exact ih y

/-- Even a decoder that receives the entire experiment at once cannot
identify more states. Conversely a finer quotient can answer every experiment. -/
theorem decode_iff (e : Setoid (State d)) :
    (∃ answer : Quotient e → List Probe → Option (Nat → Nat → E Observation.View),
      ∀ x, answer (Quotient.mk e x) = History.ask (observe whole) applyArg x) ↔
    ∀ x y, e.r x y → key whole x = key whole y := by
  constructor
  · rintro ⟨answer,h⟩ x y r
    apply (key_iff whole x y).mpr
    rw [← h, ← h, Quotient.sound (s := e) r]
    exact fun _ => rfl
  · intro h
    exact ⟨Quotient.lift (History.ask (observe whole) applyArg)
      (fun x y r => funext ((key_iff whole x y).mp (h x y r))), fun _ => rfl⟩

/-- Every forced distinction has a finite witness. No bound on the length
or decision procedure for finding it is claimed. -/
theorem required_iff (x y : State d) :
    Minimality.required
      (fun e : Setoid (State d) => ∃ r, Exact (system whole) (Quotient.mk e) r)
      (fun e (p : State d × State d) => Quotient.mk e p.1 ≠ Quotient.mk e p.2) (x,y) ↔
    ∃ ps, History.ask (observe whole) applyArg x ps ≠ History.ask (observe whole) applyArg y ps := by
  rw [← (Minimality.exactQuotients (system whole)).1.iff_required]
  change key whole x ≠ key whole y ↔ _
  rw [Ne, key_iff, Classical.not_forall]

variable {t a : Expr} {u : Uses}

/-- The proof rules out failure. No choice of a representative or of a
typing derivation is needed in the executable projection. -/
def start (j : TermOK d.fams d.module.scope (d.entry t) a u) : d.Call t :=
  let ok := d.log.tabled.table.2.ready
  let q := (Direct.issue ok d.module.known (d.entry t)).toOption.get (by
    obtain ⟨_, e⟩ := Direct.issue_complete ok d.module.known j
    rw [e]; rfl)
  ⟨_,rfl,q,Direct.demand q.cost,rfl⟩

theorem independent {b : Expr} {v : Uses}
    (j : TermOK d.fams d.module.scope (d.entry t) a u)
    (k : TermOK d.fams d.module.scope (d.entry t) b v) :
    start (d := d) j = start (d := d) k := rfl

/-- The same derivation gives the pre-erasure minimum and the runtime observation.
The rights belong to the source, not to the observational class. -/
theorem fromTerm
    (j : TermOK d.fams d.module.scope (d.entry t) a u) :
    let c := start (d := d) j;
      (∀ i, c.roots.getD i false = true ↔ used u i) ∧
      Minimality.Least (Minimality.supports d.fams d.module.scope true (d.entry t))
        (Minimality.holdsRight (S := d.module.scope)) (Minimality.rights d.module.scope u) ∧
      (∀ n l, read whole (key whole ⟨t,c⟩) n l =
        (d.executeAt whole c n >>= viewAt d.families l)) ∧
      (∀ n v, d.directAt whole c n = .ok v →
        ∃ w, Holds d.fams true w (d.module.scope.at_ (d.entry t)) ∧ Native.pack w = v) := by
  intro c
  let w := walk d.log.tabled.table.2.ready d.module.known (d.entry t)
  have eq := w.usage_unique
    ⟨_,j.typed⟩ (start (d := d) j).issued.admit j.admit
  exact ⟨fun i => (Direct.demand_iff c.issued.cost i).trans (by rw [show c.issued.cost.den = u from eq]),
    (Minimality.derivation w j.typed j.admit).1,
    d.direct_view whole c, fun _ _ => d.direct_holds whole c⟩

end Yuta.TypedExecution

namespace Yuta.TypedExecution.Tests
open Admission Term Surface

-- Same function diagnostic, different constructor after a successful probe.
private def probe (tag : Nat) : Option Nat := do
  let some d := (default : Kernel).push
    (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none) | none
  if h : d.module.items.all (·.body.isSome) then
    let whole : Whole d.module.items := List.all_eq_true.mp h
    let bit := Expr.fam "Bit" []
    let f := Expr.lam .once .index bit (.intro "Bit" tag [])
    let c ← d.compileCall f (.pi .once .index bit bit)
    let k := key whole ⟨f,c⟩
    let .error "the result is a function" := read whole k 32 32 | none
    let arg := Expr.intro "Bit" 0 []
    guard (advance whole k (arg,.univ 0)).isNone
    let y ← advance whole k (arg,bit)
    let .ok (.node _ j []) := read whole y 32 32 | none
    guard (advance whole y (arg,bit)).isNone
    return j
  else none

#guard probe 0 == some 0
#guard probe 1 == some 1

#print axioms enabled
#print axioms independent
#print axioms fromTerm
#print axioms exactRun
#print axioms replay
#print axioms key_iff
#print axioms minimal
#print axioms decode_iff
#print axioms required_iff
end Yuta.TypedExecution.Tests
