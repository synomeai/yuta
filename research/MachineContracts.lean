import research.BatchDischarge
import research.EnvironmentNormalization
import research.ResourceReduction

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.ProgramEvaluation.Contracts
open Yuta.Term Yuta.Metatheory
open YutaUsage (Grant Fits Rig)

-- BL7. A refinement is an ordinary dependent pair. Equality is a
-- two-index family with a single constructor carrying an index only.
def N := Expr.fam "Count" []
def z := Expr.intro "Count" 0 []
def succ (n : Expr) := Expr.intro "Count" 1 [n]
def eqZero (n : Expr) := Expr.fam "Same" [n,z]
def refined (m : Grant) := Expr.sigma lin m N (eqZero (.var 0))
def evidence := reflAt "Same" z
def erased := Grant.erased
def ghost := Grant.ghostReuse

theorem modeBoundary :
    ¬ Fits erased 0 ∧ Fits ghost 0 ∧ Fits .index 0 ∧
    Fits erased erased.weight ∧ Fits ghost erased.weight ∧
    ¬ Fits .index erased.weight ∧ ¬ Fits erased 1 ∧ ¬ Fits ghost 1 ∧ ¬ Fits .index 1 := by
  decide

theorem erasedPair {m : Grant} (dead : m.live = false) (x p q : Expr) (d : Env) (n : Nat) :
    Yuta.Observation.payload d n (.pack (refined m) x p) =
    Yuta.Observation.payload d n (.pack (refined m) x q) := by
  cases n <;> simp [Yuta.Observation.payload,refined,Yuta.Observation.visible,dead]

private def rejected {α} (r : E α) (msg : String) : E Unit := do
  let .error e := r | throw s!"unexpected success, expected {msg}"
  unless e.startsWith msg do throw s!"expected {msg}, got {e}"

def refinements : E Unit := do
  let base ← declareData {} "Count" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let opaqueEq ← equality base "Same" N
  let valid := fun m => Expr.pack (refined m) z evidence
  rejected (Request.check ⟨[],refined ghost⟩ opaqueEq (valid ghost)) "sharing requires evidence"
  let d ← declareData base "Same" ⟨[N,lift 1 N],[⟨[.stored (.index N)],[.var 0,.var 0]⟩]⟩
  for m in [erased,ghost,.index] do
    let check := Request.check ⟨[],refined m⟩ d
    check (valid m)
    rejected (check (.pack (refined m) (succ z) evidence)) "type mismatch"
    rejected (check (.pack (refined m) z z)) "type mismatch"
    unless (← Yuta.Observation.observe d (refined m) (valid m)) == .pair [.node "Count" 0 []] do
      throw "proof leaked"
    let first := Expr.split (valid m) N (.var 1)
    if m == erased then
      rejected (Request.check ⟨[],N⟩ d first) "binder usage"
    else
      Request.check ⟨[],N⟩ d first
      same first z
    -- Repackage the proof once. Index-only evidence cannot be upgraded.
    let repack := Expr.split (valid m) (refined erased) (.pack (refined erased) (.var 1) (.var 0))
    let transfer := Request.check ⟨[],refined erased⟩ d repack
    if m == .index then rejected transfer "binder usage" else transfer
    let paired := Expr.sigma erased erased (eqZero z) (eqZero z)
    let dup := Request.check ⟨[⟨m,eqZero z⟩],paired⟩ d (.pack paired (.var 0) (.var 0))
    if m == ghost then dup else rejected dup "binder usage"
    -- Regardless of mode, a logical proof cannot be returned as a live value.
    rejected (Request.check ⟨[⟨m,eqZero z⟩],eqZero z⟩ d (.var 0)) "binder usage"

-- BL5. A checked state transition may depend on its argument in the
-- codomain. The next operation receives this exact instantiated type.
-- Only the initial state and the operations' captures contribute to cost.
structure Typed (d : Env) (g : Ctx) (t a : Expr) (u : Uses) : Prop where
  type : TypesWith Listed (asSig d) g t a
  demand : Spends d g t u

variable {d : Env} {g : Ctx} {f x a b : Expr} {u v : Uses} {k : YutaUsage.Calls}

theorem measured (c : Yuta.ProjectChecking.Checked d g ⟨a,x⟩) : Typed d g x a c.demand :=
  ⟨Yuta.Typing.Ordered.listed c.sound.2.1,c.sound.2.2⟩

theorem Typed.apply (op : Typed d g f (.pi k lin a b) u) (arg : Typed d g x a v) :
    Typed d g (.app f x) (Yuta.Term.subst [x] b) (plus u v) := by
  have inst : Inst d g [] [⟨lin,a⟩] [x] :=
    .cons (by simpa only [runEmpty,id_eq] using arg.type) .nil
  have cost : Actuals d g [lin] [x] (plus (times lin.weight v) zero) :=
    .cons (fun _ => arg.demand) .nil
  rw [plusZero,show times lin.weight v = v from funext fun _ => Rig.om _] at cost
  exact ⟨.app op.type (.refl _) inst,.app op.type (.refl _) op.demand cost⟩

theorem sequence {h c w l}
    (initial : Typed d g x a v) (first : Typed d g f (.pi k lin a b) u)
    (second : Typed d g h (.pi l lin (Yuta.Term.subst [x] b) c) w) :
    Typed d g (.app h (.app f x)) (Yuta.Term.subst [.app f x] c) (plus w (plus u v)) :=
  second.apply (first.apply initial)

-- A batch check settles all captures and the initial state together.
-- Each transition consumes the preceding result exactly once.
theorem sequenceBudget {h c l}
    (initial : Yuta.ProjectChecking.Checked d g ⟨a,x⟩)
    (first : Yuta.ProjectChecking.Checked d g ⟨.pi k lin a b,f⟩)
    (second : Yuta.ProjectChecking.Checked d g ⟨.pi l lin (Yuta.Term.subst [x] b) c,h⟩)
    (ok : ∃ z, checkBatch d g [⟨.pi l lin (Yuta.Term.subst [x] b) c,h⟩,⟨.pi k lin a b,f⟩,⟨a,x⟩] = .ok z) :
    ∃ demand, Typed d g (.app h (.app f x)) (Yuta.Term.subst [.app f x] c) demand ∧
      InBudget (resources d g) demand :=
  ⟨_, sequence (measured initial) (measured first) (measured second),
    ((second.single.append (first.single.append initial.single)).accepted.mp ok).2⟩

def stateTests : E Unit := do
  let d ← declare {} "Count" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let tick := Expr.lam .once lin N (succ (.var 0))
  let next := Expr.app tick (.app tick z)
  Request.check ⟨[],N⟩ d next
  same next (succ (succ z))
  let ty := Expr.sigma lin lin N N
  let splitState := Expr.pack ty (.app tick (.var 0)) (.app tick (.var 0))
  rejected (Request.check ⟨[⟨lin,N⟩],ty⟩ d splitState) "binder usage"
  rejected (Request.check ⟨[⟨lin,N⟩],N⟩ d next) "binder usage"

-- StateT over failure cannot expose the failed state's final value.
-- Failure over StateT can. Recovery observes this difference even though
-- both orderings are given the same state update and failing action.
inductive Action where
  | put (n : Nat)
  | fail
  | done

def stateOutside : List Action → Nat → Option Nat
  | [],s | .done::_,s => some s
  | .put t::xs,_ => stateOutside xs t
  | .fail::_,_ => none

def failureOutside : List Action → Nat → Option Unit × Nat
  | [],s | .done::_,s => (some (),s)
  | .put t::xs,_ => failureOutside xs t
  | .fail::_,s => (none,s)

theorem handlerOrder {s t : Nat} (changed : s ≠ t) :
    (stateOutside [.put t,.fail] s).getD s ≠ (failureOutside [.put t,.fail] s).2 :=
  changed

#print axioms modeBoundary
#print axioms erasedPair
#print axioms sequence
#print axioms sequenceBudget
#print axioms handlerOrder
#guard stateTests.isOk
#eval refinements
#guard refinements.isOk
end Yuta.ProgramEvaluation.Contracts
