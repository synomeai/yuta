import research.CoGeneration.ObservedFold
import research.IncrementalQuery

/-! Two clients. A finite interface is computed once per module.
A query reads only the chosen branches, including negative lookups. -/
namespace CoGeneration.ObservedClients
open ObservedFold Observation

namespace Modules
inductive Op where
  | offer (types : List Bool) (privateId : Nat)
  | flip
  | agree

def arity : Op → Type
  | .offer .. => Empty
  | .flip => Unit
  | .agree => Bool

def sig : Sig Unit := ⟨fun _ => Op,fun _ a => arity a,fun _ _ _ => ()⟩

/-- One rule table. A module may offer both types, one or neither. -/
def rules : Rules sig (fun _ => Bool) where
  positions _ a := match (show Op from a) with
    | .offer .. => []
    | .flip => [()]
    | .agree => [false,true]
  cover _ a p := by
    change Op at a
    cases a <;> cases p
    · exact List.Mem.head _
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  choices _ a := match (show Op from a) with
    | .offer ts _ => fun x => if ts.contains x then [Empty.elim] else []
    | .flip => fun x => [fun _ => !x]
    | .agree => fun x => [fun _ => x]

abbrev T := Tree sig ()
def provider (ts : List Bool) (n : Nat) : T := .node (.offer ts n) (fun p => nomatch p)
def client : Context sig () () :=
  .plug .agree fun _ => .plug .flip fun _ => .hole

/-- Force both answers before caching, no closure retaining the provider. -/
abbrev API := Bool × Bool
def publish (t : T) : API := (rules.accept () t false,rules.accept () t true)
def read (a : API) (x : Bool) := if x then a.2 else a.1

theorem readback (t : T) : read (publish t) = rules.oracle () t := by
  rw [(exactFold ..).mp rules.verified]
  funext x
  cases x <;> rfl

theorem checkClient (t : T) (c : Context sig () ()) (x : Bool) :
    link rules.decideNode (read (publish t)) c x = true ↔
    Nonempty (Check rules.law () (fill t c) x) := by
  rw [readback,← linking rules.verified,← rules.accepts]
  rw [(exactFold ..).mp rules.verified]; rfl

theorem minimal (t u : T) : publish t = publish u ↔
    ∀ (c : Context sig () ()) x, holds rules.law (fill t c) x ↔
      holds rules.law (fill u c) x := by
  constructor
  · intro h c x
    unfold holds
    rw [← checkClient,← checkClient,h]
  · intro h
    have eq (x) : rules.accept () t x = rules.accept () u x :=
      Bool.eq_iff_iff.mpr (by rw [rules.accepts,rules.accepts]; exact h .hole x)
    exact Prod.ext (eq false) (eq true)

def first : View sig (fun _ => Bool) := fun _ t => rules.accept () t true

/-- One successful request is too little to link against a new client. -/
theorem tooSmall : ¬ Stable first := by
  intro h
  let t := provider [true] 3
  let u := provider [true,false] 4
  have eq := h () .flip (fun _ => t) (fun _ => u) (fun _ => rfl)
  exact Bool.false_ne_true eq

#guard publish (provider [true] 7) == publish (provider [true] 8)
#guard link rules.decideNode (read (publish (provider [false] 1))) client true
#guard !(link rules.decideNode (read (publish (provider [true] 1))) client true)
end Modules


namespace Queries
open Yuta.ProgramEvaluation.Increment
variable {K V R : Type}

inductive Op (K R : Type) where
  | done (r : R)
  | ask (k : K)

def sig (K V R : Type) : Sig Unit where
  Rule _ := Op K R
  Pos _ op := match op with
    | .done _ => Empty
    | .ask _ => Option V
  next _ _ _ := ()

abbrev T (K V R : Type) := Tree (sig K V R) ()
def syntaxAlg : Alg (sig K V R) (fun _ => Q K V R)
  | _, .done r, _ => .done r
  | _, .ask k, f => .ask k f

def machine (w : Q.World K V) : Alg (sig K V R) (fun _ => R × Q.Trace K V)
  | _, .done r, _ => (r,[])
  | _, .ask k, f =>
    let a := w k
    let v := f a
    (v.1,(k,a)::v.2)

def observed (w : Q.World K V) : View (sig K V R) (fun _ => R × Q.Trace K V) :=
  fun i t => Q.run w (fold syntaxAlg i t)

theorem executes (w : Q.World K V) :
    observed (R := R) w = fold (machine w) := by
  apply (fusion syntaxAlg (machine w) (fun _ => Q.run w)).mp
  intro i a k
  change Op K R at a
  cases a <;> simp only [syntaxAlg,Q.run,machine]

/-- One proof covers arbitrary sequences of edits. The right side is
the fused traversal, without construction of an intermediate Q. -/
theorem edits [DecidableEq V] (t : T K V R) (s : Q.Saved (fold syntaxAlg () t))
    (ws : List (Q.World K V)) :
    Q.history s ws = ws.map (fun w => fold (machine w) () t) := by
  rw [Q.historyEq]
  exact List.map_congr_left fun w _ => congrFun (congrFun (executes w) ()) t

/-- A hit is necessary when the *ordered trace* is part of the result. -/
theorem recorded (w : Q.World K V) (q : Q K V R) :
    Q.Agrees w (Q.run w q).2 := by
  induction q with
  | done => simp [Q.run,Q.Agrees]
  | ask k f ih =>
    simp only [Q.run,Q.Agrees,List.mem_cons]
    rintro p (rfl | h)
    · rfl
    · exact ih (w k) p h

theorem hit_iff [DecidableEq V] (t : T K V R) (s : Q.Saved (fold syntaxAlg () t))
    (w : Q.World K V) :
    Q.hit s w = true ↔ fold (machine w) () t = s.result := by
  rw [← executes]
  constructor
  · exact Q.hitEq s w
  · intro eq
    have h := recorded w (fold syntaxAlg () t)
    change Q.run w (fold syntaxAlg () t) = s.result at eq
    rw [eq] at h
    simpa only [Q.hit,List.all_eq_true,decide_eq_true_eq,Q.Agrees] using h

/-- A cached component can be placed into any client, with duplicated
holes. The client itself is interpreted in the new world. A miss runs
the fused checker on the provider; no query tree is rebuilt. -/
def cachedLink [DecidableEq V] (t : T K V R) (s : Q.Saved (fold syntaxAlg () t))
    (w : Q.World K V) (c : Context (sig K V R) () ()) :=
  link (machine w) (if Q.hit s w then s.result else fold (machine w) () t) c

theorem reuse_iff [DecidableEq V] (t : T K V R) (s : Q.Saved (fold syntaxAlg () t))
    (w : Q.World K V) :
    Q.hit s w = true ↔ ∀ c : Context (sig K V R) () (),
      link (machine w) s.result c = observed w () (fill t c) := by
  have h := (exactFold ..).mpr (executes (R := R) w)
  rw [hit_iff,← executes]
  constructor
  · intro e c
    rw [linking h, e]
  · intro g
    exact (g .hole).symm

theorem linked [DecidableEq V] (t : T K V R) (s : Q.Saved (fold syntaxAlg () t))
    (w : Q.World K V) (c : Context (sig K V R) () ()) :
    cachedLink t s w c = observed w () (fill t c) := by
  unfold cachedLink
  split
  · rename_i hit
    exact (reuse_iff t s w).mp hit c
  · rw [linking ((exactFold ..).mpr (executes (R := R) w)),executes]

theorem certified [DecidableEq V] (t : T K V R) (s : Q.Saved (fold syntaxAlg () t))
    (w : Q.World K V) (c : Context (sig K V R) () ()) z :
    cachedLink t s w c = z ↔
      Nonempty (Check (computed (machine w)) () (fill t c) z) := by
  rw [linked,executes,computedIff,eq_comm]

def done (n : Nat) : T Bool Nat Nat := .node (.done n) (fun p => nomatch p)
def fallback : T Bool Nat Nat :=
  .node (.ask false) fun
    | some v => done v
    | none => .node (.ask true) fun v => done (v.getD 0)
def old : Q.World Bool Nat := fun k => if k then some 4 else none
def edited (n : Nat) : Q.World Bool Nat := fun k => if k then some 4 else some n
def saved := Q.start (fold syntaxAlg () fallback) old

theorem negativeMatters :
    (∀ k v, (k,some v) ∈ saved.result.2 → edited 9 k = some v) ∧
    (fold (machine (edited 9)) () fallback).1 ≠ saved.result.1 := by
  constructor
  · intro k v
    change (k,some v) ∈ [(false,none),(true,some 4)] → _
    simp; rintro rfl rfl; rfl
  · exact (by decide : (9 : Nat) ≠ 4)

theorem notNecessaryForValue :
    Q.hit saved (edited 4) = false ∧
    (fold (machine (edited 4)) () fallback).1 = saved.result.1 := by
  exact ⟨rfl,rfl⟩

#guard (Q.refresh saved (edited 9)).result == (9,[(false,some 9)])
#guard Q.hit saved old

def caller : Context (sig Bool Nat Nat) () () :=
  .plug (.ask true) fun _ => .hole

#guard cachedLink fallback saved old caller ==
  (4,[(true,some 4),(false,none),(true,some 4)])
#guard cachedLink fallback saved (edited 9) caller ==
  (9,[(true,some 4),(false,some 9)])
end Queries
end CoGeneration.ObservedClients
