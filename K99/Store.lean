import K99.Spec
namespace Yuta.K99.Store
open K96 K97
abbrev Op := Page → Request → Outcome × Page

-- Reads and commits are exact; refused writes constrain only the reply.
def Weak : Spec Op := fun op => ∀ p (q : Request), match q with
  | .put _ _ false => (op p q).1 = none
  | _ => op p q = spec p q

def Stable : Spec Op := fun op => ∀ p k v, (op p (.put k v false)).2 = p
def Exact : Spec Op := fun op => ∀ p q, op p q = spec p q

def broken : Op
  | p,.put _ _ false => (none,p.swap)
  | p,q => spec p q

theorem weakBroken : Weak broken := by
  intro p q; cases q with
  | read => rfl
  | put _ _ b => cases b <;> rfl

theorem missing : Gap Weak Stable := by
  refine ⟨broken,weakBroken,fun h => ?_⟩
  have bad := h (none,some true) false true
  contradiction

-- Executable witness finder. Failure to find one is inconclusive.
def findDamage (op : Op) := pages.find? fun p =>
  (op p (.put false true false)).2 != p

theorem detected {op : Op} (w : Weak op) {p : Page} (h : findDamage op = some p) :
    Gap Weak Stable := by
  have bad := List.find?_some h
  refine ⟨op,w,fun e => ?_⟩
  simp [e p false true] at bad

-- A reusable adapter. It can intercept a refusal because this protocol
-- announces acceptance BEFORE invoking the provider.
def protect (op : Op) : Op
  | p,.put _ _ false => (none,p)
  | p,q => op p q

def guardRefusal : Rule Weak Exact where
  build := protect
  valid op w p q := by
    specialize w p q
    cases q with
    | read => exact w
    | put k v b => cases b; rfl; exact w

def expose : Rule Exact (fun d : Device Page => ∀ p q, d p q = standard p q) where
  build op p q := some (op p q)
  valid _ h p q := congrArg some (h p q)

def generated (source : Verified Weak) := (guardRefusal.thenDo expose).apply source

theorem client {I A : Type} [DecidableEq I] (source : Verified Exact)
    (p : Client I A) (h : Heap I Page) :
    exec (expose.apply source).val p h = exec standard p h := by
  have eq : (expose.apply source).val = standard :=
    funext fun s => funext fun q => (expose.apply source).property s q
  rw [eq]

-- A weak implementation can actually violate the observable client contract.
def seeDamage : Client Nat Outcome :=
  .ask (0,.put false true false) fun _ => one 0 (.read true)
def observe (op : Op) :=
  (exec (fun p q => some (op p q)) seeDamage (fun _ => some (none,some true))).map
    fun z => z.2.1
theorem visible : observe broken ≠ observe spec := by decide

-- Only this finite instance admits a complete witness search.
def samples := pages.flatMap fun p => requests.map fun q => (p,q)
def mismatch (op : Op) := samples.find? fun (p,q) => op p q != spec p q

theorem completeCheck (op : Op) : mismatch op = none ↔ Exact op := by
  unfold mismatch
  rw [List.find?_eq_none]
  constructor
  · intro h p q
    have mem : (p,q) ∈ samples := List.mem_flatMap.mpr
      ⟨p,allPages p,List.mem_map.mpr ⟨q,allRequests q,rfl⟩⟩
    simpa using h (p,q) mem
  · intro e; rintro ⟨p,q⟩ _
    simp_all [Exact]

-- Two construction choices. The weak certificate justifies reuse on
-- reads and commits; it does not authorize a change to the target law.
def synthesize (source : Verified Weak) : Verified Exact :=
  if e : mismatch source.val = none then
    ⟨source.val,(completeCheck _).mp e⟩
  else guardRefusal.apply source

theorem selectedClient {I A : Type} [DecidableEq I] (source : Verified Weak)
    (p : Client I A) (h : Heap I Page) :
    exec (expose.apply (synthesize source)).val p h = exec standard p h :=
  client (synthesize source) p h
end Yuta.K99.Store
