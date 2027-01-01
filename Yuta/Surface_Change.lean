import Yuta.Surface_Derivation
import Yuta.Surface_Exchange

/-! Requested observations determine the comparison. A graph cut explains
the change, but never grants permission to skip a kernel check. -/
namespace Surface.Recheck

namespace Boundary

variable (b : Boundary) (change observe : List String)

def domain := b.source.map Prod.fst

def callers (k : String) := b.domain.filter fun x => (b.next x).contains k

def affected := Names.walk b.callers change b.domain

/-- Exactly the vertices on walks from an observation to a replacement. -/
def slice := (b.retain observe).filter (b.affected change).contains

/-- External premises of the changing part, without their transitive inputs. -/
def imports :=
  let inside := b.slice change observe
  let used := inside.flatMap b.next
  b.domain.filter fun k => used.contains k && !inside.contains k

theorem affected_iff (x : String) :
    x ∈ b.affected change ↔ ∃ k ∈ change, k ∈ b.retain [x] := by
  constructor
  · intro h
    replace h := (Names.walk_iff b.callers change b.domain).mp h
    induction h with
    | start hk hd => exact ⟨_,hk,(b.exact _ _).mpr (.start (by simp) hd)⟩
    | @step a y _ edge hd ih =>
      obtain ⟨k,hk,path⟩ := ih
      refine ⟨k,hk,b.least [a] (b.retain [y]) ?_ ?_ path⟩
      · intro z hz dom
        obtain rfl := List.mem_singleton.mp hz
        exact (b.exact _ _).mpr (.step (.start (by simp) hd)
          (List.contains_iff_mem.mp (List.mem_filter.mp edge).2) dom)
      · intro u hu v hv dom
        exact (b.exact _ _).mpr (.step ((b.exact _ _).mp hu) hv dom)
  · rintro ⟨k,hk,h⟩
    replace h := (b.exact _ _).mp h
    suffices t : Names.Reach b.callers change b.domain k →
        Names.Reach b.callers change b.domain x from
      (Names.walk_iff ..).mpr (t (.start hk (by cases h <;> assumption)))
    clear hk
    induction h with
    | start hx _ => obtain rfl := List.mem_singleton.mp hx; exact id
    | @step a _ path edge _ ih =>
      have hd : a ∈ b.domain := by cases path <;> assumption
      exact fun h => ih (.step h (List.mem_filter.mpr ⟨hd,List.contains_iff_mem.mpr edge⟩) hd)

theorem slice_iff (x : String) :
    x ∈ b.slice change observe ↔
      Names.Reach b.next observe b.domain x ∧
        ∃ k ∈ change, Names.Reach b.next [x] b.domain k := by
  simp only [slice, List.mem_filter, List.contains_iff_mem, affected_iff, exact, domain]

theorem imports_iff (k : String) :
    k ∈ b.imports change observe ↔ k ∈ b.domain ∧
      (∃ x ∈ b.slice change observe, k ∈ b.next x) ∧ k ∉ b.slice change observe := by
  simp [imports]

/-- Any boundary closing the same slice under direct premises includes ours. -/
theorem imports_least (keep : List String)
    (closed : ∀ x ∈ b.slice change observe, ∀ k ∈ b.next x, k ∈ b.domain →
      k ∈ b.slice change observe ∨ k ∈ keep) : b.imports change observe ⊆ keep := by
  intro k hk
  obtain ⟨hd,⟨x,hx,e⟩,out⟩ := (b.imports_iff _ _ _).mp hk
  exact (closed x hx k e hd).resolve_left out

/-- No external premise can itself reach a requested replacement.
This also handles cycles through a putative boundary. -/
theorem imports_stable {k : String} (h : k ∈ b.imports change observe) :
    ∀ d ∈ change, d ∉ b.retain [k] := by
  obtain ⟨hd,⟨x,hx,e⟩,out⟩ := (b.imports_iff _ _ _).mp h
  intro d dc path
  exact out ((b.slice_iff _ _ _).mpr
    ⟨.step ((b.slice_iff _ _ _).mp hx).1 e hd, d,dc,(b.exact _ _).mp path⟩)

end Boundary

private def providers (ms : List Spec) (k : String) : List String :=
  ms.flatMap fun m => match m.of with
    | none => []
    | some target => (itemsOf m).filterMap fun i =>
      if target ++ "." ++ i.name == k && fills ms m i then some (m.name ++ "." ++ i.name) else none

/-- Link the abstract key to its actual providers. Keep resolved references
even if elaboration erased them, and add linked and open derivation reads. -/
def Session.graph {old ms} (s : Session old ms) : Boundary :=
  let b := boundary (traces s.history) ms
  let edges := b.domain.map fun k =>
    let reads := (s.reports.filter (·.name == k)).flatMap Report.reads
    (k, ((b.kernel.lookup k).getD [] ++
      (s.world.env.readInputs? k Inputs.direct).getD [] ++
      s.world.unfolds.getD k [] ++ reads ++ providers ms k).eraseDups)
  {b with kernel := edges}

/-- Reuse is justified by the checker, independently of the chosen roots. -/
theorem Session.cold {old ms} (s : Session old ms) :
    Approved (reconnect []) ms s.restore := by
  have h := s.approved
  rwa [reconnect_independent] at h

def Session.rechecked {old ms} (s : Session old ms) :=
  (s.reports.filter (!·.reused)).map (·.name)

theorem Session.rechecked_iff {old ms} (s : Session old ms) (k : String) :
    k ∈ s.rechecked ↔ ∃ r ∈ s.reports, r.reused = false ∧ r.name = k := by
  simp [rechecked, and_assoc]

structure Cut where
  inside : List String
  imports : List String
  deriving Repr

def Boundary.cut (b : Boundary) (change observe : List String) : Cut :=
  ⟨b.slice change observe,b.imports change observe⟩

structure Change where
  before : Cut
  after : Cut
  rechecked : List String
  stages : List String
  reusedLinks : Nat
  versions : Versions
  comparison : Option Spec

def Change.pending (c : Change) : List String :=
  c.comparison.toList.flatMap fun s => (s.items.filter isHole).map (·.name)

/-- A draft is not a proof. Require a closed joint derivation for a
completed comparison, including the supplied moves and proofs. -/
def Change.finish (c : Change) (extra : List Spec := []) :
    Err {w // Approved allAtOnce (oneName (c.versions.all ++ c.comparison.toList ++ extra)) w} :=
  certify allAtOnce (oneName (c.versions.all ++ c.comparison.toList ++ extra))

theorem Change.finish_iff (c : Change) (extra : List Spec) (w : World) :
    (∃ r, c.finish extra = .ok r ∧ r.val = w) ↔
    Approved allAtOnce (oneName (c.versions.all ++ c.comparison.toList ++ extra)) w :=
  certify_iff ..

private def differences (a b : Boundary) :=
  a.source.filterMap fun (k,r) =>
    if (b.source.lookup k).any (·.item.same r.item) then none else some k

/-- Compare actual results at the requested functions. A law asks instead
for a checked derivation of the same statement in each version. -/
def Session.change {old ms prev ns} (a : Session old ms) (b : Session prev ns)
    (replace observe : List String) : Err Change := do
  let left := a.graph
  let right := b.graph
  for k in replace do
    unless left.domain.contains k || right.domain.contains k do throw s!"unknown replacement {k}"
  -- A public replacement may change its provider. Check each side
  -- separately so moving that provider to another contract is visible.
  let oldKeys := (replace ++ replace.flatMap (providers ms)).eraseDups
  let newKeys := (replace ++ replace.flatMap (providers ns)).eraseDups
  for k in differences left right do
    unless oldKeys.contains k do throw s!"unlisted change to {k}"
  for k in differences right left do
    unless newKeys.contains k do throw s!"unlisted change to {k}"
  -- A provider can be retargeted without changing its own syntax.
  for m in ms do
    if let some n := ns.find? (·.name == m.name) then
      unless m.of == n.of && m.via == n.via do
        for k in keysOf [m] do
          unless replace.contains k do throw s!"unlisted substitution change to {k}"
  let v ← sideBySide a.checked.readable b.checked.readable false
  let mut roots := []
  for k in observe.eraseDups do
    unless (keysOf (interface ms)).contains k && (keysOf (interface ns)).contains k do
      throw s!"missing observation {k}"
    let some ⟨.fn d,_⟩ := left.source.lookup k | throw s!"expected a function or law at {k}"
    unless (right.source.lookup k).any (fun r => (typed r.item).same (typed (.fn d))) do
      throw s!"changed statement or signature at {k}"
    if d.law then
      if (openHoles ms ++ openHoles ns).any (·.2 == k) then throw s!"unproved law {k}"
    else if !v.same.contains k then roots := k :: roots
  let comparison ← if roots.isEmpty then pure none else do
    let s ← v.exchange [] (some roots)
    let all := oneName (← Choose.decided (v.all ++ [s]))
    let w ← allAtOnce all
    unless (outstanding all w.holes).isEmpty do throw "invalid comparison"
    pure (some s)
  return {
    before := left.cut oldKeys observe, after := right.cut newKeys observe
    rechecked := b.rechecked
    stages := (b.stages.filter (!·.reused)).map (·.name)
    reusedLinks := b.reusedLinks, versions := v, comparison }

/-- Keep the new session for the next edit. -/
def Session.compareEdit {old ms} (a : Session old ms) (files : Sources)
    (replace observe : List String) :
    Err (Change × ((ns : List Spec) × Session a.history ns)) := do
  let next ← a.advance files
  return (← a.change next.2 replace observe, next)

end Surface.Recheck
