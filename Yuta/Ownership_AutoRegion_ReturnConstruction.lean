import Yuta.Ownership_AutoRegion_OwnedEnvironment

/-! Allocation evidence is erased. Captures and fields are references,
not additional exclusive tickets. Only the returned root is transferable. -/
namespace AutoRegion.ReturnConstruction
open Yuta.Term Yuta.Admission Surface.Machine Owned HeapRelation Joint
open Joint.Closure (Heap Cell pack)
variable {S : Scope} {u : Uses} {vs : List Value} {w : World vs}
  {r : Joint.Closure.Result} {h : Heap} {n i : Nat}

/-- A construction of the physical suffix, including the actual compact
capture list, not the pre-compaction list. The prefix may contain cycles. -/
inductive Built (base : Heap) : Heap → Prop where
  | start : Built base base
  | push {h : Heap} : Built base h → (c : Joint.Closure.Cell) → Below c.children h.size → Built base (h.push c)

theorem Built.pair {base : Heap} (a : Built base h) {x y : Ptr}
    (l r : Bool) (left : limit x ≤ h.size) (right : limit y ≤ h.size) :
    Built base (h.push (.pair l r x y)) :=
  .push a _ (by intro p hp; simp [BoxOf.children] at hp; rcases hp with rfl|rfl <;> assumption)

theorem Built.capture {base : Heap} (a : Built base h) {ps : List Ptr}
    (body : Emission.Closure.Fn) (env : Below ps h.size) :
    Built base (h.push (.fn ps body)) := .push a _ env

theorem Built.unpack {base : Heap} {c : Joint.Closure.Cell} (a : Built base (h.push c)) :
    Built base h ∨ base = h.push c := by
  generalize eq : h.push c = s at a
  cases a with
  | start => exact .inr rfl
  | push prev b _ =>
    have e := congrArg Array.pop eq
    simp at e
    exact .inl (e.symm ▸ prev)

/-- Before the parent is cut, even a single field/capture invalidates
an independent linear transfer of its target. -/
def Clear (h : Heap) (i : Nat) := ∀ j : Fin h.size, some i ∉ h[j].children

theorem blocked {c : Joint.Closure.Cell} (edge : some i ∈ c.children) : ¬ Clear (h.push c) i := by
  intro clear
  have t := clear ⟨h.size,by simp⟩
  simp at t
  exact t edge

theorem ordered {s : Store} (g : Grows w.logical s) :
    ∀ (j : Nat) b, s[j]? = some b → Below b.children (max w.logical.size j) := by
  induction g with
  | refl =>
    intro j b e p hp
    exact Nat.le_trans (w.closed e p hp) (Nat.le_max_left _ _)
  | push prev c bound ih =>
    intro j b e
    rw [Array.getElem?_push] at e
    split at e
    · next eq =>
      cases e
      subst j
      exact fun p hp => Nat.le_trans (bound p hp) (Nat.le_max_right _ _)
    · exact ih j b e

theorem physical (g : Growth w r) :
    ∀ (j : Nat) c, r.2[j]? = some c → Below c.children (max w.actual.size j) := by
  obtain ⟨s,g,rel,_⟩ := g
  intro j c hit
  rw [w.size]
  refine rel.below hit ?_
  intro a load
  rw [Array.getElem?_map] at load
  obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp load
  rw [Closure.edges]
  exact ordered (w := w) g j b e

theorem construction (g : Growth w r) : Built w.actual r.2 := by
  have order := physical g
  obtain ⟨s,steps,rel,_,pre⟩ := g
  have le : w.actual.size ≤ r.2.size := by
    rw [w.size,← rel.size,Array.size_map]; exact steps.size
  have start : r.2.shrink w.actual.size = w.actual := by
    apply Array.ext (by simp [Nat.min_eq_left le])
    intro i lt small
    rw [Array.getElem_shrink lt]
    exact Option.some.inj (by rw [← Array.getElem?_eq_getElem,← Array.getElem?_eq_getElem]; exact pre i small)
  have aux (k : Nat) (lo : w.actual.size ≤ k) (hi : k ≤ r.2.size) :
      Built w.actual (r.2.shrink k) := by
    induction lo with
    | refl => rw [start]; exact .start
    | @step k low ih =>
      have lt : k < r.2.size := hi
      have eq : r.2.shrink (k+1) = (r.2.shrink k).push r.2[k] := by
        rw [← Array.toList_inj,Array.toList_push,Array.toList_shrink,Array.toList_shrink,
          List.take_succ_eq_append_getElem (by simpa using lt)]
        rfl
      rw [eq]
      apply Built.push (ih (Nat.le_of_lt lt))
      rw [Array.size_shrink,Nat.min_eq_left (Nat.le_of_lt lt)]
      simpa only [Nat.max_eq_right low] using order k _ (Array.getElem?_eq_getElem lt)
  simpa using aux _ le (Nat.le_refl _)

theorem cut (g : Growth w r) :
    r.2.size ≤ max w.actual.size (limit r.1) := by
  obtain ⟨_,_,rel,b,_⟩ := g
  rw [w.size,← rel.size,Array.size_map]
  exact b

/-- Exclusive root provenance. Constructing an aggregate does not
duplicate its children's tickets, even if two fields alias. -/
inductive Owner (S : Scope) (u : Uses) (w : World vs) : Ptr → Prop where
  | erased : Owner S u w none
  | moved {i : Nat} : Own S u w i → Owner S u w (some i)
  | allocated {i : Nat} : w.actual.size ≤ i → Owner S u w (some i)

/-- Cutting a suffix restores the exclusive root property of any fresh
field selected for return. This also covers a closure returning a capture.
A surviving parent, in contrast, blocks the transfer by `blocked`. -/
theorem Built.isolate {base : Heap} (build : Built base h) (closed : Closure.ClosedHeap base)
    (fresh : base.size ≤ i) (stop : h.size ≤ i+1) : Clear h i := by
  induction build with
  | start =>
    intro j mem
    have lt := closed (Array.getElem?_eq_getElem j.isLt) _ mem
    change i+1 ≤ _ at lt
    omega
  | @push prev _ c bound ih =>
    rw [Array.size_push] at stop
    intro j mem
    change some i ∈ (prev.push c)[j.val].children at mem
    rw [Array.getElem_push] at mem
    split at mem
    · next lt => exact ih (by omega) ⟨j,lt⟩ mem
    · have le := bound _ mem
      change i+1 ≤ _ at le
      omega

theorem _root_.AutoRegion.Owned.Own.bound (own : Own S u w i) : i < w.logical.size := by
  obtain ⟨j,_,_,hit⟩ := own
  have lt := (w.values.slot j).bound
  unfold pos at hit
  rw [hit] at lt
  exact lt

theorem separate (safe : Safe S u w) (g : Growth w r) (a : Owner S u w r.1)
    (hit : r.1 = some i) : w.frame i = none ∧ Clear r.2 i := by
  have size := cut g
  rw [hit] at size a
  change r.2.size ≤ max w.actual.size (i+1) at size
  cases a with
  | moved own =>
    obtain ⟨ac,_,ne⟩ := exactFull.mp safe
    obtain ⟨k,held⟩ := (ac i).mpr own
    obtain ⟨s,_,_,_,pre⟩ := g
    have lt : i < w.actual.size := by rw [w.size]; exact own.bound
    refine ⟨(w.valid.exclusive held).1,fun j mem => ?_⟩
    exact ne j _ i ((pre j (by omega)).symm.trans (Array.getElem?_eq_getElem j.isLt)) mem own
  | allocated fresh =>
    constructor
    · cases e : w.frame i with
      | none => rfl
      | some k =>
        have h := (w.valid.comm.exclusive e).2
        rw [w.size] at fresh
        simp [Research.Ownership.active,w.backed i,Nat.not_lt.mpr fresh] at h
    · exact (construction g).isolate
        (w.matchHeap.closed (Closure.closed w.closed)) fresh (by omega)

theorem fromFrame (safe : Safe S u w) {p : Ptr}
    (f : ∀ i, p = some i → w.frame i = none) : Owner S u w p := by
  cases p with
  | none => exact .erased
  | some j =>
    by_cases lt : j < w.actual.size
    · apply Owner.moved
      apply ((exactFull.mp safe).1 j).mp
      rw [w.size] at lt
      have act : Research.Ownership.active w.mem j = some (w.mem j).gen := by
        simp [Research.Ownership.active,w.backed j,lt]
      rcases w.valid j with ⟨_,e⟩ | ⟨_,e⟩
      · rw [f j rfl,act] at e; contradiction
      · exact ⟨_,e.trans act⟩
    · exact .allocated (Nat.le_of_not_lt lt)

variable {D : Fams} {x : Expr} {σ : Yuta.Metatheory.Sub}
theorem generated (ready : Yuta.Typing.Ready D.sig) (p : Issued D S x)
    (fr : Environment p σ vs) (w : World vs) :
    Growth w (executeOpen ready p fr w) ∧
      Tracks w.logical w.ps (Root.of x) (executeOpen ready p fr w).1 := by
  obtain ⟨_,_,n,go⟩ := (fundamental ready p fr).2
  exact (realizeGrowth ready p fr w (go n (Nat.le_refl _))).2

def Paid (S : Scope) (u : Uses) : Root → Prop
  | .fresh => True
  | .slot j => S.names[j]? = some (.linear) ∧ used u j
  | .unknown => False

theorem fromCode {p : Ptr} (paid : Paid S u (Root.of x))
    (a : Tracks w.logical w.ps (Root.of x) p) : Owner S u w p := by
  cases p with
  | none => exact .erased
  | some j =>
    by_cases lt : j < w.logical.size
    · have origin := a j rfl lt
      cases e : Root.of x with
      | fresh => rw [e] at origin; contradiction
      | unknown => rw [e] at paid; exact False.elim paid
      | slot k =>
        rw [e] at origin paid
        exact .moved ⟨k,paid.1,paid.2,origin⟩
    · exact .allocated (by rw [w.size]; omega)

namespace Tests
private def leaf : Heap := #[.node "A" 0 []]
private def pair : Heap := leaf.push (.pair true true (some 0) (some 0))
private def code : Emission.Closure.Fn := .mk fun _ => .ret none
private def captured : Heap := leaf.push (.fn [some 0,some 0] code)

private theorem made : Built #[] leaf :=
  .push .start (.node "A" 0 []) (by intro _ h; contradiction)

theorem pairCut :
    Built #[] pair ∧ Clear pair 1 ∧ ¬Clear pair 0 ∧ Clear pair.pop 0 := by
  have b : Built #[] pair := made.pair _ _ (by decide) (by decide)
  have base : Closure.ClosedHeap #[] := by intro i c e; simp at e
  refine ⟨b,b.isolate base (by decide) (by decide),blocked (by simp [BoxOf.children]),?_⟩
  rw [pair,Array.pop_push]
  exact made.isolate base (by decide) (by decide)

theorem closureCut :
    Built #[] captured ∧ Clear captured 1 ∧ ¬Clear captured 0 ∧ Clear captured.pop 0 := by
  have b : Built #[] captured := made.capture code (by
    intro p h; simp at h; subst p; decide)
  have base : Closure.ClosedHeap #[] := by intro i c e; simp at e
  refine ⟨b,b.isolate base (by decide) (by decide),blocked (by simp [BoxOf.children]),?_⟩
  rw [captured,Array.pop_push]
  exact made.isolate base (by decide) (by decide)
end Tests

#print axioms generated
#print axioms construction
#print axioms separate
#print axioms Tests.pairCut
#print axioms Tests.closureCut
end AutoRegion.ReturnConstruction
