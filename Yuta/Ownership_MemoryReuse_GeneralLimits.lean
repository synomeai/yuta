import Yuta.Ownership_Memory_Acceptance

/-! Boundaries of local reuse. These are VM heap examples, not source
    programs that pass the checker. No live child counter is adjusted. -/
namespace Yuta.Memory.GeneralLimits
open Model

/-- If the roots and child counters stay fixed, an in-place update must
    preserve every other pointer's multiplicity, not merely the arity. -/
theorem mustPreserve {a a' h r i old new}
    (l : Ledger a h r) (e : cell h i = some old)
    (q : Ledger a' (h.set i (some new)) r) (j : Nat) (ne : i ≠ j) :
    (vals old.fields).count (.ptr j) = (vals new.fields).count (.ptr j) := by
  have before := l.balance j
  have after := q.balance j
  unfold rc incoming at before after
  rw [setOther ne] at after
  have delta := updateEdges (getCell e) (some new) (.ptr j)
  change (edges (h.set i (some new))).count (.ptr j) + (vals old.fields).count (.ptr j) =
    (edges h).count (.ptr j) + (vals new.fields).count (.ptr j) at delta
  omega

def leaf (j : Nat) : Box := ⟨.node "Leaf" j,[],none⟩
def fork (u v : Nat) : Box :=
  ⟨.node "Tree" 0,[⟨linear,.ptr u⟩,⟨linear,.ptr v⟩],none⟩
def initial : Heap := [some (leaf 0),some (leaf 1),some (fork 0 1)]
def hist : History := [((leaf 0).kind,[]),((leaf 1).kind,[]),((fork 0 1).kind,(fork 0 1).fields)]
def roots0 : List Value := [.ptr 2]

theorem correct : Ledger hist initial roots0 := by
  refine ⟨rfl,?_,?_⟩
  · intro i b e
    match i with
    | 0 | 1 | 2 =>
      change some _ = some b at e
      cases e
      exact ⟨rfl,by decide,by simp [vals,leaf,fork]⟩
    | _+3 => simp [cell,initial] at e
  · intro i
    match i with
    | 0 | 1 | 2 => rfl
    | n+3 => simp [rc,cell,initial,incoming,edges,fields,vals,roots0,leaf,fork]

def duplicated := initial.set 2 (some (fork 0 0))

/-- The parent and both original children are exclusive. A same-size
    rewrite duplicates a child and strands a different live allocation. -/
theorem uniqueAndSizedInsufficient :
    Ledger hist initial roots0 ∧
    (fork 0 1).refs = none ∧ incoming initial roots0 2 = 1 ∧
    (fork 0 1).fields.length = (fork 0 0).fields.length ∧
    incoming duplicated roots0 0 = 2 ∧ rc duplicated 0 = 1 ∧
    incoming duplicated roots0 1 = 0 ∧ rc duplicated 1 = 1 ∧
    (∀ a, ¬ Ledger a duplicated roots0) := by
  refine ⟨correct,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro a bad
  have err := mustPreserve correct (i := 2) (old := fork 0 1) rfl
    (new := fork 0 0) bad 0 (by decide)
  exact (by decide : (vals (fork 0 1).fields).count (.ptr 0) ≠
    (vals (fork 0 0).fields).count (.ptr 0)) err

/-- Even a counter-balanced rewrite is invalid if it introduces a cycle.
    Moving the root to a child leaves the old slot self-referential. -/
def selfLoop := initial.set 2 (some (fork 0 2))
theorem balanceInsufficient :
    (∀ i, rc selfLoop i = incoming selfLoop [.ptr 1] i) ∧
    (∀ a, ¬ Ledger a selfLoop [.ptr 1]) := by
  constructor
  · intro i
    match i with
    | 0 | 1 | 2 => rfl
    | n+3 => simp [rc,cell,selfLoop,initial,incoming,edges,fields,vals,leaf,fork]
  · intro a l
    have impossible := (l.matchBox 2 (fork 0 2) rfl).2.2 2 (by decide)
    omega

#print axioms mustPreserve
#print axioms uniqueAndSizedInsufficient
#print axioms balanceInsufficient
end Yuta.Memory.GeneralLimits

namespace Yuta.Memory.GeneralLimits
open Model

def pointer : Value → Bool
  | .ptr _ => true
  | _ => false

/-- Exact check for preserving the ledger in a single-slot update with
    unchanged roots and no adjustments to other boxes. This only checks
    the ledger. Source typing, ownership and readback are separate. -/
def preserves (old new : Box) : Bool :=
  count old == count new &&
    decide (((vals old.fields).filter pointer).Perm ((vals new.fields).filter pointer))

theorem noSelf {a h r b i} (l : Ledger a h r) (e : cell h i = some b) :
    (vals b.fields).count (.ptr i) = 0 :=
  List.count_eq_zero_of_not_mem (fun m => Nat.lt_irrefl _ ((l.matchBox i b e).2.2 i m))

theorem exactCheck {a h r i old} (l : Ledger a h r) (e : cell h i = some old) (new : Box) :
    preserves old new = true ↔ ∃ a', Ledger a' (h.set i (some new)) r := by
  simp only [preserves,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.perm_iff_count]
  constructor
  · rintro ⟨same,all⟩
    have flow (j : Nat) : (vals old.fields).count (.ptr j) = (vals new.fields).count (.ptr j) := by
      simpa only [List.count_filter (p := pointer) (a := Value.ptr j) rfl] using all (.ptr j)
    have la : i < a.length := l.size ▸ (List.getElem?_eq_some_iff.mp (getCell e)).choose
    refine ⟨a.set i (new.kind,new.fields),by simp [l.size],?_,?_⟩
    · intro j c hit
      by_cases eq : i = j
      · subst j
        rw [setHere e] at hit
        cases hit
        refine ⟨by simp [la],same ▸ (l.matchBox _ _ e).2.1,?_⟩
        intro k mem
        apply (l.matchBox _ _ e).2.2 k
        exact List.count_pos_iff.mp ((flow k).symm ▸ List.count_pos_iff.mpr mem)
      · rw [setOther eq] at hit
        exact ⟨by simpa [eq] using (l.matchBox _ _ hit).1,(l.matchBox _ _ hit).2⟩
    · intro j
      have delta := updateEdges (getCell e) (some new) (.ptr j)
      change _ + (vals old.fields).count _ = _ + (vals new.fields).count _ at delta
      rw [flow] at delta
      unfold incoming
      rw [Nat.add_right_cancel delta,← incoming,← l.balance]
      by_cases ij : i = j
      · subst j; simp [rc,setHere e,e,same]
      · simp [rc,setOther ij]
  · rintro ⟨a',q⟩
    have oldZero := noSelf l e
    have hit := setHere e (some new)
    have newZero := noSelf q hit
    constructor
    · have delta := updateEdges (getCell e) (some new) (.ptr i)
      change _ + (vals old.fields).count _ = _ + (vals new.fields).count _ at delta
      rw [oldZero,newZero] at delta
      have b := l.balance i
      have c := q.balance i
      simp only [rc,e,hit,Option.map_some,Option.getD_some,incoming] at b c
      omega
    · intro v
      cases v with
      | ptr j =>
        simp only [List.count_filter (p := pointer) (a := Value.ptr j) rfl]
        by_cases eq : i = j
        · subst j; exact oldZero.trans newZero.symm
        · exact mustPreserve l e q j eq
      | _ =>
        apply Eq.trans (List.count_eq_zero_of_not_mem (by simp [pointer]))
        exact (List.count_eq_zero_of_not_mem (by simp [pointer])).symm

#guard !preserves (fork 0 1) (fork 0 0)
#guard preserves (fork 0 1) (fork 1 0)
#print axioms exactCheck
end Yuta.Memory.GeneralLimits
