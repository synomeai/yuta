import ReadEnd

namespace AutoRegion.Authority
open Regions
variable {h : Heap}

-- The existing last-read theorem is precisely the singleton case.
theorem finishedIff {env fields ask dst} :
    Finished h dst env fields ask ↔ Apart h (Available env fields ask) (· = dst) := by
  constructor
  · rintro done _ ⟨r,hr,path⟩ rfl
    exact done r hr path
  · exact fun safe r hr path => safe _ ⟨r,hr,path⟩ rfl

-- A use budget is a proof about a name. To protect an address, supply
-- the existing isolation argument and rule out competing placements.
theorem afterOnce {env i prior dst box ctx t} {u : Yuta.Term.Uses} {loc : Ref → Nat}
    (budget : YutaUsage.Fits Yuta.Term.lin (u i))
    (before after : Yuta.Term.Uses) (split : u = Yuta.Metatheory.plus before after)
    (paid : (before i).get 1 ≠ .none)
    (opened : OpenBox prior h dst box) (isolated : Isolated h dst env i)
    (ok : OK h)
    (live : ∀ p, Available env box.edges (Surface.Machine.Asked ctx t after) p → Present h p)
    (unique : ∀ q, Present h q → loc q = loc dst → q = dst) :
    Apart h (Available env box.edges (Surface.Machine.Asked ctx t after))
      (fun q => loc q = loc dst) := by
  have dead := (Yuta.Admission.lastOfOnce (LinearMemory.single budget) before after split paid).2
  have safe := finishedIff.mp (finishedOfDead (s := ctx) (t := t) opened isolated dead)
  rintro q ⟨p,hp,path⟩ eq
  have present := (priorReach (h' := h) ok (live p hp) (fun _ _ => rfl) path).2
  exact safe q ⟨p,hp,path⟩ (unique q present eq)

-- The actual checker supplies the split, both usage channels, and the
-- operand. Address isolation and placement still belong to the heap model.
theorem afterIssue {D S t env i prior dst box} {loc : Ref → Nat}
    (r : Yuta.Admission.Issued D S t) (pick : r.consume = some i)
    (opened : OpenBox prior h dst box) (isolated : Isolated h dst env i)
    (ok : OK h)
    (live : ∀ p, Available env box.edges (Surface.Machine.Asked S t r.remaining) p → Present h p)
    (unique : ∀ q, Present h q → loc q = loc dst → q = dst) :
    Apart h (Available env box.edges (Surface.Machine.Asked S t r.remaining))
      (fun q => loc q = loc dst) := by
  have lin := (Yuta.Admission.Scope.consume_iff.mp pick).2
  exact afterOnce (r.budget i ⟨Yuta.Term.lin,.univ 0⟩
    (by simp [Yuta.Admission.Scope.frame,lin,Yuta.Term.lin]))
    (Yuta.Metatheory.delta i) r.remaining ((r.residual_iff pick _).mpr rfl)
    (by simp [Yuta.Metatheory.delta]) opened isolated ok live unique

-- A mode constrains demand. It never names an address or issues a right.
theorem erasedDemand {m d} (off : YutaUsage.Mode.live m = false) (fits : YutaUsage.Fits m d) :
    d.get 1 = .none := by
  have le := (fits 1).2
  have zero : m.weight.get 1 = .none := by
    cases m with
    | index | copied => rfl
    | pass pm => cases pm <;> first | rfl | contradiction
  rw [zero] at le
  cases e : d.get 1 <;> rw [e] at le <;> first | rfl | contradiction

namespace Examples
-- Only survivor is a root. Removing parent preserves all observations
-- but leaves an invalid edge from the unreachable child to parent.
private def survivor : Ref := ⟨0,1⟩
private def sample := add (add (add (fun _ => none) parent ⟨7,[]⟩)
  child ⟨9,[parent]⟩) survivor ⟨5,[]⟩

theorem sampleOK : OK sample := by
  unfold sample
  refine addOK (addOK (addOK ?_ rfl ?_) rfl ?_) rfl ?_
  · intro _ _ e; contradiction
  · simp
  · simp only [List.mem_singleton]
    rintro q rfl
    exact ⟨by decide,_,rfl⟩
  · simp

theorem observationsWeaker :
    Same (· = survivor) sample (erase sample (· = parent)) ∧
    ¬ OK (erase sample (· = parent)) := by
  constructor
  · apply preserve _ erasedOutside
    rintro _ ⟨_,rfl,r⟩ rfl
    cases r with
    | next e member _ =>
      have load : sample survivor = some ⟨5,[]⟩ := rfl
      rw [load] at e
      cases e
      contradiction
  · intro ok
    exact (okIff sampleOK).mp ok child ⟨9,[parent]⟩ rfl (by decide) parent (by simp) rfl

-- Keeping an indirect alias makes the very same erasure observable.
example : Regions.read sample child [0] = some 7 ∧
    Regions.read (erase sample (· = parent)) child [0] = none := by decide

-- Different logical depths alone are no guarantee of physical separation.
example : parent ≠ child ∧ parent.slot = child.slot := by decide

-- Moving authority changes neither references nor their observations.
-- The same valid resource can be on either side of the separation.
open Research.Ownership in
theorem independentTests :
    ∃ M a f, Valid M a f ∧ a 0 = some 0 ∧
      ¬ Apart sample (· = child) (· = parent) ∧
      Valid M (put a 0 none) (put f 0 (some 0)) ∧
      ¬ Ledger.HoldsAll (put a 0 none) (· = 0) ∧
      Apart sample (· = survivor) (· = parent) := by
  let M : Research.Ownership.Heap := fun i => ⟨0, [7,9,5][i]?⟩
  have valid : Valid M (active M) noneHeld := fun _ => .inr ⟨rfl,rfl⟩
  have owns : active M 0 = some 0 := rfl
  refine ⟨_,_,_,valid,owns,?_,transfer valid owns,?_,?_⟩
  · intro a
    exact a parent ⟨child,rfl,.next (n := ⟨9,[parent]⟩) (q := parent) rfl (by simp) .here⟩ rfl
  · intro a
    obtain ⟨_,bad⟩ := a 0 rfl
    simp [put] at bad
  · exact (eraseIff sampleOK (by rintro _ rfl; exact ⟨_,rfl⟩)).mp observationsWeaker.1

end Examples

#print axioms Examples.independentTests
#print axioms robustIff
#print axioms stable
#print axioms fullIff
#print axioms finishedIff
#print axioms erasedDemand
#print axioms Examples.observationsWeaker
end AutoRegion.Authority
#print axioms AutoRegion.Authority.Ledger.retireIff
#print axioms AutoRegion.Authority.Ledger.releaseIff
#print axioms AutoRegion.Authority.Ledger.covered
#print axioms AutoRegion.Authority.afterIssue
#print axioms AutoRegion.Authority.afterOnce
#print axioms AutoRegion.Authority.Ledger.fullReleaseIff
