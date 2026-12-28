import Yuta.Surface.Closed
import Tests.SourceProof.Reread

namespace Surface
/-- For a completed input, the public entry supplies both the written
modules and the comparison. No parser or compiler correctness assumption
is needed. The kernel log and the comparisons are checked in Lean.
Open specifications can also pass accept, but do not supply a closed
interpretation of their unsupplied declarations. -/
theorem accepted {all : List Module} {b : Built} (ok : accept all = .ok b)
    (whole : Reread.Whole b.world) :
    ∃ ms, b.world.written all = .ok ms ∧ Reread.Preserves ms b := by
  unfold accept at ok
  cases made : certify build all with
  | error e => rw [made] at ok; cases ok
  | ok r =>
    rw [made] at ok
    cases ok
    have read := r.property.2.2
    unfold Reread.everything at read
    cases written : r.val.world.written all with
    | error e =>
      unfold Reread.everythingWith at read
      rw [written] at read
      obtain ⟨_,_,read⟩ := Reread.passed read
      cases read
    | ok ms => exact ⟨ms,rfl,Reread.acceptedWith _ written read whole⟩

#print axioms accepted

/-- The completion check on the execution path supplies the last
condition of acceptedWith, for any builder that passed approval. -/
theorem Closed.preserves {prepare : Builder} {all : List Module} (c : Closed prepare all) :
    ∃ b ms, prepare all = .ok b ∧ b.world = c.world ∧
      c.world.written all = .ok ms ∧ Reread.Preserves ms b := by
  obtain ⟨b,⟨made,_,read⟩,eq⟩ := c.valid
  have whole : Reread.Whole b.world := by
    rw [eq]
    exact List.all_eq_true.mpr c.whole
  unfold Reread.everything at read
  cases written : b.world.written all with
  | error e =>
    unfold Reread.everythingWith at read
    rw [written] at read
    obtain ⟨_,_,read⟩ := Reread.passed read
    cases read
  | ok ms =>
    exact ⟨b,ms,made,eq,by rw [← eq]; exact written,Reread.acceptedWith _ written read whole⟩

#print axioms Closed.preserves
end Surface
