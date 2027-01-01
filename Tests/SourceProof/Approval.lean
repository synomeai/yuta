import Yuta.Surface_Closed
import Tests.SourceProof.Reread

namespace Surface
/-- A successful reread and kernel closure suffice for every builder. -/
theorem Approved.preserves {prepare all b} (ok : Approved prepare all b)
    (whole : Reread.Whole b.core) :
    ∃ ms, b.core.written all = .ok ms ∧ Reread.Preserves ms b := by
  obtain ⟨ms,written⟩ := ok.written
  exact ⟨ms,written,Reread.acceptedWith _ written ok.2.2 whole⟩

#print axioms Approved.preserves

/-- The completion check on the execution path supplies the last
condition of acceptedWith, for any builder that passed approval. -/
theorem Closed.preserves {prepare : Builder} {all : List Spec} (c : Closed prepare all) :
    ∃ b ms, prepare all = .ok b ∧ b.core = c.world ∧
      c.world.written all = .ok ms ∧ Reread.Preserves ms b := by
  obtain ⟨b,ok,eq⟩ := c.valid
  obtain ⟨ms,written,preserves⟩ := ok.preserves (by rw [eq]; exact c.whole)
  exact ⟨b,ms,ok.1,eq,eq ▸ written,preserves⟩

#print axioms Closed.preserves
end Surface
