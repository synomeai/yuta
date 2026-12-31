import TicketContext
import BindingReleaseTests

namespace TicketContext.Tests
open UK2 Yuta.Memory Arena Generate.Tests Arena.Flow.Tests ReadSub.Tests BindingRelease.Tests

def trial (t : Expr) := do
  let d ← bitD
  let q ← BindingFlow.compile d t bit
  let result ← BindingRelease.evaluate q [] [] [] ⟨0,[]⟩ 2048
  let [⟨_,.ptr j⟩] := result.stack | none
  let _ ← Pop.get result.store.rows j
  return (q.fresh,BindingRelease.issued [q],j,result.store.next)

def second (rhs : Expr) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d rhs bit
  return BindingRelease.issued [y,x]

-- The checker simplifies direct beta redexes before the projection.
#guard trial off == some (true, [0], 0, 1)
#guard trial (.app (.lam .once linear bit (.var 0)) off) == some (true, [0], 0, 1)
#guard trial (.app (.lam .once reuse bit off) off) == some (true, [0], 0, 1)
-- Both runs return a newly allocated row without a static ticket.
#guard trial (.elim "Bit" [[],[]] (.lam .many .index bit bit) [off,off] off) == some (false, [], 1, 2)
#guard trial (.app (.lam .once linear bit (invert (.var 0))) off) == some (false, [], 1, 2)
#guard second off == some [0,1]
#guard second (.var 0) == some [1]

#print axioms TicketContext.paidAt
#print axioms TicketContext.checked
#print axioms TicketContext.allRights
#print axioms TicketContext.distinct
#print axioms TicketContext.partition
#print axioms TicketContext.live
#print axioms TicketContext.allocated
end TicketContext.Tests
