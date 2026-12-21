import K10.Completion
namespace Yuta.K10.Storage.Completion.Tests
open Retry Research.K70.Rights

def retry := include_str "../Examples/Retry/Retry.yuta"
def grant : Ticket := ⟨fixed.key,.owner⟩
def host := scripted .refused .accepted

def trial (t : Option Ticket) (h : Option Host) :=
  Completion.demo retry "forward" "reverse" ["auto","copy"] t h

#guard (trial none (some host)).toOption == some "transfer=forward:reverse:copy candidates=1 pending=grant"
#guard (trial (some grant) none).toOption == some "pending=reply"
#guard (trial (some {grant with role := .left}) (some host)).toOption.isNone
#guard (trial (some {grant with key := next grant.key}) (some host)).toOption.isNone
#guard (trial (some grant) (some host)).toOption.isSome
#guard (linkPlan (retry.replace "submit(next)" "submit(ticket)") "forward" "reverse"
  ["auto","copy"]).toOption.isNone

example : (choose .forward .reverse [.raw] .auto).toOption = none := by rfl
example : (choose .forward .reverse [.copy,.direct] .auto).toOption = none := by rfl
example : (choose .forward .reverse [.copy] (.manual .copy "reverse:forward:copy")).toOption =
    none := by rfl

-- Missing evidence is not a negative proof. In particular the unsigned
-- implementation is extensionally the very same move as a certified one.
example (a b : Store) : offer a b .unsigned =
    some ⟨(copy a.value b.value).move,.missing⟩ := rfl

theorem rawCannotBeCertified :
    ¬ ∃ x : Choice .forward .reverse, x.transfer.move = rawCopy := by
  rintro ⟨x,h⟩
  have law := x.transfer.preserves
  rw [h] at law
  exact rawCopyInvalid law

example (l : Linked) (h : Host) (xs : Records) :
    l.resume none (some h) xs = .ok .needGrant := rfl

example (l : Linked) (h : Host) (xs : Records) :
    ∃ o, l.resume (some ⟨l.ticket.target.key,.owner⟩) (some h) xs = .ok (.finished o) ∧
      o.saved = xs ++ o.receipt.journal ∧ o.receipt.journal.length ≤ 1 := by
  obtain ⟨o,e,s,z,_⟩ := safe l.plan.device l.ticket h xs
  refine ⟨o,?_,s,z⟩
  simp [Linked.resume,Plan.image,e]
  rfl

end Yuta.K10.Storage.Completion.Tests
