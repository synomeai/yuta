import Init

/-! A commit whose acknowledgement is lost. Without a record that survives, no
retry policy commits exactly once; with one, resending is safe. From K85.lean
and K10/RetryHost.lean (tag archive/before-proof-cleanup). -/
namespace Recovery.Retry

-- Crash after dispatch. Volatile state is identical for two histories
-- with different external commit status. No blind retry can ensure exactly once.
def commits (already retryNow : Bool) := already.toNat + retryNow.toNat
theorem blind : ¬ ∃ choose : Unit → Bool, ∀ already, commits already (choose ()) = 1 := by
  rintro ⟨choose,h⟩
  have a := h true
  have b := h false
  cases e : choose () <;> simp [commits,e] at a b

theorem withReceipt (already : Bool) : commits already (!already) = 1 := by
  cases already <;> rfl

structure Request where
  id : Nat
  content : Nat
  deriving DecidableEq, Repr

-- A separate recovery probe: the append log is independent of the
-- deduplication record. Lost acknowledgement must not enable blind retry.
structure Store where
  journal : List Request
  seen : List Request
  deriving DecidableEq

def appendOnce (s : Store) (r : Request) : Option Store :=
  match s.seen.find? (fun old => old.id == r.id) with
  | some old => if old = r then some s else none
  | none => some ⟨s.journal ++ [r], r :: s.seen⟩

def committed (r : Request) : Store := ⟨[r],[r]⟩

theorem retained (r : Request) : appendOnce (committed r) r = some (committed r) := by
  simp [appendOnce,committed]

theorem duplicateAfterLoss (r : Request) :
    appendOnce {committed r with seen := []} r = some ⟨[r,r],[r]⟩ := by
  simp [appendOnce,committed]

end Recovery.Retry
