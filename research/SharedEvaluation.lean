import Yuta.Kernel.OneContext.Runs

namespace Surface.Machine.SharedEvaluation
open UK2

-- The key includes the whole kernel and entry, not merely explicit arguments.
def results (d : Kernel) (t : Expr) (v : Value) :=
  ∃ n, loadAt d.families n d.module.items (d.entry t) = .ok v

theorem uniqueResult {d : Kernel} {t : Expr} {x y : Value}
    (a : results d t x) (b : results d t y) : x = y := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨m,hm⟩ := b
  exact Agree.load n m _ _ _ _ hn hm

-- Every accepted entry in a whole module has a unique successful value.
theorem total (d : Kernel) (whole : OneContext.Whole d.module.items)
    {t ty : Expr} (ok : d.accepts t ty = true) :
    ∃ v, results d t v ∧ ∀ w, results d t w → w = v := by
  obtain ⟨v,_,⟨n,hn⟩,_⟩ := d.runs whole ok
  have run : results d t v := ⟨n,hn n (Nat.le_refl _)⟩
  exact ⟨v,run,fun _ h => uniqueResult h run⟩

-- Replacing recomputation by a previously obtained value in a pure consumer.
-- Does not imply a right to duplicate or discard a linear variable.
theorem share {B : Type} {d : Kernel} {t : Expr} {x y : Value}
    (a : results d t x) (b : results d t y) (consumer : Value → Value → B) :
    consumer x y = consumer x x := by rw [uniqueResult b a]

-- Successful caching need not reproduce fuel exhaustion.
theorem later {d : Kernel} {t ty : Expr} {x : Value}
    (whole : OneContext.Whole d.module.items) (ok : d.accepts t ty = true)
    (cached : results d t x) :
    ∃ n, ∀ m ≥ n, loadAt d.families m d.module.items (d.entry t) = .ok x := by
  obtain ⟨v,_,⟨n,hn⟩,_⟩ := d.runs whole ok
  have hv : results d t v := ⟨n,hn n (Nat.le_refl _)⟩
  rw [uniqueResult cached hv]
  exact ⟨n,hn⟩
#print axioms total
#print axioms share
#print axioms later
end Surface.Machine.SharedEvaluation
