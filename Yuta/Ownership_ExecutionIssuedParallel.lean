import Yuta.Ownership_ExecutionIssuedOnly
import Yuta.Ownership_ExecutionIssuedFork

namespace Yuta.Admission.IssuedOnly
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine Yuta.Admission.Fork
variable {D : Fams} {S : Scope} {t : Expr}

theorem runsParallel {is : List Yuta.Admission.Item} {l g} (T : Yuta.Admission.Table D)
    (built : Yuta.Admission.Built D is) (whole : Whole is) (loaded : Loaded D is l g)
    (r : Issued D (scope is) t) (rev : Bool)
    (asks : ∀ i, Surface.Machine.Reads t i → l.getD i false = true) :
    Runs (fun n => parallelAt rev n g (code r)) (Holds D true · ((scope is).at_ t)) := by
  simp only [parallel_eq]
  exact runs T built whole loaded r asks

-- Extract the logical operands from a checked pair, including weights.
-- The actual code and generation split come from that same issuance.
open Research.Ownership
theorem pair {A x y} (r : Issued D S (.pack A x y))
    (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some (.linear)) :
    ∃ (b c : YutaUsage.Grant) (u v : Uses) (l s : Uses),
      Admit D S b.consumes x u ∧ Admit D S c.consumes y v ∧
      l = times b.weight u ∧ s = times c.weight v ∧
      r.cost.den = plus l s ∧
      Research.Ownership.Join (Ledger.piece (active h) owner l)
        (Ledger.piece (active h) owner s) (Ledger.privatePart (active h) owner) ∧
      Valid h (Ledger.privatePart (active h) owner) (Ledger.common (active h) owner) ∧
      ∀ rev n g, parallelAt rev n g (code r) = evalAt n g (code r) := by
  have ad : Admit D S true (.pack A x y) r.cost.den := r.admit
  generalize e : r.cost.den = w at ad
  cases ad with
  | @usePack _ _ b c _ _ _ _ _ u _ v _ _ _ px py _ _ =>
    let l := (times b.weight u)
    let s := (times c.weight v)
    have eq : r.cost.den = plus l s := by
      exact e
    have budget : Budget S.frame r.cost.den := r.budget
    rw [eq] at budget
    obtain ⟨j,cap⟩ := Ledger.split budget h owner valid
    exact ⟨b,c,u,v,l,s,px,py,rfl,rfl,e.symm.trans eq,j,cap,
      fun rev n g => parallel_eq rev n g _⟩

-- Disjoint tickets also commute as writes in the separate heap model.
theorem writes {x y : Uses} (cap : Budget S.frame (plus x y))
    (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some (.linear))
    {p q g k} (l : Ledger.piece (active h) owner x p = some g)
    (r : Ledger.piece (active h) owner y q = some k) (v w : Nat) :
    p ≠ q ∧ write (write h p v) q w = write (write h q w) p v := by
  have ne : p ≠ q := by
    intro e
    subst q
    exact noDouble (Ledger.split cap h owner valid).1 l r
  refine ⟨ne,?_⟩
  funext i
  by_cases a : i = p
  · subst i; simp [write,Research.Ownership.put,ne]
  · simp [write,Research.Ownership.put,a,Ne.symm ne]

#print axioms writes
#print axioms parallel_eq
#print axioms runsParallel
#print axioms pair
end Yuta.Admission.IssuedOnly
