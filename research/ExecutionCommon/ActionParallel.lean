import ActionRights
import IssuedFork

namespace Yuta.Admission.Actions
export Yuta.Admission.Fork (fork fork_eq fields fields_eq parallelAt parallel_eq)
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine
variable {D : Fams} {S : Scope} {a t : Expr}

theorem runsParallel {is : List Yuta.Admission.Item} {l g} (T : Yuta.Admission.Table D)
    (built : Yuta.Admission.Built D is) (whole : Whole is) (loaded : Loaded D is l g)
    (r : Issuance D (scope is) t a) (rev : Bool)
    (asks : ∀ i, Surface.Machine.Reads t i → l.getD i false = true) :
    Runs (fun n => parallelAt rev n g r.code) (Holds D true · ((scope is).at_ t)) := by
  simp only [parallel_eq]
  exact r.runs T built whole loaded asks

-- Extract the logical operands from a checked pair, including weights.
-- The actual code and generation split come from that same issuance.
open Research.Ownership
theorem pair {A x y} (r : Issuance D S (.pack A x y) a)
    (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some (.pass .linear)) :
    ∃ (b c : YutaUsage.Mode) (u v : Uses) (l s : Action),
      Admit D S b.consumes x u ∧ Admit D S c.consumes y v ∧
      l.den = times b.weight u ∧ s.den = times c.weight v ∧
      r.action.den = plus l.den s.den ∧
      Research.Ownership.Join (Ledger.piece (active h) owner l)
        (Ledger.piece (active h) owner s) (Ledger.privatePart (active h) owner) ∧
      Valid h (Ledger.privatePart (active h) owner) (Ledger.common (active h) owner) ∧
      ∀ rev n g, parallelAt rev n g r.code = evalAt n g r.code := by
  have ad := r.valid.admit
  generalize e : r.action.den = w at ad
  cases ad with
  | @usePack b c _ _ _ _ _ _ _ u _ v _ _ _ px py _ _ =>
    let l := Action.draw (times b.weight u)
    let s := Action.draw (times c.weight v)
    have eq : r.action.den = plus l.den s.den := by
      simp only [l,s,Action.drawDen]; exact e
    obtain ⟨j,_,cap,_⟩ := Ledger.parallel r eq h owner valid
    exact ⟨b,c,u,v,l,s,px,py,Action.drawDen _,Action.drawDen _,e.symm.trans eq,j,cap,
      fun rev n g => parallel_eq rev n g _⟩

-- Disjoint tickets also commute as writes in the separate heap model.
theorem writes {x y : Action} (cap : Budget S.frame (x.add y).den)
    (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some (.pass .linear))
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
end Yuta.Admission.Actions
