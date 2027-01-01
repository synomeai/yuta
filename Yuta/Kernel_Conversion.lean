import Yuta.Kernel_DirectEvaluation
import Yuta.Kernel_ComputeEnds

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory Yuta.Metatheory.Compute

/-- One traversal of the accessible evaluation graph. No runtime bound. Most
types that a checker meets are normal already, and stay as they are. -/
def nf (t : Expr) (sn : SN t) : Expr := if settled t = true then t else Direct.normalize t sn

-- Compatibility in proofs only. No old evaluator is run to construct nf.
theorem computed {t} (sn : SN t) : ∃ n, computeAt n t = .ok (nf t sn) := by
  obtain ⟨n,v,h⟩ := ends sn
  have e : computeAt n t = .ok v := h n (Nat.le_refl _)
  unfold nf
  split
  · rename_i s
    exact ⟨n,by rw [e,← starSettled (correct e).1 s]⟩
  · exact ⟨n,by rw [Direct.agrees sn e]; exact e⟩

theorem agrees {t u n} (sn : SN t) (e : computeAt n t = .ok u) : nf t sn = u := by
  obtain ⟨_,p⟩ := computed sn
  exact Compute.agrees p e

#print axioms nf
#print axioms agrees

theorem reaches {t} (s : SN t) : Star t (nf t s) ∧ settled (nf t s) = true := by
  obtain ⟨_,p⟩ := computed s
  exact correct p

-- A genuine normal form has no redex, even a self-loop such as omega.
def Irreducible (t : Expr) := ∀ u, ¬ Red t u
def Normalizes (t u : Expr) := Star t u ∧ Irreducible u

theorem noSelf {t} (sn : SN t) : ¬ Red t t := by
  induction sn with
  | intro t _ ih => exact fun r => ih t r r

theorem nfSpec {t} (sn : SN t) : Normalizes t (nf t sn) := by
  obtain ⟨s,f⟩ := reaches sn
  refine ⟨s,fun u r => ?_⟩
  cases stable r.par f
  exact noSelf (sn.reds s.reds) r

theorem irreducibleFixed {t u} (i : Irreducible t) (s : Star t u) : t = u := by
  cases s.reds with
  | refl => rfl
  | cons r _ => exact (i _ r).elim

theorem normalUnique {t u v} (a : Normalizes t u) (b : Normalizes t v) : u = v := by
  obtain ⟨_,l,r⟩ := a.1.join.symm.trans b.1.join
  exact (irreducibleFixed a.2 l).trans (irreducibleFixed b.2 r).symm

theorem uniqueNF {t} (sn : SN t) : ∃ u, Normalizes t u ∧ ∀ v, Normalizes t v → v = u :=
  ⟨_,nfSpec sn,fun _ h => normalUnique h (nfSpec sn)⟩

def Normalizer := ∀ t, SN t → {u // Normalizes t u}
def certified : Normalizer := fun t sn => ⟨nf t sn,nfSpec sn⟩

theorem interchangeable (a b : Normalizer) : a = b := by
  funext t sn
  exact Subtype.ext (normalUnique (a t sn).property (b t sn).property)

def same (a b : Expr) (x : SN a) (y : SN b) : Bool := a == b || nf a x == nf b y

theorem exactJoin {a b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Join a b := by
  obtain ⟨p,u⟩ := reaches x
  obtain ⟨q,v⟩ := reaches y
  rw [same,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  constructor
  · rintro (rfl | e)
    · exact .refl _
    · exact ⟨_,p,e.symm ▸ q⟩
  · intro j
    exact .inr (unique (p.join.symm.trans (j.trans q.join)) u v)

#print axioms exactJoin
end Yuta.Decision.Total
