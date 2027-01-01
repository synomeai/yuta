import Yuta.Kernel_CanonicalValues
import Yuta.Kernel_ClosedEvaluation

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory
open Yuta.Term
namespace Canonical
variable {d : Env} {g : Ctx} {t a u : Expr}

-- Normality excludes the only obstruction to closed canonicity for any resolution.
theorem value (j : TypesWith Listed (asSig d) [] t a) (n : normal t = true) : Value d a t := by
  rcases Yuta.Typing.valueOr j ((normal_iff_settled t).mp n).1 rfl with v | ⟨_,w,_⟩
  · exact v
  · exact absurd n w.notNormal

theorem Value.notEmpty {key ix} {f : Family} (v : Value d (.fam key ix) t)
    (found : family d key = .ok f) : f.rows ≠ [] := by
  obtain ⟨_,_,_,_,_,h,r,_⟩ := v.sourceData
  cases found.symm.trans h
  intro empty
  simp [empty] at r

theorem noNormal {key ix} {f : Family} (found : family d key = .ok f) (empty : f.rows = [])
    (j : TypesWith Listed (asSig d) [] t (.fam key ix)) : normal t = false :=
  Bool.eq_false_iff.mpr fun n => (value j n).notEmpty found empty

-- A closed normal proof in the family built by Yuta.Term.equality relates only
-- indices that already compute to the same term.
theorem equalityValue {key x y A} (found : family d key =
      .ok ⟨[A,lift 1 A],[⟨[.stored (.index A)],[.var 0,.var 0]⟩]⟩)
    (j : TypesWith Listed (asSig d) [] t (.fam key [x,y])) (n : normal t = true) : Join x y := by
  obtain ⟨_,i,row,xs,_,h,r,args,p⟩ := (value j n).sourceData
  cases found.symm.trans h
  cases i with
  | succ => simp at r
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at r
    subst r
    cases args with
    | cons _ rest =>
      cases rest
      have indices := (Yuta.Typing.Meet.of p).2
      exact (indices.get (i := 0) rfl rfl).symm.trans (indices.get (i := 1) rfl rfl)

-- Any reduction order may be used to reach the normal form.
theorem reachedValue {q : Request} (closed : q.ctx = []) (ok : q.check d t = .ok ())
    (p : Star (expanded d t) u) (n : normal u = true) :
    Value {d with globals := []} (expanded d q.expected) u := by
  have j := Yuta.Typing.Ordered.listed (Delta.expandedMulti ok p)
  rw [closed,List.map_nil] at j
  exact value j n

theorem checkedValue {q : Request} {n} (closed : q.ctx = [])
    (ok : q.check d t = .ok ()) (run : computeAt n (expanded d t) = .ok u) :
    Value {d with globals := []} (expanded d q.expected) u :=
  reachedValue closed ok (Compute.star run) (checkedNormal ok run)

-- A closed term accepted at an empty family reaches no normal form. This
-- is not yet consistency: normalization would have to exclude the term.
theorem emptyUnreachable {key ix} {f : Family} (found : family d key = .ok f)
    (empty : f.rows = []) (ok : Request.check ⟨[],.fam key ix⟩ d t = .ok ())
    (p : Star (expanded d t) u) : normal u = false := by
  have j := Yuta.Typing.Ordered.listed (Delta.expandedMulti ok p)
  simp only [expanded,expand] at j
  exact noNormal (d := {d with globals := []}) found empty j

theorem emptyDiverges {key ix} {f : Family} (found : family d key = .ok f)
    (empty : f.rows = []) (ok : Request.check ⟨[],.fam key ix⟩ d t = .ok ()) (n : Nat) :
    computeAt n (expanded d t) ≠ .ok u := by
  intro run
  have bad := emptyUnreachable found empty ok (Compute.star run)
  rw [checkedNormal ok run] at bad
  contradiction

#print axioms value
#print axioms equalityValue
#print axioms checkedValue
#print axioms emptyUnreachable
#print axioms emptyDiverges
end Canonical
end Yuta.Metatheory
