import research.UK3.Reduction
import research.UK2.Normalization

namespace UK3
open UK2

-- A route in the target list was already present in the source.
theorem Pars.source {xs ys} (p : Pars xs ys) {j : Nat} {y} (h : ys[j]? = some y) :
    ∃ x, xs[j]? = some x := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  rw [← p.size] at lt
  exact ⟨_,List.getElem?_eq_getElem lt⟩

theorem Par.stable {t u} (p : Par t u) (n : normal t = true) : t = u := by
  induction p using Par.rec (motive_2 := fun xs ys _ => (xs.map normal).all id = true → xs = ys) with
  | iota _ bs xs arm path len _ _ _ =>
    obtain ⟨_,e⟩ := bs.source arm
    have h := headStable _ n
    rw [dispatch e path (len.trans xs.size.symm)] at h
    contradiction
  | beta | pair => have h := headStable _ n; contradiction
  | univ | var | global | nil => rfl
  | cons _ _ l r =>
    rename_i k
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at k
    rw [l k.1,r k.2]
  | pi _ _ l r | lam _ _ l r | sigma _ _ l r =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1,r n.2]
  | app _ _ l r =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.2,r n.2]
  | pack _ _ _ l r s =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.1,r n.1.2,s n.2]
  | split _ _ _ l r s | elim _ _ _ l r s =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.1.2,r n.1.2,s n.2]
  | intro _ l | fam _ l => rw [l (by simpa only [normal] using n)]

theorem Star.stable {t u} (p : Star t u) (n : normal t = true) : t = u := by
  induction p with
  | refl => rfl
  | cons l _ ih => cases l.stable n; exact ih n

theorem Join.unique {a b} (p : Join a b) (l : normal a = true) (r : normal b = true) : a = b := by
  obtain ⟨_,u,v⟩ := p
  exact (u.stable l).trans (v.stable r).symm

theorem uniqueReplay {d a t} (x y : Replay d a t) : x.term = y.term :=
  (confluence (normStar x.computed) (normStar y.computed)).unique x.stable y.stable

-- Only the expanded source is checked here. The target check in Replay
-- remains useful for its independent usage and implementation checks.
theorem replayDerivation {d a t} (x : Replay d a t) :
    Judges {d with globals := []} [] x.term (expanded d a) :=
  checkedMulti x.original (normStar x.computed)

theorem checkedNorm {d q t u n} (ok : Request.check q d t = .ok ()) (runOk : norm n t = .ok u) :
    Judges d q.ctx u q.expected := checkedMulti ok (normStar runOk)

#print axioms uniqueReplay
#print axioms checkedNorm
#print axioms replayDerivation
end UK3
