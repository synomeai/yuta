import Yuta.Kernel.Relation
import Yuta.Kernel.ComputeEnds

namespace Tests.Interpretation
open Yuta.Term Yuta.Metatheory Yuta.Admission.Many

/-- A singleton relation is exactly a predicate on terms. -/
theorem singleton (R : Rel Unit) : ∃ P : Pred, (R = fun t => P (t ())) ∧
    ∀ Q : Pred, (R = fun t => Q (t ())) → Q = P := by
  refine ⟨fun x => R (fun _ => x), rfl, ?_⟩
  intro P h
  exact funext fun x => (congrFun h (fun _ => x)).symm

/-- On one side a universe member determines a unique predicate,
closed under the same conversion as the original relation. -/
theorem unary {T : Yuta.Typing.Table} {G : Reading Unit} {n : Nat} {A : Expr}
    (good : Given G) (h : Level T G n (fun _ => A)) :
    ∃ P : Pred, Saturated (ι := Unit) (fun t => P (t ())) ∧
      ∀ Q : Pred, Interp T G (Level T G) (· < n) (fun _ => A) (fun t => Q (t ())) ↔ Q = P := by
  obtain ⟨R,r⟩ := levelIff.mp h
  obtain ⟨P,e,u⟩ := singleton R
  refine ⟨P,e ▸ Interp.closed good (fun k _ => levelClosed k) r,fun Q => ?_⟩
  exact ⟨fun q => u Q (Interp.unique good r q),fun eq => eq.symm ▸ (e ▸ r)⟩

/-- Conversion forgets an unused, diverging argument. Scalar reducibility
still requires that argument to normalize. -/
theorem discarded (T : Yuta.Typing.Table) (G : Reading Unit) :
    Level T G 1 (fun _ => Discarded.drop) ∧ ¬ Yuta.Typing.Level T 1 Discarded.drop := by
  constructor
  · have j : Same (ι := Unit) (fun _ => Discarded.drop) (fun _ => .univ 0) :=
      Same.of fun _ => ⟨_,Discarded.hasNormal.star,.refl⟩
    exact levelIff.mpr ⟨_,.step j (.univ (k := 0) (by decide))⟩
  · intro h
    exact Discarded.neverHalts (Yuta.Typing.levelIff.mp h).1.halts

/-- A product reading on one side recovers the original interpretation,
including universes and dependent families. -/
theorem singleMeans {T : Yuta.Typing.Table} {H : Yuta.Typing.Hole} {A : Expr} {P : Pred} :
    Logical.product (ι := Unit) (Yuta.Typing.Means T H) (fun _ => A) (fun x => P (x ())) ↔
      Yuta.Typing.Means T H A P := Logical.singleton

/-- Independent substitutions need not be equal on the two sides. -/
theorem two {d : Yuta.Typing.Sig} {g t a} (D : Yuta.Typing.Declared d) (j : Yuta.Typing.Types d g t a)
    (s : Bool → Sub) (v : ∀ k, Yuta.Typing.Valid d.fams {} (s k) g) :
    SN (run (s false) t) ∧ SN (run (s true) t) := by
  have ad := Yuta.Typing.adequate D (T := d.fams) fun _ _ h => h
  have z := Yuta.Typing.strongMany Yuta.Typing.noHole ad j s (Logical.valid_iff.mpr v)
  exact ⟨z false,z true⟩

theorem productRejectsDiscarded (T : Yuta.Typing.Table) :
    ¬ Logical.Member (Logical.product (ι := Unit) (Yuta.Typing.Means T {}))
      (fun _ => .univ 1) (fun _ => Discarded.drop) := by
  rintro ⟨R,r,m⟩
  have p := Logical.singleton.mp r
  exact Discarded.neverHalts (((p.candidate Yuta.Typing.noHole).strong m).halts)

/-- Equality is conversion-closed and relates genuinely different positions.
Unrestricted expansion would force two distinct variables to be equal. -/
private def agree (x : Tup Bool) := Conv.eq (erase (x false)) (erase (x true))

private theorem agreeClosed : Saturated agree :=
  fun j h => Conv.trans (Conv.symm (j false)) (Conv.trans h (j true))

private theorem normalTuple : Logical.TupleCandidate (ι := Bool) Logical.Normal :=
  Logical.tuple (P := fun _ => SN) fun _ => strongCandidate

theorem agreeReducible : Refinement agree (fun x => Logical.Normal x ∧ agree x) :=
  Saturated.refine agreeClosed normalTuple

theorem agreeNeedsGuard :
    ¬ Logical.TupleCandidate (fun x => Logical.Normal x ∧ agree x) := by
  intro c
  let x : Tup Bool := fun b => .var (if b then 1 else 0)
  have h := (Saturated.candidate_iff agreeClosed normalTuple).mp c x (fun _ => rfl)
    (fun _ ⟨_,r,_⟩ => nomatch r)
  have bad : (0 : Nat) = 1 :=
    (Conv.Free.ofVar (n := 0) (k := 1) (xs := []) (ys := []) (by simpa [agree,x,erase,Yuta.Term.apps] using h)).1
  contradiction

theorem strongNotSaturated : ¬ Saturated (ι := Unit) Logical.Normal := by
  intro h
  have j : Same (ι := Unit) (fun _ => .univ 0) (fun _ => Discarded.drop) :=
    Same.of fun _ => ⟨_,.refl,Discarded.hasNormal.star⟩
  exact Discarded.neverHalts (h j (fun _ => .intro _ fun _ r => nomatch r) ()).halts

private def liftFiber (R : Expr → Pred → Prop) : Reading Unit :=
  fun x Q => R (x ()) (fun y => Q fun _ => y)

theorem arrowUnit (P : Pred) (R : Expr → Pred → Prop) (f : Tup Unit) :
    Yuta.Admission.Many.Arrow (fun x => P (x ())) (liftFiber R) f ↔ Yuta.Metatheory.Arrow P R (f ()) :=
  ⟨fun h x p Q r => h (fun _ => x) p (fun y => Q (y ())) r,
   fun h x p Q r => h (x ()) p (fun y => Q fun _ => y) r⟩

theorem pairUnit (T : Expr) (P : Pred) (R : Expr → Pred → Prop) (t : Tup Unit) :
    PackedAt (fun _ => T) (fun x => P (x ())) (liftFiber R) t ↔ Yuta.Metatheory.Both T P R (t ()) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n (),fun s x y r => ?_⟩
    obtain ⟨j,p,q⟩ := h (fun _ => s) (fun _ => x) (fun _ => y) (fun _ => r)
    exact ⟨j (),p,fun Q m => q (fun z => Q (z ())) m⟩
  · rintro ⟨n,h⟩
    refine ⟨fun _ => n,fun s x y r => ?_⟩
    obtain ⟨j,p,q⟩ := h (s ()) (x ()) (y ()) (r ())
    exact ⟨fun _ => j,p,fun Q m => q (fun z => Q fun _ => z) m⟩

/-- An open variable passes every test on reachable pairs, but cannot
supply a first component in the empty relation. -/
theorem neutralPair (T : Tup Unit) (R : Reading Unit) :
    PackedAt T (fun _ => False) R (fun _ => .var 0) ∧
    ¬ Yuta.Admission.Many.Both (fun _ => False) R (fun _ => .var 0) := by
  constructor
  · exact PackedAt.candidate.expand (fun _ => rfl) fun _ ⟨_,r,_⟩ => nomatch r
  · rintro ⟨_,_,_,_,h,_⟩; exact h

example : Logical.TupleCandidate (Yuta.Admission.Many.Arrow (ι := Bool) Logical.Normal
    (fun _ Q => Q = Logical.Normal)) :=
  Yuta.Admission.Many.Arrow.candidate [false,true] (by intro i; cases i <;> simp)
    normalTuple (fun _ _ => ⟨_,rfl⟩) (fun _ _ e => e.symm ▸ normalTuple) (fun _ a b => a.trans b.symm)

/-- Even a single beta step per coordinate allows infinite interleaving. -/
private def redex : Expr := .app (.lam .many .index (.univ 0) (.univ 0)) (.univ 0)
private def line (n i : Nat) : Expr := if i < n then .univ 0 else redex

theorem infiniteInterleaving : Logical.Normal (line 0) ∧ ¬ Acc (fun y x => Logical.Step x y) (line 0) := by
  have beta : Red redex (.univ 0) := by
    simpa [redex,Yuta.Term.subst,mapVars] using (Red.beta (k := .many) (b := .index) (a := .univ 0)
      (t := .univ 0) (x := .univ 0))
  have next (n : Nat) : Logical.Step (line n) (line (n+1)) := by
    refine ⟨n,by simpa [line] using beta,fun j ne => ?_⟩
    simp only [line,show j < n + 1 ↔ j < n by omega]
  constructor
  · intro i
    simp only [line,Nat.not_lt_zero,ite_false,redex]
    refine .intro _ fun u r => ?_
    cases r with
    | beta => simp only [Yuta.Term.subst,mapVars]; exact .intro _ fun _ r => nomatch r
    | appL r => cases r <;> rename_i r <;> cases r
    | appR r => cases r
  · intro h
    generalize e : line 0 = t at h
    have bad : ∀ n, line n = t → False := by
      clear e
      induction h with
      | intro t _ ih => rintro n rfl; exact ih _ (next n) (n+1) rfl
    exact bad 0 e

#print axioms agreeNeedsGuard
#print axioms strongNotSaturated

#print axioms singleMeans
#print axioms two
#print axioms productRejectsDiscarded

#print axioms unary
#print axioms discarded
end Tests.Interpretation
