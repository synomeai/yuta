import Yuta.Kernel_RepeatedDemand
import Yuta.Ownership_ResourceOrigin_ClosureBalance

/-! # Serial execution and independent resource allocation

'parallel' adds stocks reserved for independent clients. It is not a
scheduler. Pooling at a phase boundary allows the clients to exchange
stock. We characterize exactly when this makes a difference.
-/
namespace Yuta.ResourceBalance
open Research.Ownership Research.Ownership.Observation

namespace Flow
/-- First phase u,v and second phase w,z. The two deficits must not
have opposite strict signs for interchange without cross-funding. -/
theorem interchange (u v w z : Flow) :
    (parallel u v).seq (parallel w z) = parallel (u.seq w) (v.seq z) ↔
    (u.give ≤ w.need ∧ v.give ≤ z.need) ∨ (w.need ≤ u.give ∧ z.need ≤ v.give) := by
  simp only [parallel,seq,mk.injEq]; omega

theorem pooling (u v w z : Flow) (x y : Nat)
    (h : (parallel (u.seq w) (v.seq z)).rel x y) :
    ((parallel u v).seq (parallel w z)).rel x y := by
  simp only [parallel,seq,rel] at *; omega

theorem strict :
    let a : Flow := ⟨0,1⟩
    let b : Flow := ⟨1,0⟩
    ((parallel a empty).seq (parallel empty b)).rel 0 0 ∧
    ¬(parallel (a.seq empty) (empty.seq b)).rel 0 0 := by
  simp [parallel,empty,seq,rel]

/-- Universal contraction under sequential reuse is strictly weaker
than contraction under simultaneous reservation. -/
theorem parallel_idem (u : Flow) : parallel u u = u ↔ u = empty := by
  cases u; simp only [parallel,empty,mk.injEq]; omega

/-- Serial composition agrees with parallel reservation precisely
when the second phase cannot use a return from the first. -/
theorem independent (u v : Flow) :
    u.seq v = parallel u v ↔ u.give = 0 ∨ v.need = 0 := by
  constructor
  · intro h
    have e := Nat.add_left_cancel (show u.need + (v.need - u.give) = u.need + v.need
      from congrArg Flow.need h)
    rcases Nat.eq_zero_or_pos u.give with a|a
    · exact .inl a
    rcases Nat.eq_zero_or_pos v.need with b|b
    · exact .inr b
    exact absurd e (Nat.ne_of_lt (Nat.sub_lt b a))
  · rintro (h|h) <;> simp [seq,parallel,h,Nat.add_comm]

theorem distinctOperations :
    ∃ u : Flow, u.seq u = u ∧ parallel u u ≠ u := by
  exact ⟨⟨1,1⟩,rfl,by decide⟩
#print axioms parallel_comm
#print axioms parallel_assoc
#print axioms split
#print axioms interchange
#print axioms pooling
#print axioms strict
#print axioms parallel_idem
#print axioms independent
#print axioms distinctOperations
end Flow

theorem apartSummary (xs ys : List Cmd) (p k) :
    summary p k (xs ++ ys) = Flow.parallel (summary p k xs) (summary p k ys) ↔
    (summary p k xs).give = 0 ∨ (summary p k ys).need = 0 := by
  rw [summary_append,Flow.independent]

/-- Independent safety checks also work for shared ports if the first
phase restores the balance needed by the second. -/
theorem apartSafe {xs ys : List Cmd} {s : State} {f : Rights}
    (v : Valid s.h s.a f)
    (h : ∀ p k, (summary p k xs).need = (summary p k xs).give ∨ (summary p k ys).need = 0) :
    safe s (xs ++ ys) ↔ safe s xs ∧ safe s ys := by
  simp only [safety v,summary_append,Flow.seq,← forall_and]
  refine forall_congr' fun p => forall_congr' fun k => ?_
  have := h p k
  omega
#print axioms apartSummary
#print axioms apartSafe
end Yuta.ResourceBalance

namespace Yuta.Composition
open Yuta.Decision.Total
open YutaUsage Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission Yuta.ClosureBalance
variable {g : Ctx} {u v : Uses}

theorem full (g : Ctx) : Budget g (ceiling g) :=
  Budget.iff_fin.mpr (budget_iff_within.mpr (Usage.self _))

/-- Saturation separates the repeated capture from its completion. -/
theorem twoWithRest : Reusable g u ↔ ∃ v, Budget g (plus (plus u u) v) := by
  simp only [plusAssoc, ← Usage.twice_eq, Usage.saturated_bill]
  exact ⟨fun h => ⟨_,h,full g⟩, fun ⟨_,h,_⟩ => h⟩

/-- No assumption that the open subterm itself discharges the frame. -/
theorem preserving : Reusable g u ↔ ∀ v, Budget g v → Budget g (plus u v) := by
  refine ⟨fun h v a i b e => fitsAdd (a i b e) (h i b e), fun h => ?_⟩
  exact twoWithRest.mpr ⟨_,by rw [plusAssoc]; exact h _ (h _ (full g))⟩

theorem twice (h : Budget g u) : Reusable g u ↔ Budget g (plus u u) := by
  simpa [Repeat.copies,h] using
    (Repeat.extra (g := g) (x := u) (r := Yuta.Metatheory.zero) 1).symm

/-- Combining two environments cannot cancel a nonrepeatable demand. -/
theorem combine : Reusable g (plus u v) ↔ Reusable g u ∧ Reusable g v := by
  refine ⟨fun h => ?_,fun h => h.1.add h.2⟩
  rw [Reusable.iff_channels] at h
  constructor
  · exact Reusable.iff_channels.mpr fun i b e c used => h i b e c (Q.nonzero (Q.le_add _ _) used)
  · rw [plusComm] at h
    exact Reusable.iff_channels.mpr fun i b e c used => h i b e c (Q.nonzero (Q.le_add _ _) used)

theorem temporalSpatial :
    (∀ n, Funded g u n) ↔ ∃ v, Budget g (plus (plus u u) v) :=
  unlimited.symm.trans twoWithRest

/-- The surrounding program can discharge linear obligations left
open by the first call. Only the capture demand is repeated. -/
theorem schedule (h : Budget g (plus u v)) (n : Nat) :
    Funded g u (n+1) ↔ Budget g (Repeat.copies u v (n+1)) := by
  have first : Funded g u 1 :=
    single_iff.mpr fun i b e c => Nat.le_trans (Q.le_add _ ((v i).get c)) (h i b e c).2
  rw [funded_after first,Repeat.extra,and_iff_left h,show n+1 ≤ 1 ↔ n = 0 by omega]

/-- A nonzero linear obligation may be discharged by the surrounding
term. Omitting the completion would reject a reusable open capture. -/
theorem openGap :
    let frame : Ctx := [⟨.linear,.univ 0⟩]
    Reusable frame Yuta.Metatheory.zero ∧
    ¬ Budget frame (plus Yuta.Metatheory.zero Yuta.Metatheory.zero) := by
  refine ⟨fun _ _ _ => Rig.az _,?_⟩
  intro h
  exact (by decide : ¬ Fits .linear (0+0)) (h 0 ⟨.linear,.univ 0⟩ rfl)

variable {D : Fams} {S : Scope} {b : Grant} {a e t : Expr}

/-- One call is the zero-extra-call instance. For any positive number
of additional calls, saturation gives exactly the many-call contract. -/
theorem uniform (n : Nat) :
    let k : Calls := if n = 0 then .once else .many
    TermOK D S (.lam k b a e) (.pi k b a t) u ↔
    TermOK D S (.lam .once b a e) (.pi .once b a t) u ∧ Budget S.frame (Repeat.copies u Yuta.Metatheory.zero (n+1)) := by
  have bill (one : TermOK D S (.lam .once b a e) (.pi .once b a t) u) :
      Budget S.frame (plus u Yuta.Metatheory.zero) := by simpa using one.2.2
  cases n with
  | zero => exact ⟨fun h => ⟨h,bill h⟩,And.left⟩
  | succ n =>
    simp only [Nat.succ_ne_zero,ite_false,promote,funded_iff (n := 2) (by decide)]
    exact and_congr_right fun one => by
      rw [← schedule (bill one),funded_iff (by omega)]

/-- Greatest available annotation, conditional on a successful first call.
The existing sparse decision procedure needs no doubled bill at runtime. -/
def strongest (g : Ctx) (s : Sparse) : Calls :=
  letI := reusableR g s
  if Reusable g s.den then .many else .once

theorem strongest_many (g : Ctx) (s : Sparse) :
    strongest g s = .many ↔ Reusable g s.den := by
  unfold strongest
  split <;> simp_all

/-- The first two calls determine every funding test, even for bills
that fail on the first call. -/
theorem complete {g' : Ctx} {s t : Sparse} :
    ((Funded g s.den 1 ↔ Funded g' t.den 1) ∧ strongest g s = strongest g' t) ↔
    ∀ n, (Funded g s.den n ↔ Funded g' t.den n) := by
  have eq (j k : Calls) : j = k ↔ (j = .many ↔ k = .many) := by
    rcases j.eq_once_or_many with rfl | rfl <;> rcases k.eq_once_or_many with rfl | rfl <;> decide
  rw [eq,strongest_many,strongest_many]
  constructor
  · rintro ⟨first,again⟩ (_|_|n)
    · simp [Funded,amount]
    · exact first
    · rwa [funded_iff (by omega),funded_iff (by omega)]
  · exact fun h => ⟨h 1,by simpa only [funded_iff (n := 2) (by decide)] using h 2⟩

theorem merged (g : Ctx) (s t : Sparse) :
    strongest g (s.add t) = .many ↔ strongest g s = .many ∧ strongest g t = .many := by
  simp only [strongest_many,Sparse.denAdd,combine]

theorem inferCalls {s : Sparse}
    (one : TermOK D S (.lam .once b a e) (.pi .once b a t) s.den) (k : Calls) :
    TermOK D S (.lam k b a e) (.pi k b a t) s.den ↔
    k = .once ∨ k = strongest S.frame s := by
  rcases k.eq_once_or_many with rfl | rfl
  · exact iff_of_true one (Or.inl rfl)
  · rw [promote,funded_iff (by decide),and_iff_right one]
    simp [← strongest_many,eq_comm]

theorem attained (k : Calls) :
    ∃ g : Ctx, Budget g (Sparse.one 0).den ∧ strongest g (Sparse.one 0) = k := by
  have pay (m : Grant) (h : Fits m 1) :
      Budget [⟨m,.univ 0⟩] (Sparse.one 0).den := by
    rw [Sparse.denOne]
    intro i b e
    cases i with
    | zero => simp at e; subst b; exact h
    | succ i => simp at e
  rcases k.eq_once_or_many with rfl | rfl
  · exact ⟨_,pay .linear (by decide),by decide⟩
  · exact ⟨_,pay .reuse (by decide),by decide⟩

theorem client (d : Sig) (g : Ctx) (k : Calls) :
    Asks d g ⟨.reuse,.pi k b a t⟩ ↔ k = .many := by
  simp only [Asks,Copyable.pi_iff]
  exact ⟨fun h => h (by decide),fun h _ => h⟩

/-- The same capture and body admit two distinct public contracts. -/
theorem ambiguity :
    (∀ k, Examples.returnsOuter .reuse k) ∧
    ¬ Join (.pi .once .index (.univ 1) (.univ 1))
           (.pi .many .index (.univ 1) (.univ 1)) := by
  constructor
  · intro k
    rcases k.eq_once_or_many with rfl | rfl
    · exact Examples.oneCall .reuse (by decide)
    · exact (Examples.classification .reuse (by decide)).mpr rfl
  · exact fun h => (by decide : (Calls.once : Calls) ≠ .many) (Join.pi h).1

#print axioms full
#print axioms preserving
#print axioms twoWithRest
#print axioms twice
#print axioms combine
#print axioms temporalSpatial
#print axioms schedule
#print axioms openGap
#print axioms uniform
#print axioms strongest_many
#print axioms complete
#print axioms merged
#print axioms inferCalls
#print axioms attained
#print axioms client
#print axioms ambiguity
end Yuta.Composition
