import research.RepeatedDemand
import research.ResourceOrigin.ClosureBalance

/-! # Serial execution and independent resource allocation

'parallel' adds stocks reserved for independent clients. It is not a
scheduler. Pooling at a phase boundary allows the clients to exchange
stock. We characterize exactly when this makes a difference.
-/
namespace Yuta.ResourceBalance
open Research.Ownership Research.Ownership.Observation

namespace Flow
def parallel (u v : Flow) : Flow := ⟨u.need + v.need, u.give + v.give⟩
def empty : Flow := ⟨0,0⟩

theorem parallel_comm (u v : Flow) : parallel u v = parallel v u := by
  simp [parallel,Nat.add_comm]
theorem parallel_assoc (u v w : Flow) :
    parallel (parallel u v) w = parallel u (parallel v w) := by
  simp [parallel,Nat.add_assoc]

/-- A parallel payment is precisely a split into two independent payments. -/
theorem split (u v : Flow) (x y : Nat) :
    (parallel u v).rel x y ↔ ∃ a b c d, x = a+b ∧ y = c+d ∧ u.rel a c ∧ v.rel b d := by
  simp only [parallel,rel]
  constructor
  · intro h
    exact ⟨u.need,x-u.need,u.give,y-u.give,by omega⟩
  · rintro ⟨a,b,c,d,h⟩; omega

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

theorem independent (u v : Flow) (h : u = empty ∨ v = empty) :
    u.seq v = parallel u v := by
  rcases h with rfl|rfl <;> simp [empty,seq,parallel]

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

/-- At every address and port reserve disjoint initial/final balances.
This is a condition on summaries. It does not assert equality of payloads. -/
def Apart (xs ys : List Cmd) :=
  ∀ p k, summary p k xs = Flow.empty ∨ summary p k ys = Flow.empty

theorem apartSummary {xs ys : List Cmd} (h : Apart xs ys) (p k) :
    summary p k (xs ++ ys) = Flow.parallel (summary p k xs) (summary p k ys) := by
  rw [summary_append]; exact Flow.independent _ _ (h p k)

theorem apartSafe {xs ys : List Cmd} {s : State} {f : Rights}
    (v : Valid s.h s.a f) (h : Apart xs ys) :
    safe s (xs ++ ys) ↔ safe s xs ∧ safe s ys := by
  simp only [safety v,apartSummary h,Flow.parallel]
  constructor
  · intro g; exact ⟨fun p k => Nat.le_trans (Nat.le_add_right ..) (g p k),
                     fun p k => Nat.le_trans (Nat.le_add_left ..) (g p k)⟩
  · rintro ⟨a,b⟩ p k
    rcases h p k with e|e
    · simpa [e,Flow.empty] using b p k
    · simpa [e,Flow.empty] using a p k
#print axioms apartSummary
#print axioms apartSafe
end Yuta.ResourceBalance

namespace Yuta.Composition
open Yuta.Decision.Total
open YutaUsage Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission Yuta.ClosureBalance
variable {g : Ctx} {u v : Uses}

theorem full (g : Ctx) : Budget g (endpoint Grant.weight g) := by
  intro i b e
  simp only [endpoint,e,Option.map_some,Option.getD_some]
  exact fun c => ⟨bounds _ _,Nat.le_refl _⟩

/-- Saturation separates the repeated capture from its completion. -/
theorem twoWithRest : Reusable g u ↔ ∃ v, Budget g (plus (plus u u) v) := by
  simp only [plusAssoc, ← Repeat.twice_eq, Repeat.saturated_bill]
  exact ⟨fun h => ⟨_,h,full g⟩, fun ⟨_,h,_⟩ => h⟩

/-- No assumption that the open subterm itself discharges the frame. -/
theorem preserving : Reusable g u ↔ ∀ v, Budget g v → Budget g (plus u v) := by
  refine ⟨fun h v a i b e => fitsAdd (a i b e) (h i b e), fun h => ?_⟩
  exact twoWithRest.mpr ⟨_,by rw [plusAssoc]; exact h _ (h _ (full g))⟩

theorem twice (h : Budget g u) : Reusable g u ↔ Budget g (plus u u) := by
  refine ⟨fun r => preserving.mp r _ h, fun ok => ?_⟩
  exact twoWithRest.mpr ⟨Yuta.Metatheory.zero,by simpa using ok⟩

/-- Combining two environments cannot cancel a nonrepeatable demand. -/
theorem combine : Reusable g (plus u v) ↔ Reusable g u ∧ Reusable g v := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := twoWithRest.mp h
    rw [plusAssoc u v, ← plusAssoc v u, plusComm v u, plusAssoc u v,
        ← plusAssoc u u] at hw
    exact ⟨twoWithRest.mpr ⟨plus (plus v v) w,by rwa [← plusAssoc]⟩,
           twoWithRest.mpr ⟨plus (plus u u) w,by rwa [← plusAssoc, plusComm (plus v v)]⟩⟩
  · exact fun h => h.1.add h.2

theorem temporalSpatial :
    (∀ n, Funded g u n) ↔ ∃ v, Budget g (plus (plus u u) v) :=
  unlimited.symm.trans twoWithRest

/-- The first client pays the initial bill. Zero calls are excluded
because the frame may contain linear obligations. -/
theorem schedule (h : Budget g u) (n : Nat) :
    Funded g u (n+1) ↔ Budget g (Repeat.copies u u n) := by
  cases n with
  | zero => exact iff_of_true (single h) h
  | succ n =>
    rw [funded_iff (by omega)]
    refine ⟨fun r => Repeat.all_copies.mp (Repeat.saturated_bill.mpr ⟨r,h⟩) _, fun ok => ?_⟩
    cases n with
    | zero => exact (twice h).mpr ok
    | succ n => exact twoWithRest.mpr ⟨Repeat.copies u u n,by rw [plusAssoc]; exact ok⟩

/-- A nonzero linear obligation may be discharged by the surrounding
term. Omitting the completion would reject a reusable open capture. -/
theorem openGap :
    let frame : Ctx := [⟨.linear,.univ 0⟩]
    Reusable frame Yuta.Metatheory.zero ∧
    ¬ Budget frame (plus Yuta.Metatheory.zero Yuta.Metatheory.zero) := by
  refine ⟨fun _ _ _ => Rig.az _,?_⟩
  intro h
  exact (by decide : ¬ Fits .linear (0+0)) (h 0 ⟨.linear,.univ 0⟩ rfl)

/-- One syntactic rule for both call modes. The argument's own usage
stays inside the first-call premise. Only the outer bill is repeated. -/
def reserve (k : Calls) (u : Uses) : Uses :=
  match k with
  | .once => u
  | .many => plus u u

variable {D : Fams} {S : Scope} {b : Grant} {a e t : Expr}

theorem uniform (k : Calls) :
    TermOK D S (.lam k b a e) (.pi k b a t) u ↔
    TermOK D S (.lam .once b a e) (.pi .once b a t) u ∧ Budget S.frame (reserve k u) := by
  cases k with
  | once => exact ⟨fun h => ⟨h,h.2.2⟩,And.left⟩
  | many =>
    rw [promote,funded_iff (by decide)]
    exact ⟨fun h => ⟨h.1,(twice h.1.2.2).mp h.2⟩,fun h => ⟨h.1,(twice h.1.2.2).mpr h.2⟩⟩


/-- Greatest available annotation, conditional on a successful first call.
The existing sparse decision procedure needs no doubled bill at runtime. -/
def strongest (g : Ctx) (s : Sparse) : Calls :=
  letI := reusableR g s
  if Reusable g s.den then .many else .once

theorem strongest_many (g : Ctx) (s : Sparse) :
    strongest g s = .many ↔ Reusable g s.den := by
  unfold strongest
  split <;> simp_all

/-- Among first-call-valid bills, the strongest annotation identifies
exactly the equivalence classes observed by every invocation count. -/
theorem complete {g' : Ctx} {s t : Sparse} (hs : Budget g s.den) (ht : Budget g' t.den) :
    strongest g s = strongest g' t ↔ ∀ n, (Funded g s.den n ↔ Funded g' t.den n) := by
  have eq (j k : Calls) : j = k ↔ (j = .many ↔ k = .many) := by
    cases j <;> cases k <;> decide
  rw [eq,strongest_many,strongest_many]
  constructor
  · intro h n
    match n with
    | 0 => simp [Funded,amount]
    | 1 => exact iff_of_true (single hs) (single ht)
    | n+2 => rwa [funded_iff (by omega),funded_iff (by omega)]
  · intro h
    simpa only [funded_iff (n := 2) (by decide)] using h 2

theorem merged (g : Ctx) (s t : Sparse) :
    strongest g (s.add t) = .many ↔ strongest g s = .many ∧ strongest g t = .many := by
  simp only [strongest_many,Sparse.denAdd,combine]

theorem inferCalls {s : Sparse}
    (one : TermOK D S (.lam .once b a e) (.pi .once b a t) s.den) (k : Calls) :
    TermOK D S (.lam k b a e) (.pi k b a t) s.den ↔
    k = .once ∨ k = strongest S.frame s := by
  cases k with
  | once => exact iff_of_true one (Or.inl rfl)
  | many =>
    rw [promote,funded_iff (by decide),and_iff_right one]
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
  cases k with
  | once => exact ⟨_,pay .linear (by decide),by decide⟩
  | many => exact ⟨_,pay .reuse (by decide),by decide⟩

theorem client (d : Sig) (g : Ctx) (k : Calls) :
    Asks d g ⟨.reuse,.pi k b a t⟩ ↔ k = .many := by
  simp only [Asks,piCopy]
  exact ⟨fun h => h (by decide),fun h _ => h⟩

/-- The same capture and body admit two distinct public contracts. -/
theorem ambiguity :
    (∀ k, Examples.returnsOuter .reuse k) ∧
    ¬ Join (.pi .once .index (.univ 1) (.univ 1))
           (.pi .many .index (.univ 1) (.univ 1)) := by
  constructor
  · intro k
    cases k with
    | once => exact Examples.oneCall .reuse (by decide)
    | many => exact (Examples.classification .reuse (by decide)).mpr rfl
  · exact fun h => Calls.noConfusion (Join.pi h).1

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
