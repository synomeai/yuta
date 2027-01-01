import Yuta.Kernel_UsageMatrix
import Yuta.Kernel_CompositionOrigin_Capture
import Yuta.Kernel_CompositionOrigin_Incidence

/-! How many coordinates of a demand must be observed together?
The arity bound is for natural contributions (including weighted demands).
The unit-budget result uses the kernel's actual two-channel substitution. -/
namespace YutaUsage.Correlation

variable {I : Type} {k m n : Nat}

private theorem sum_mono (f : I → Nat) {s t : List I} (h : s.Sublist t) :
    (s.map f).sum ≤ (t.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Any overflow has a sublist witness of length at most k+1.
For distinct slots (e.g. finRange), the witness also has distinct slots. -/
theorem local_budget (f : I → Nat) (slots : List I) (k : Nat) :
    (slots.map f).sum ≤ k ↔
    ∀ s : List I, s.Sublist slots → s.length ≤ k + 1 → (s.map f).sum ≤ k := by
  refine ⟨fun h _ sub _ => Nat.le_trans (sum_mono f sub) h, ?_⟩
  induction slots generalizing k with
  | nil => simp
  | cons i t ih =>
    intro h
    have hi := h [i] (.cons_cons i (List.nil_sublist t)) (by simp)
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero] at hi ⊢
    by_cases z : f i = 0
    · rw [z, Nat.zero_add]
      exact ih k fun s sub => h s (.cons i sub)
    · have tail := ih (k - f i) fun s sub len => by
        have hs := h (i :: s) (.cons_cons i sub) (by simp only [List.length_cons]; omega)
        simp only [List.map_cons, List.sum_cons] at hs
        omega
      omega

/-- At k+1 slots, the all-ones vector violates the budget but every
projection onto at most k slots also occurs among safe binary vectors.
Thus even all such projections together cannot distinguish the safe family
from the family obtained by adjoining the all-ones vector. -/
theorem sharp (k : Nat) :
    let slots := List.finRange (k + 1)
    k < (slots.map (fun _ => 1)).sum ∧
    ∀ s : List (Fin (k + 1)), s.length ≤ k →
      ∃ v : Fin (k + 1) → Nat, (∀ i, v i ≤ 1) ∧
        (slots.map v).sum ≤ k ∧ ∀ i ∈ s, v i = 1 := by
  intro slots
  refine ⟨by simp [slots, List.map_const', List.sum_replicate_nat], ?_⟩
  intro s len
  let v := fun i => if i ∈ s then 1 else 0
  refine ⟨v, fun i => by unfold v; split <;> decide, ?_, fun i h => by simp [v, h]⟩
  have eq (t : List (Fin (k + 1))) :
      (t.map v).sum = (t.filter (· ∈ s)).length := by
    induction t with
    | nil => rfl
    | cons i t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases h : i ∈ s <;> simp [h, v, Nat.add_comm]
  rw [eq]
  exact Nat.le_trans (List.Nodup.length_le_of_subset (l₂ := s) ((List.nodup_finRange _).filter _)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)) len

/-- If each small projection of x is possible in S, every additive
budget check valid throughout S holds at x. Witnesses may depend on s. -/
theorem projections {X : Type} (S : (I → X) → Prop) (x : I → X)
    (matchOn : ∀ s : List I, s.Nodup → s.length ≤ k + 1 →
      ∃ y, S y ∧ ∀ i ∈ s, x i = y i)
    (slots : List I) (distinct : slots.Nodup) (charge : I → X → Nat)
    (safe : ∀ y, S y → (slots.map fun i => charge i (y i)).sum ≤ k) :
    (slots.map fun i => charge i (x i)).sum ≤ k := by
  apply (local_budget _ _ _).mpr
  intro s sub len
  obtain ⟨y, hy, same⟩ := matchOn s (sub.nodup distinct) len
  rw [List.map_congr_left (g := fun i => charge i (y i)) (fun i h => congrArg (charge i) (same i h))]
  exact (local_budget _ _ _).mp (safe y hy) s sub len

open CompositionOrigin.Incidence

/-- A test is one output row of a substitution, observed in either channel. -/
def test (v : Demand n) (t : Vec D n × Fin 2) :=
  rank ((total fun i => t.1 i * v i).get t.2) ≤ 1

private theorem scalar (a b : Q) (r : Nat) :
    min 2 (rank (a * b) + min 2 r) = min 2 (rank a * rank b + r) := by
  rw [rank_mul]
  omega

private theorem row_rank (v : Demand n) (a : Vec D n) (c : Fin 2) :
    rank ((total fun i => a i * v i).get c) =
    min 2 (((List.finRange n).map fun i =>
      rank ((a i).get c) * rank ((v i).get c)).sum) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    change rank ((a 0).get c * (v 0).get c +
      (total fun i : Fin n => a i.succ * v i.succ).get c) = _
    rw [rank_add, ih (fun i => v i.succ) (fun i => a i.succ)]
    exact scalar _ _ _

/-- Saturation at two preserves exactly the unit-budget test. -/
theorem linear (v : Demand n) (a : Vec D n) (c : Fin 2) :
    test v (a,c) ↔ ((List.finRange n).map fun i =>
      rank ((a i).get c) * rank ((v i).get c)).sum ≤ 1 := by
  change rank ((total fun i => a i * v i).get c) ≤ 1 ↔ _
  rw [row_rank]
  omega

private theorem unit_iff (w : Fin n → Nat) :
    ((List.finRange n).map w).sum ≤ 1 ↔
    (∀ i, w i ≤ 1) ∧ (∀ i j, [i,j].Sublist (List.finRange n) → w i + w j ≤ 1) := by
  rw [local_budget]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h [i] (List.singleton_sublist.mpr (List.mem_finRange i)) (by simp),
      fun i j p => by simpa using h [i,j] p (by simp)⟩
  · rintro ⟨one,two⟩ (_ | ⟨i, _ | ⟨j, _ | ⟨l, tail⟩⟩⟩) sub len
    · simp
    · simpa using one i
    · simpa using two i j sub
    · simp at len

private theorem pair_test (v : Demand n) (c : Fin 2) (i j : Fin n) :
    test v ((fun l => basis i l + basis j l), c) ↔
      rank ((v i).get c) + rank ((v j).get c) ≤ 1 := by
  have e : total (fun l => (basis i l + basis j l) * v l) = v i + v j := by
    simp only [Rig.mc _ (v _), Rig.dist, totalPlus]
    simp only [Rig.mc (v _), select]
  change rank ((total (fun l => (basis i l + basis j l) * v l)).get c) ≤ 1 ↔ _
  rw [e]
  change rank ((v i).get c + (v j).get c) ≤ 1 ↔ _
  rw [rank_add]
  omega

/-- One graph per channel. A loop forces zero. An edge between distinct
slots excludes simultaneous use and bounds both endpoints by one.
The separate unary test allows isolated vertices with upper bound one. -/
theorem graph (S : Demand n → Prop) (v : Demand n) :
    cl test S v ↔
    ∀ c : Fin 2,
      (∀ i, (∀ u, S u → rank ((u i).get c) ≤ 1) → rank ((v i).get c) ≤ 1) ∧
      (∀ i j, (∀ u, S u → rank ((u i).get c) + rank ((u j).get c) ≤ 1) →
        rank ((v i).get c) + rank ((v j).get c) ≤ 1) := by
  constructor
  · intro h c
    constructor
    · intro i p
      have single (u : Demand n) : test u (basis i,c) ↔ rank ((u i).get c) ≤ 1 := by
        unfold test
        simp only [select]
      exact (single v).mp (h (basis i,c) fun u hu => (single u).mpr (p u hu))
    · exact fun i j p => (pair_test v c i j).mp
        (h _ fun u hu => (pair_test u c i j).mpr (p u hu))
  · rintro h ⟨a,c⟩ safe
    let w := fun i => rank ((a i).get c)
    let x := fun (u : Demand n) i => rank ((u i).get c)
    have small (u : Demand n) (hu : S u) :=
      (unit_iff (fun i => w i * x u i)).mp ((linear u a c).mp (safe u hu))
    have one (i) : w i * x v i ≤ 1 := by
      match e : w i with
      | 0 => simp
      | 1 =>
        rw [Nat.one_mul]
        apply (h c).1
        intro u hu
        simpa [e, x] using (small u hu).1 i
      | r+2 =>
        have z := (h c).2 i i fun u hu => by
          have b := (small u hu).1 i
          rw [e, Nat.succ_mul, Nat.succ_mul] at b
          change x u i + x u i ≤ 1
          omega
        change x v i + x v i ≤ 1 at z
        rw [show x v i = 0 by omega, Nat.mul_zero]
        decide
    apply (linear v a c).mpr
    apply (unit_iff (fun i => w i * x v i)).mpr
    refine ⟨one, ?_⟩
    intro i j sub
    by_cases wi : w i = 0
    · simpa [wi] using one j
    by_cases wj : w j = 0
    · simpa [wj] using one i
    have pair := (h c).2 i j fun u hu => Nat.le_trans
      (Nat.add_le_add (Nat.le_mul_of_pos_left (x u i) (Nat.pos_of_ne_zero wi))
        (Nat.le_mul_of_pos_left (x u j) (Nat.pos_of_ne_zero wj))) ((small u hu).2 i j sub)
    change x v i + x v j ≤ 1 at pair
    rcases (show x v i = 0 ∨ x v j = 0 by omega) with z | z
    · simpa [z] using one j
    · simpa [z] using one i

/-- Every post-substitution test pulls back to a single row. -/
theorem pull (M : Mat D m n) : Pulls test test (act M) := by
  rintro ⟨a,c⟩
  let A : Mat D 1 m := fun _ => a
  refine ⟨(mul A M 0,c), fun v => ?_⟩
  change rank ((act (mul A M) v 0).get c) ≤ 1 ↔ rank ((act A (act M v) 0).get c) ≤ 1
  rw [YutaUsage.compose]

/-- Closing the input before substitution cannot introduce any failure
of a closed output contract. -/
theorem substitute (M : Mat D m n) (S : Demand n → Prop)
    (P : Demand m → Prop) (hp : Closed test P) :
    (∀ v, S v → P (act M v)) ↔ ∀ v, cl test S v → P (act M v) := by
  refine ⟨fun safe v h => pullsContinuous _ _ (pull M) P hp v ?_,
    fun safe v hv => safe v (unit _ hv)⟩
  exact fun t req => h t fun u hu => req u (safe u hu)

/-- Universal property of the contract language. Its only generators
are unary checks at one output. Allow arbitrary conjunctions (including
the empty one) and substitution along usage matrices. -/
theorem generated (P : Demand n → Prop) :
    Closed test P ↔
    ∀ F : (r : Nat) → (Demand r → Prop) → Prop,
      (∀ c : Fin 2, F 1 (fun u => rank ((u 0).get c) ≤ 1)) →
      (∀ {r s} (M : Mat D r s) (Q : Demand r → Prop),
        F r Q → F s (fun v => Q (act M v))) →
      (∀ {r} (J : Type) (Q : J → Demand r → Prop),
        (∀ j, F r (Q j)) → F r (fun v => ∀ j, Q j v)) →
      F n P := by
  constructor
  · intro hp F single subst meet
    obtain ⟨K, rep⟩ := (intersections test P).mp hp
    have eq : P = fun v => ∀ t : Subtype K, test v t.val := by
      funext v
      exact propext ((rep v).trans ⟨fun h t => h _ t.property, fun h t ht => h ⟨t,ht⟩⟩)
    rw [eq]
    apply meet
    rintro ⟨⟨a,c⟩,_⟩
    exact subst (fun _ : Fin 1 => a) _ (single c)
  · intro h
    apply h (fun _ => Closed test)
    · intro c
      have eq : (fun u : Demand 1 => rank ((u 0).get c) ≤ 1) =
          fun u => test u (basis 0,c) := by
        funext u
        simp only [test, select]
      rw [eq]
      exact column _ _
    · exact fun M => pullsContinuous _ _ (pull M)
    · exact fun J Q closedQ v hv j => closedQ j v fun t req =>
        hv t fun u hu => req u (hu j)

/-- Minimal information: any approximation preserving even the one-output
checks for every substitution is contained in the graph closure.
Conversely, containment suffices for every closed contract at every arity. -/
theorem coarsest (S T : Demand n → Prop) :
    (∀ v, T v → cl test S v) ↔
    ∀ (m : Nat) (M : Mat D m n) (P : Demand m → Prop), Closed test P →
      (∀ u, S u → P (act M u)) → ∀ v, T v → P (act M v) := by
  constructor
  · exact fun h _ M P hp safe v hv => (substitute M S P hp).mp safe v (h v hv)
  · rintro h v hv ⟨a,c⟩ req
    let M : Mat D 1 n := fun _ => a
    have out (u : Demand n) : test (act M u) (basis 0,c) ↔ test u (a,c) := by
      unfold test
      simp only [select]
      rfl
    exact (out v).mp (h 1 M _ (column test (basis 0,c))
      (fun u hu => (out u).mpr (req u hu)) v hv)

open CompositionOrigin.Capture OpenCore

/-- No bound on balances or number of aliases. Counts, not call order,
determine success for Capture's decrement-only workers. -/
theorem run_iff (p : I → Nat) (xs : List I) (h : H) :
    run p xs h ↔ ∀ a, xs.countP (fun i => p i == a) ≤ fuel h a := by
  induction xs generalizing h with
  | nil => simp [run]
  | cons i xs ih =>
    rw [cons, ih]
    simp only [List.countP_cons, beq_iff_eq, dec]
    constructor
    · rintro ⟨pos,tail⟩ a
      specialize tail a
      by_cases e : a = p i
      · subst a; simp at tail ⊢; omega
      · simpa [e, Ne.symm e] using tail
    · intro b
      have pos := b (p i)
      simp at pos
      refine ⟨by omega, fun a => ?_⟩
      by_cases e : a = p i
      · subst a; simp; omega
      · simpa [e, Ne.symm e] using b a

/-- Execute one channel, with each slot's demand scaled by the
corresponding substitution coefficient. Two is the representative of many. -/
def schedule (v a : Demand n) (c : Fin 2) : List (Fin n) :=
  (List.finRange n).flatMap fun i =>
    List.replicate (rank ((a i).get c) * rank ((v i).get c)) i

private theorem count_rank (v a : Demand n) (c : Fin 2) (p : Fin n → Nat) (b : Nat) :
    rank ((total fun i => (if p i = b then a i else 0) * v i).get c) =
      min 2 ((schedule v a c).countP (fun i => p i == b)) := by
  rw [row_rank v (fun i => if p i = b then a i else 0), schedule, List.countP_flatMap]
  apply congrArg (min 2)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.countP_replicate, beq_iff_eq]
  by_cases e : p i = b
  · simp [e]
  · simp only [e, ↓reduceIte]; exact Nat.zero_mul _

private theorem budget_test (a : Demand n) (c : Fin 2) (b : Nat) (hb : b ≤ 1) :
    ∃ t, ∀ v : Demand n, test v t ↔ rank ((total fun i => a i * v i).get c) ≤ b := by
  match b with
  | 0 =>
    refine ⟨(fun i => a i + a i, c), fun v => ?_⟩
    have e : total (fun i => (a i + a i) * v i) =
        total (fun i => a i * v i) + total (fun i => a i * v i) := by
      simp only [Rig.mc _ (v _), Rig.dist, totalPlus]
    let d := total fun i => a i * v i
    unfold test
    rw [e]
    change rank (d.get c + d.get c) ≤ 1 ↔ rank (d.get c) ≤ 0
    rw [rank_add]
    omega
  | 1 => exact ⟨(a,c), fun _ => Iff.rfl⟩
  | _+2 => omega

/-- Exactly the graph closure is indistinguishable from S by universal
success checks on scaled call schedules with arbitrary aliases and
zero or one unit of fuel per address. For necessity, a single shared
cell suffices. This is not a claim about arbitrary heap commands. -/
theorem operational (S : Demand n → Prop) (v : Demand n) :
    cl test S v ↔
    ∀ (a : Demand n) (c : Fin 2) (p : Fin n → Nat) (h : H),
      (∀ b, fuel h b ≤ 1) →
      (∀ u, S u → run p (schedule u a c) h) → run p (schedule v a c) h := by
  constructor
  · intro hv a c p h cap safe
    apply (run_iff ..).mpr
    intro b
    obtain ⟨t, eq⟩ := budget_test (fun i => if p i = b then a i else 0) c _ (cap b)
    have check (u : Demand n) : test u t ↔
        (schedule u a c).countP (fun i => p i == b) ≤ fuel h b := by
      rw [eq, count_rank]
      have := cap b
      omega
    exact (check v).mp (hv t fun u hu => (check u).mpr ((run_iff ..).mp (safe u hu) b))
  · rintro ok ⟨a,c⟩ req
    have shared (u : Demand n) :
        run (fun _ => 0) (schedule u a c) (fun _ => some 1) ↔ test u (a,c) := by
      rw [run_iff, linear]
      constructor
      · intro f
        simpa [fuel, schedule, List.countP_flatMap, Function.comp_def] using f 0
      · intro f b
        by_cases e : 0 = b
        · subst b
          simpa [fuel, schedule, List.countP_flatMap, Function.comp_def] using f
        · rw [List.countP_eq_zero.mpr (fun _ _ => fun h => e (beq_iff_eq.mp h))]
          exact Nat.zero_le _
    exact (shared v).mp (ok a c _ _ (fun _ => Nat.le_refl _)
      (fun u hu => (shared u).mpr (req u hu)))

/-- A logical exclusion survives erasure. -/
theorem erase_edge (v : Demand n) (i j : Fin n) :
    rank ((v i).get 0) + rank ((v j).get 0) ≤ 1 →
    rank ((v i).get 1) + rank ((v j).get 1) ≤ 1 :=
  Nat.le_trans (Nat.add_le_add ((v i).ordered 0 1 (by decide))
    ((v j).ordered 0 1 (by decide)))

/-- Each channel can nevertheless require its own edge, for any pair.
The extra vector agrees with some safe vector on every projection missing
an endpoint, and even on the entire other channel. Only inspecting both
endpoints in channel c can separate it from the family. -/
theorem edge_needed (i j : Fin n) (ne : i ≠ j) (c : Fin 2) :
    ∃ (S : Demand n → Prop) (v : Demand n),
      (∀ keep : Fin n → Prop, ¬ (keep i ∧ keep j) →
        ∃ u, S u ∧ (∀ l, keep l → u l = v l) ∧
          ∀ l d, d ≠ c → (u l).get d = (v l).get d) ∧
      (∀ u, S u → rank ((u i).get c) + rank ((u j).get c) ≤ 1) ∧
      ¬ cl test S v := by
  have levels : ∃ lo hi : D, rank (lo.get c) = 0 ∧ rank (hi.get c) = 1 ∧
      ∀ d, d ≠ c → lo.get d = hi.get d := by
    let ghost := pair 1 0 (by decide)
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · exact ⟨0, ghost, rfl, rfl, fun d h => by rw [show d = 1 by omega]; rfl⟩
    · exact ⟨ghost, 1, rfl, rfl, fun d h => by rw [show d = 0 by omega]; rfl⟩
  obtain ⟨lo,hi,hlo,hhi,same⟩ := levels
  let S := fun u : Demand n => rank ((u i).get c) + rank ((u j).get c) ≤ 1
  refine ⟨S, fun _ => hi, ?_, fun _ => id, ?_⟩
  · intro keep missing
    have missingSlot : ∃ k, (k = i ∨ k = j) ∧ ¬ keep k := by
      by_cases h : keep i
      · exact ⟨j, .inr rfl, fun t => missing ⟨h,t⟩⟩
      · exact ⟨i, .inl rfl, h⟩
    obtain ⟨k, hk, out⟩ := missingSlot
    refine ⟨fun l => if l = k then lo else hi, ?_, ?_, ?_⟩
    · rcases hk with rfl | rfl <;> simp [S, ne, Ne.symm ne, hlo, hhi]
    · intro l h
      simp [show l ≠ k from fun e => out (e ▸ h)]
    · intro l d hd
      dsimp only
      split
      · exact same d hd
      · rfl
  · intro hv
    have bad := ((graph S _).mp hv c).2 i j (fun _ => id)
    simp [hhi] at bad

end YutaUsage.Correlation
