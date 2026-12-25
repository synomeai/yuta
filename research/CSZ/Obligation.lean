import research.CSZ.UsageFlow

namespace Obligation
open UsageTrace YutaCore YutaUsage B20 BranchReview
variable {n m : Nat} {w u v : Word n}

-- Each coordinate names an obligation instance, not a byte or a slot.
def Balance (w u v : Word n) := w.Perm (u ++ v)

theorem rewire (s : Wiring n m) (h : w.Perm u) : (plug s w).Perm (plug s u) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact List.Perm.append (.refl _) ih
  | swap a b t =>
    simp only [plug,List.flatMap_cons,← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (.refl _)
  | trans _ _ i j => exact i.trans j

theorem totals (h : Balance w u v) (i : Fin n) :
    logical w i = logical u i + logical v i ∧ actual w i = actual u i + actual v i := by
  unfold Balance at h
  constructor
  · simpa [logical] using (h.map Prod.fst).count_eq i
  · simpa [actual,visible,List.filter_append] using
      ((h.filter Prod.snd).map Prod.fst).count_eq i

theorem modes (h : Balance w u v) (i : Fin n) :
    (Fits (.pass .linear) (record w i) ↔
      logical u i + logical v i = 1 ∧ actual u i + actual v i = 1) ∧
    (Fits (.pass .erased) (record w i) ↔
      logical u i + logical v i = 1 ∧ actual u i + actual v i = 0) := by
  have a := linear w i
  rwa [(totals h i).1,(totals h i).2] at a

def joint (u v : Word n) : Demand n := fun i => record u i + record v i

theorem aggregate (h : Balance w u v) : record w = joint u v := by
  change record w = fun i => record u i + record v i
  rw [← concat]
  funext i
  unfold Balance at h
  have l := (h.map Prod.fst).count_eq i
  have a := ((h.filter Prod.snd).map Prod.fst).count_eq i
  simp only [counts,logical,actual,visible,l,a]

theorem matrixLaw (s : Wiring n m) (h : Balance w u v) :
    act (matrix s) (record w) = joint (plug s u) (plug s v) := by
  rw [← UsageTrace.exact]
  apply aggregate
  unfold Balance
  rw [← UsageTrace.app]
  exact rewire s h

theorem interval {x : Flow n} (t : History x w) (h : Balance w u v) :
    Below (bound false x) (joint u v) ∧ Below (joint u v) (bound true x) := by
  rw [← aggregate h]
  exact ⟨encloses (forget t) false,encloses (forget t) true⟩

theorem plan {p : Plan n} {s : Wiring n m} {r : Plan.Images n m}
    (a : History (project p) w) (b : Models s r) (h : Balance w u v) :
    (p.replace r).demand = joint (plug s u) (plug s v) := by
  rw [← commutes b a,UsageTrace.exact,matrixLaw s h]

-- Acquisitions, external settlements and outstanding claims across a sequence.
inductive Path : Word n → Word n → Word n → Word n → Prop where
  | initial : Path start [] [] start
  | step : Path start a d r → Balance (r ++ fresh) paid next →
      Path start (a ++ fresh) (d ++ paid) next

theorem conserved {a d r : Word n} (p : Path w a d r) : Balance (w ++ a) d r := by
  induction p with
  | initial => simp [Balance]
  | @step _ _ _ f _ _ _ h ih =>
    unfold Balance at *
    have t := (List.Perm.append ih (.refl f))
    rw [List.append_assoc,List.append_assoc] at t
    simpa [List.append_assoc] using t.trans (List.Perm.append (.refl _) h)

theorem noDouble {a d r : Word n} (p : Path w a d r)
    (fresh : ∀ i, logical (w ++ a) i ≤ 1) (i : Fin n) :
    logical d i + logical r i ≤ 1 := (totals (conserved p) i).1 ▸ fresh i

-- Saturation loses the inverse operation of spending one.
theorem noSubtract : ¬ ∃ f : D → D → D, ∀ x y : Word 1,
    f (record (x ++ y) 0) (record x 0) = record y 0 := by
  rintro ⟨f,h⟩
  let a : Word 1 := unit 0
  have e : record (a ++ a) 0 = record (a ++ (a ++ a)) 0 := by apply Grade.ext; intro i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  have z := h a a
  rw [e,h] at z
  have bad := congrArg (fun t : D => t.get 0) z
  have ne : (record (a ++ a) 0).get 0 ≠ (record a 0).get 0 := by unfold a unit; decide
  exact ne bad

#print axioms conserved
#print axioms plan
end Obligation

namespace Obligation
open UsageTrace
-- Structural permissions apply to obligations, not to the bytes.
def Allowed (drop copy : Bool) (uses : Nat) :=
  ∃ discarded extra : Nat, 1 + extra = uses + discarded ∧
    (drop = false → discarded = 0) ∧ (copy = false → extra = 0)

theorem policies (k : Nat) :
    (Allowed false false k ↔ k = 1) ∧ (Allowed true false k ↔ k ≤ 1) ∧
    (Allowed false true k ↔ 1 ≤ k) ∧ Allowed true true k := by
  simp only [Allowed, Bool.true_eq_false, false_implies, true_implies, and_true]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨d,e,h,p,q⟩; omega
  · intro h; exact ⟨0,0,by omega,rfl,rfl⟩
  · rintro ⟨d,e,h,q⟩; omega
  · intro h; exact ⟨1-k,0,by omega,trivial,rfl⟩
  · rintro ⟨d,e,h,q⟩; omega
  · intro h; exact ⟨0,k-1,by omega,rfl⟩
  · exact ⟨1,k,by omega⟩

theorem invisible (i : Fin n) :
    visible [(i,false)] = visible [] ∧ logical [(i,false)] i ≠ logical [] i := by
  simp [visible,logical]
end Obligation

namespace Obligation
open UsageTrace
variable {n : Nat} {start fresh paid pending : Word n}

theorem settled (h : Path start fresh paid pending) :
    pending = [] ↔ ∀ i, logical (start ++ fresh) i = logical paid i := by
  constructor
  · intro e i
    rw [(totals (conserved h) i).1,e]
    simp [logical]
  · intro e
    cases pending with
    | nil => rfl
    | cons a t =>
      have k := (totals (conserved h) a.1).1
      rw [e] at k
      simp [logical] at k

-- A path of arbitrary length may retain the same outstanding ticket.
theorem delay (w : Word n) (k : Nat) :
    ∃ states : List (Word n), states.length = k ∧
    ∀ r ∈ states, r = w ∧ Balance w [] r := by
  refine ⟨List.replicate k w,by simp,?_⟩
  intro r h
  have eq := (List.mem_replicate.mp h).2
  simp [eq,Balance]
end Obligation
