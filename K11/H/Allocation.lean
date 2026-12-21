import K11.H.Principles

namespace Yuta.K11.H.Allocation
open K1 Mixed K10 K10.UseTree K10.Z K10.Z.Transport
variable {n m k : Nat} {S : Type}

-- One row per exclusive identity, one column per binder. Entries are
-- supplied by the provider, not guessed from the type or a raw address.
def Fits (d : Demand k) := Below d (fun _ => 1)
def check (g : Z.Env n) (b : Mat D k n) : Bool :=
  decide (Below (act b (weight ∘ g)) (fun _ => 1))

theorem exactCheck (g : Z.Env n) (b : Mat D k n) :
    check g b = true ↔ ∀ d, legal g d → Fits (act b d) := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro h d ok
    exact (monotone b ok.2).trans h
  · intro h
    exact h _ ⟨Transport.bounds g,fun _ _ => Nat.le_refl _⟩

theorem transport {g : Z.Env n} {h : Z.Env m} {M : Mat D m n}
    {b : Mat D k m} (s : safe g h M) (a : check h b = true) :
    check g (mul b M) = true := by
  rw [exactCheck] at *
  intro d ok
  rw [← compose]
  exact a _ (s d ok)

-- Mask a supplied inventory by logical use. A key remains reserved
-- even when the witness has no runtime occurrence.
def take (stock : Fin k → S) (d : Demand k) : K97.Heap (Fin k) S :=
  fun i => if (d i).get 0 = 0 then none else some (stock i)

theorem oneChannel (d : Demand k) :
    Fits d ↔ ∀ i, rank ((d i).get 0) ≤ 1 := by
  constructor
  · intro h i; exact h i 0
  · intro h i c
    exact Nat.le_trans ((d i).ordered 0 c (by omega)) (h i)

private theorem sumOk (x y : Q) :
    rank (x+y) ≤ 1 ↔ rank x ≤ 1 ∧ rank y ≤ 1 ∧ (x = 0 ∨ y = 0) := by
  cases x <;> cases y <;> decide

-- Exact correspondence for the exclusive, additive fragment.
theorem splitting (stock : Fin k → S) (d e : Demand k) :
    Fits (fun i => d i + e i) ↔ Fits d ∧ Fits e ∧
    K97.Join (take stock d) (take stock e) (take stock (fun i => d i + e i)) := by
  rw [oneChannel,oneChannel,oneChannel]
  constructor
  · intro h
    have p (i : Fin k) := (sumOk ((d i).get 0) ((e i).get 0)).mp (h i)
    refine ⟨fun i => (p i).1,fun i => (p i).2.1,?_,?_⟩
    · intro i
      rcases (p i).2.2 with l|r
      · exact .inl (ite_eq_left l)
      · exact .inr (ite_eq_left r)
    · funext i
      change (if (d i).get 0 + (e i).get 0 = 0 then none else some (stock i)) = _
      rcases (p i).2.2 with l|r
      · simp [take,K97.union,l,Rig.za]
      · simp [take,K97.union,r,Rig.ac _ (0 : Q),Rig.za]
  · rintro ⟨l,r,sep,_⟩ i
    apply (sumOk _ _).mpr
    refine ⟨l i,r i,?_⟩
    simpa [take] using sep i

theorem partition {b : Mat D k n} {g : Z.Env n}
    (a : check g b = true) (stock : Fin k → S) {d e : Demand n}
    (h : legal g (fun i => d i + e i)) :
    K97.Join (take stock (act b d)) (take stock (act b e))
      (take stock (act b (fun i => d i + e i))) := by
  have u := (exactCheck g b).mp a _ h
  rw [act_add] at u ⊢
  exact ((splitting stock _ _).mp u).2.2

-- A local execution on the first reservation preserves the other.
theorem frame {b : Mat D k n} {g : Z.Env n}
    (a : check g b = true) (stock : Fin k → S) {d e : Demand n}
    (h : legal g (fun i => d i + e i)) {i : Fin k} {f : S → Option S} {u}
    (ok : Authority.localUpdate (take stock (act b d)) i f = some u) :
    ∃ v, Authority.localUpdate (take stock (act b (fun j => d j + e j))) i f = some v ∧
      K97.Join u (take stock (act b e)) v := by
  obtain ⟨sep,eq⟩ := partition a stock h
  obtain ⟨w,q⟩ := Authority.frame ok sep
  rw [eq]
  exact ⟨_,w,q,rfl⟩

open K10.Z.Conv K10.Z.Rescan
theorem linked {g : Ctx n} {h : Ctx m} {t A : Term n} {B : Term m}
    (s : Inst g h) {x q} {M : Mat D m n} {b : Mat D k m}
    (src : inferWith norm g t = some A)
    (sc : scan g t = some (x,q)) (budget : legal (modes g) (demand x))
    (typedBudget : safe (modes g) (modes h) M)
    (images : Columns h s.args M x)
    (dst : inferWith norm h (sub s.args t) = some B)
    (a : check (modes h) b = true) :
    Conv.Join (sub s.args A) B ∧
    ∃ y r, scan h (sub s.args t) = some (y,r) ∧
      act b (demand y) = act (mul b M) (demand x) ∧ Fits (act b (demand y)) := by
  obtain ⟨j,y,r,z,eq,leg⟩ := integrated src sc budget s.typed typedBudget images dst
  refine ⟨j,y,r,z,?_,(exactCheck _ _).mp a _ leg⟩
  rw [eq,compose]

-- Typed substitution, allocation, and a successful provider step in one theorem.
-- No runtime success or authority is inferred from a budget alone.
theorem linkedFrame {g : Ctx n} {h : Ctx m} {t A : Term n} {B : Term m}
    (s : Inst g h) {x q} {M : Mat D m n} {b : Mat D k m}
    (src : inferWith norm g t = some A)
    (sc : scan g t = some (x,q)) (budget : legal (modes g) (demand x))
    (typedBudget : safe (modes g) (modes h) M)
    (images : Columns h s.args M x)
    (dst : inferWith norm h (sub s.args t) = some B)
    (a : check (modes h) b = true) (stock : Fin k → S)
    {d e : Demand n} (split : demand x = fun i => d i + e i)
    {i : Fin k} {f : S → Option S} {u}
    (ok : Authority.localUpdate (take stock (act (mul b M) d)) i f = some u) :
    Conv.Join (sub s.args A) B ∧
    ∃ y r v, scan h (sub s.args t) = some (y,r) ∧
      Authority.localUpdate (take stock (act b (demand y))) i f = some v ∧
      K97.Join u (take stock (act (mul b M) e)) v := by
  obtain ⟨j,y,r,z,eq,_⟩ := linked s src sc budget typedBudget images dst a
  rw [split] at budget eq
  obtain ⟨v,p,w⟩ := frame (transport typedBudget a) stock (d := d) (e := e) budget ok
  exact ⟨j,y,r,v,z,by rw [eq]; exact p,w⟩

def linearPair : Z.Env 2 := fun _ => .pass .linear
def handles (a b : Fin k) : Mat D k 2 :=
  fun i j => if i = (if j = 0 then a else b) then 1 else 0

theorem twoKeys (a b : Fin k) : check linearPair (handles a b) = true ↔ a ≠ b := by
  rw [check,decide_eq_true_eq]
  change Fits _ ↔ _
  rw [oneChannel]
  constructor
  · intro h e
    subst b
    have r := h a
    simp [act,total,handles,linearPair,weight,hi] at r
    contradiction
  · intro ne i
    by_cases ha : i = a
    · subst i
      simp [act,total,handles,linearPair,weight,hi,ne]
      decide
    · by_cases hb : i = b <;> simp [act,total,handles,linearPair,weight,hi,ha,hb,Ne.symm ne] <;> decide

-- A separate lower bound, supplied by the provider. It must not force
-- a runtime slot for an erased but logically mandatory witness.
def escrow (required : Fin k → Bool) : Demand k := fun i =>
  if required i then Mixed.lo .erased else 0

def cover (g : Z.Env n) (b : Mat D k n) (required : Fin k → Bool) : Bool :=
  check g b && decide (Below (escrow required) (act b (low ∘ g)))

theorem exactCover (g : Z.Env n) (b : Mat D k n) (required : Fin k → Bool) :
    cover g b required = true ↔
      ∀ d, legal g d → Fits (act b d) ∧ Below (escrow required) (act b d) := by
  rw [cover,Bool.and_eq_true,exactCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨top,bot⟩ d ok
    exact ⟨top _ ok,bot.trans (monotone b ok.1)⟩
  · intro h
    exact ⟨fun d ok => (h d ok).1,
      (h _ ⟨fun _ _ => Nat.le_refl _,Transport.bounds g⟩).2⟩

theorem coverTransport {g : Z.Env n} {h : Z.Env m} {M : Mat D m n}
    {b : Mat D k m} {req : Fin k → Bool} (s : safe g h M) (a : cover h b req = true) :
    cover g (mul b M) req = true := by
  rw [exactCover] at *
  intro d ok
  rw [← compose]
  exact a _ (s d ok)

theorem mustHold {g : Z.Env n} {b : Mat D k n} {req : Fin k → Bool}
    (a : cover g b req = true) (stock : Fin k → S) {d : Demand n}
    (ok : legal g d) {i : Fin k} (needed : req i = true) :
    take stock (act b d) i = some (stock i) := by
  have le := ((exactCover _ _ _).mp a d ok).2 i 0
  unfold take
  split
  · rename_i zero
    rw [zero] at le
    simp [escrow,needed] at le
    contradiction
  · rfl

-- All required keys give a partition of the entire supplied inventory.
theorem whole {g : Z.Env n} {b : Mat D k n}
    (a : cover g b (fun _ => true) = true) (stock : Fin k → S) {d e : Demand n}
    (ok : legal g (fun i => d i + e i)) :
    K97.Join (take stock (act b d)) (take stock (act b e)) (fun i => some (stock i)) := by
  have eq : (fun i => some (stock i)) = take stock (act b (fun i => d i + e i)) :=
    funext fun _ => (mustHold a stock ok rfl).symm
  rw [eq]
  rw [cover,Bool.and_eq_true] at a
  exact partition a.1 stock ok

end Yuta.K11.H.Allocation
