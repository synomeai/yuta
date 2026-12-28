/-! Finite elimination. A round tests a joint row against the *previous*
survivors. Earlier deletions alone may be used by a refutation. -/
namespace WindowModel

variable {V : Type}

structure Result (V : Type) where
  live : List V
  dead : List V
  tests : Nat

def prune (keep : List V → V → Bool) : Nat → List V → Result V
  | 0, xs => ⟨xs,[],0⟩
  | n+1, xs =>
    let ys := xs.filter (keep xs)
    if ys.length = xs.length then ⟨xs,[],xs.length⟩ else
    let r := prune keep n ys
    ⟨r.live,xs.filter (fun x => !keep xs x) ++ r.dead,2*xs.length+r.tests⟩

theorem stable (keep : List V → V → Bool) (n : Nat) (xs : List V) (h : xs.length ≤ n) :
    ∀ x ∈ (prune keep n xs).live, keep (prune keep n xs).live x = true := by
  induction n generalizing xs with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h), prune]
  | succ n ih =>
    rw [prune]
    dsimp only
    split
    · rename_i e
      have eq := List.filter_sublist.eq_of_length e
      intro x hx
      exact (List.mem_filter.mp (by rw [eq]; exact hx : x ∈ xs.filter (keep xs))).2
    · rename_i e
      have := List.length_filter_le (keep xs) xs
      exact ih _ (by omega)

theorem survives (keep : List V → V → Bool) (p : V → Prop)
    (step : ∀ xs : List V, (∀ v, p v → v ∈ xs) → ∀ v, p v → keep xs v = true)
    (n : Nat) (xs : List V) (h : ∀ v, p v → v ∈ xs) :
    ∀ v, p v → v ∈ (prune keep n xs).live := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
    rw [prune]
    dsimp only
    split
    · exact h
    · exact ih _ fun v hv => List.mem_filter.mpr ⟨h v hv,step xs h v hv⟩

theorem testBound (keep : List V → V → Bool) (n : Nat) (xs : List V) :
    (prune keep n xs).tests ≤ n * (2*xs.length) := by
  induction n generalizing xs with
  | zero => simp [prune]
  | succ n ih =>
    rw [prune, Nat.succ_mul n]
    dsimp only
    split
    · dsimp; omega
    · have h := Nat.le_trans (ih _) (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2
        (List.length_filter_le (keep xs) xs)))
      dsimp
      omega

end WindowModel

namespace WindowModel

/-! A context is a word in grounded operations followed by an observation.
Visible arguments have already been instantiated. A closed occurrence is
read in full at its start. An open occurrence can also read the successor's
tuple and the reply of its first operation. -/
variable {C O A R I : Type}

structure Window (C O : Type) where
  asked : List C → O → Prop
  base : ∀ o, asked [] o
  tail : ∀ c cs o, asked (c::cs) o → asked cs o

abbrev Tuple (w : Window C O) (A : Type) := (cs : List C) → (o : O) → w.asked cs o → A

structure Machine (S C O A R I : Type) where
  see : S → O → A
  reply : S → C → R
  go : S → C → S
  start : I → S

variable {S : Type} {w : Window C O}

def Machine.view (m : Machine S C O A R I) (w : Window C O) (s : S) : Tuple w A :=
  fun cs o _ => m.see (cs.foldl m.go s) o

def Consistent (v : Tuple w A) (next : C → Tuple w A) :=
  ∀ c cs o h, v (c::cs) o h = next c cs o (w.tail c cs o h)

/-- The field equations ensure actual observations after arbitrary window
paths agree with the stored fields, even for cyclic machines. -/
theorem soundness (m : Machine S C O A R I) (fields : S → Tuple w A)
    (base : ∀ s o, m.see s o = fields s [] o (w.base o))
    (step : ∀ s, Consistent (fields s) (fun c => fields (m.go s c))) :
    ∀ s, m.view w s = fields s := by
  intro s
  funext cs o h
  induction cs generalizing s with
  | nil => exact base s o
  | cons c cs ih =>
    exact (ih (m.go s c) (w.tail c cs o h)).trans (step s c cs o h).symm

structure Laws (w : Window C O) (A R I : Type) where
  row : (I → Tuple w A) → Tuple w A → (C → R) → (C → Tuple w A) → Prop
  initial : (I → Tuple w A) → Prop

variable (l : Laws w A R I)

def Implements (m : Machine S C O A R I) :=
  let roots := fun i => m.view w (m.start i)
  Nonempty S ∧ l.initial roots ∧
  ∀ s, l.row roots (m.view w s) (m.reply s) (fun c => m.view w (m.go s c))

def Feasible (roots : I → Tuple w A) (xs : List (Tuple w A)) (v : Tuple w A) :=
  ∃ (r : C → R) (t : C → Tuple w A), (∀ c, t c ∈ xs) ∧ Consistent v t ∧ l.row roots v r t

/-- The implementation carrier need not be finite. The boolean row oracle
must exhaust all joint choices. The roots are chosen jointly outside pruning. -/
theorem completeness (universe_ : List (Tuple w A)) (cover : ∀ v, v ∈ universe_)
    (keep : (I → Tuple w A) → List (Tuple w A) → Tuple w A → Bool)
    (correct : ∀ roots xs v, keep roots xs v = true ↔ Feasible l roots xs v) :
    (∃ (S : Type) (m : Machine S C O A R I), Implements l m) ↔
    ∃ roots, l.initial roots ∧
      let live := (prune (keep roots) universe_.length universe_).live
      (∃ v, v ∈ live) ∧ ∀ i, roots i ∈ live := by
  constructor
  · rintro ⟨S,m,⟨s⟩,init,rows⟩
    let roots := fun i => m.view w (m.start i)
    have stays := survives (keep roots) (fun v => ∃ s, m.view w s = v)
      (by
        intro xs incl v hv
        obtain ⟨t,rfl⟩ := hv
        exact (correct ..).mpr ⟨m.reply t,fun c => m.view w (m.go t c),
          fun c => incl _ ⟨_,rfl⟩,fun _ _ _ _ => rfl,rows t⟩)
      universe_.length universe_ (fun v _ => cover v)
    exact ⟨roots,init,⟨_,stays _ ⟨s,rfl⟩⟩,fun i => stays _ ⟨m.start i,rfl⟩⟩
  · rintro ⟨roots,init,⟨v,hv⟩,starts⟩
    let live := (prune (keep roots) universe_.length universe_).live
    let S := {x // x ∈ live}
    have ok (s : S) : Feasible l roots live s.val :=
      (correct ..).mp (stable _ _ _ (Nat.le_refl _) _ s.property)
    let r := fun s => Classical.choose (ok s)
    have next := fun s => Classical.choose_spec (ok s)
    let t := fun s => Classical.choose (next s)
    have good := fun s => Classical.choose_spec (next s)
    let m : Machine S C O A R I :=
      ⟨fun s o => s.val [] o (w.base o),r,fun s c => ⟨t s c,(good s).1 c⟩,fun i => ⟨roots i,starts i⟩⟩
    have eq := soundness m (fun s => s.val) (fun _ _ => rfl) (fun s => (good s).2.1)
    refine ⟨S,m,⟨⟨v,hv⟩⟩,?_,?_⟩
    · simp only [eq]; exact init
    · intro s
      simp only [eq]
      exact (good s).2.2

#print axioms soundness
#print axioms completeness
#print axioms testBound
end WindowModel

namespace WindowModel

/-- One already-indexed definition lookup per cell. -/
def readTable {K V : Type} (read : K → Option V) : List K → Option (List V) × Nat
  | [] => (some [],0)
  | k::ks =>
    match read k with
    | none => (none,1)
    | some v =>
      let (vs,n) := readTable read ks
      (vs.map (v::·),n+1)

theorem directBound {K V : Type} (read : K → Option V) (ks : List K) :
    (readTable read ks).2 ≤ ks.length := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    cases h : read k <;> simp [readTable,h,ih]

-- Each cell chooses one of N successors and one of R replies.
-- The cost unit is a local law test or a consistency check on one cell.
def rowBudget (n cells laws replies : Nat) :=
  (n * replies) ^ cells * (laws + cells + 1)

def bound (n cells laws replies : Nat) :=
  2*n*n * rowBudget n cells laws replies

theorem eliminationBound {V : Type} (keep : List V → V → Bool) (xs : List V)
    (cells laws replies : Nat) :
    (prune keep xs.length xs).tests * rowBudget xs.length cells laws replies ≤
      bound xs.length cells laws replies := by
  apply Nat.mul_le_mul_right
  rw [Nat.mul_comm (2*xs.length)]
  exact testBound ..

#print axioms directBound
#print axioms eliminationBound
end WindowModel

namespace WindowModel

/-- Count complete joint rows, including the successful row. The product
is traversed left to right, so no list of all rows is materialized. -/
def scan {α β : Type} (test : α → Option β × Nat) : List α → Option β × Nat
  | [] => (none,0)
  | x::xs =>
    let (answer,cost) := test x
    match answer with
    | some y => (some y,cost)
    | none =>
      let (later,n) := scan test xs
      (later,cost+n)

def first {α β : Type} (vs : List α) (test : List α → Option β) :
    Nat → List α → Option β × Nat
  | 0, acc => (test acc.reverse,1)
  | n+1, acc => scan (fun v => first vs test n (v::acc)) vs

variable {α β : Type}

private theorem scanBound (f : α → Option β × Nat) (k : Nat)
    (h : ∀ x, (f x).2 ≤ k) (xs : List α) :
    (scan f xs).2 ≤ xs.length * k := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have e := h x
    rw [scan,List.length_cons,Nat.succ_mul]
    dsimp only
    cases q : (f x).1 <;> dsimp only <;> omega

theorem firstBound (vs : List α) (test : List α → Option β) (n : Nat) (acc : List α) :
    (first vs test n acc).2 ≤ vs.length ^ n := by
  induction n generalizing acc with
  | zero => simp [first]
  | succ n ih =>
    rw [first,Nat.pow_succ,Nat.mul_comm]
    exact scanBound _ _ (fun _ => ih _) _

private theorem scanMiss (f : α → Option β × Nat) (xs : List α) :
    (scan f xs).1 = none ↔ ∀ x ∈ xs, (f x).1 = none := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    cases q : (f x).1 <;> simp [scan,q,ih]

theorem firstMiss (vs : List α) (test : List α → Option β) (n : Nat) (acc : List α) :
    (first vs test n acc).1 = none ↔
    ∀ row : List α, row.length = n → (∀ a ∈ row, a ∈ vs) → test (acc.reverse ++ row) = none := by
  induction n generalizing acc with
  | zero => simp [first]
  | succ n ih =>
    rw [first,scanMiss]
    constructor
    · intro h row len mem
      cases row with
      | nil => simp at len
      | cons x xs =>
        simp only [List.length_cons,Nat.succ.injEq] at len
        simpa using (ih (x::acc)).mp (h x (mem x (by simp))) xs len
          (fun a ha => mem a (by simp [ha]))
    · intro h x hx
      apply (ih _).mpr
      intro xs len mem
      simpa using h (x::xs) (by simp [len]) (by simp [hx]; exact mem)

#print axioms firstBound
#print axioms firstMiss
end WindowModel

namespace WindowModel

theorem directReads {K V : Type} (read : K → Option V) (ks : List K) :
    (readTable read ks).1 = ks.mapM read := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases h : read k <;> simp [readTable,h,List.mapM_cons,ih]
    cases ks.mapM read <;> rfl

/-- Each predicate call considers at most one product of choices of a
successor and a reply for each cell. Charge each whole row for every
ground law and every consistency test, even when it fails early. -/
theorem rowBound {V R B : Type} (live : List V) (replies : List R) (cells laws N : Nat)
    (size : live.length ≤ N) (test : List (V × R) → Option B) :
    (first (live.flatMap fun v => replies.map (v,·)) test cells []).2 * (laws + cells + 1) ≤
      rowBudget N cells laws replies.length := by
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (firstBound ..)
  have count : (live.flatMap fun v => replies.map (v,·)).length = live.length * replies.length := by
    clear size
    induction live with
    | nil => simp
    | cons v vs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [count]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ size) _

/-- Outer loop for jointly choosing initial tuples. Each attempted assignment
is charged for its initial constraints and a full elimination. -/
theorem rootsBound {V B : Type} (vs : List V) (starts cells laws replies : Nat)
    (test : List V → Option B) :
    (first vs test starts []).2 * (laws + 1 + bound vs.length cells laws replies) ≤
      vs.length ^ starts * (laws + 1 + bound vs.length cells laws replies) :=
  Nat.mul_le_mul_right _ (firstBound ..)

#print axioms directReads
#print axioms rowBound
#print axioms rootsBound
end WindowModel
