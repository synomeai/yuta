import Yuta.Kernel_DemandCorrelation

/-! Counting distinct unit-budget contracts on labelled slots. A tight
upper bound at each slot absorbs loops and redundant unary constraints.
Only edges between two endpoints of bound one can be informative. -/
namespace YutaUsage.Correlation.Count
open CompositionOrigin.Incidence
variable {n : Nat}

abbrev Edges (n : Nat) := Fin n → Fin n → Option (Fin 2)

private abbrev val (v : Demand n) (i : Fin n) (c : Fin 2) := rank ((v i).get c)

def Valid (b : Demand n) (e : Edges n) :=
  ∀ i j c, e i j = some c → i < j ∧ val b i c = 1 ∧ val b j c = 1

def accepts (b : Demand n) (e : Edges n) (v : Demand n) :=
  Below v b ∧ ∀ i j c, e i j = some c → val v i c + val v j c ≤ 1

theorem closed_contract (b : Demand n) (e : Edges n) : Closed test (accepts b e) := by
  intro v hv
  have g := (graph _ _).mp hv
  constructor
  · intro i c
    change val v i c ≤ val b i c
    have top : val v i c ≤ 2 := rank_le _
    by_cases h : val b i c = 0
    · have t := (g c).2 i i fun u hu => by
        have k : val u i c ≤ val b i c := hu.1 i c
        change val u i c + val u i c ≤ 1
        omega
      change val v i c + val v i c ≤ 1 at t
      omega
    by_cases h' : val b i c = 1
    · rw [h']
      exact (g c).1 i fun u hu => Nat.le_trans (hu.1 i c) (Nat.le_of_eq h')
    omega
  · exact fun i j c eq => (g c).2 i j fun _ hu => hu.2 _ _ _ eq

private theorem bounds (P : Demand n → Prop) :
    ∃ b : Demand n, (∀ u, P u → Below u b) ∧
      ∀ i c k, (∀ u, P u → val u i c ≤ k) → val b i c ≤ k := by
  have point (i : Fin n) (c : Fin 2) :
      ∃ q : Q, (∀ u, P u → val u i c ≤ rank q) ∧
        ∀ k, (∀ u, P u → val u i c ≤ k) → rank q ≤ k := by
    by_cases z : ∀ u, P u → val u i c ≤ 0
    · exact ⟨0,z,fun _ _ => Nat.zero_le _⟩
    by_cases o : ∀ u, P u → val u i c ≤ 1
    · refine ⟨1,o,?_⟩
      rintro (_ | k) h
      · exact (z h).elim
      · exact Nat.succ_pos _
    refine ⟨.many,fun _ _ => rank_le _,?_⟩
    rintro (_ | _ | k) h
    · exact (z h).elim
    · exact (o h).elim
    · change 2 ≤ _
      omega
  let q := fun i c => (point i c).choose
  have spec (i c) := (point i c).choose_spec
  have order (i c d) (h : c ≤ d) : rank (q i d) ≤ rank (q i c) :=
    (spec i d).2 _ fun u hu => Nat.le_trans ((u i).ordered c d h) ((spec i c).1 u hu)
  exact ⟨fun i => ⟨q i, order i⟩, fun u hu i c => (spec i c).1 u hu,
    fun i c => (spec i c).2⟩

/-- Select only the earliest informative exclusion for each unordered
pair. Logical exclusion already enforces runtime exclusion. -/
theorem represent (P : Demand n → Prop) (hp : Closed test P) :
    ∃ b e, Valid b e ∧ accepts b e = P := by
  classical
  obtain ⟨b, upper, least⟩ := bounds P
  let needed := fun i j c => i < j ∧ val b i c = 1 ∧ val b j c = 1 ∧
    ∀ u, P u → val u i c + val u j c ≤ 1
  let e : Edges n := fun i j =>
    if needed i j 0 then some 0 else if needed i j 1 then some 1 else none
  have spec (i j c) (h : e i j = some c) : needed i j c := by
    unfold e at h
    split at h
    · cases h; assumption
    split at h
    · cases h; assumption
    contradiction
  have valid : Valid b e := by
    intro i j c h
    obtain ⟨lt,l,r,_⟩ := spec i j c h
    exact ⟨lt,l,r⟩
  refine ⟨b,e,valid,?_⟩
  funext v
  apply propext
  refine ⟨fun hv => hp v ((graph P v).mpr ?_),
    fun h => ⟨upper v h, fun i j c w => (spec i j c w).2.2.2 v h⟩⟩
  intro c
  have low (i) : val v i c ≤ val b i c := hv.1 i c
  have edge (i j : Fin n) (lt : i < j) (p : ∀ u, P u → val u i c + val u j c ≤ 1) :
      val v i c + val v j c ≤ 1 := by
    have l := least i c 1 fun u h => Nat.le_trans (Nat.le_add_right ..) (p u h)
    have r := least j c 1 fun u h => Nat.le_trans (Nat.le_add_left ..) (p u h)
    by_cases a : val b i c = 1 ∧ val b j c = 1
    · have need : needed i j c := ⟨lt,a.1,a.2,p⟩
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact hv.2 i j 0 (by simp [e,need])
      · by_cases h : needed i j 0
        · exact erase_edge v i j (hv.2 i j 0 (by simp [e,h]))
        · exact hv.2 i j 1 (by simp [e,h,need])
    have := low i
    have := low j
    omega
  refine ⟨fun i h => Nat.le_trans (low i) (least i c _ h), ?_⟩
  intro i j p
  by_cases lt : i < j
  · exact edge i j lt p
  by_cases lt' : j < i
  · rw [Nat.add_comm]
    exact edge j i lt' fun u h => by rw [Nat.add_comm]; exact p u h
  have eq : i = j := by omega
  subst j
  have z := least i c 0 fun u h => by
    have a : val u i c + val u i c ≤ 1 := p u h
    omega
  change val v i c + val v i c ≤ 1
  have := low i
  omega

private theorem recover_bounds {b b' : Demand n} {e e' : Edges n}
    (he : Valid b e) (eq : accepts b e = accepts b' e') : Below b b' := by
  intro i c
  let v : Demand n := fun j => if j = i then b j else 0
  have h : accepts b e v := by
    constructor
    · intro j d
      by_cases a : j = i
      · simp [v,a]
      · simp only [v,a,↓reduceIte]
        exact Nat.zero_le _
    · intro j k d t
      obtain ⟨lt,l,r⟩ := he j k d t
      unfold val at *
      have z : rank ((0 : D).get d) = 0 := rfl
      by_cases a : j = i
      · have ne : k ≠ i := by omega
        simp [v,a,ne,z] at l ⊢
        exact Nat.le_of_eq l
      · by_cases f : k = i <;> simp [v,a,f,z] at r ⊢
        exact Nat.le_of_eq r
  rw [eq] at h
  simpa [v] using h.1 i c

/-- A two-slot demand detects the earliest forbidden channel. -/
private theorem recover_edge {b : Demand n} {e f : Edges n}
    (he : Valid b e) (hf : Valid b f) (eq : accepts b e = accepts b f)
    (i j : Fin n) (c : Fin 2) (t : e i j = some c) :
    ∃ d, f i j = some d ∧ d ≤ c := by
  obtain ⟨lt,l,r⟩ := he i j c t
  let pulse : D := ⟨fun d => if d ≤ c then 1 else 0, by
    intro a d h
    split <;> split <;> first | decide | omega⟩
  let v : Demand n := fun k => if k = i ∨ k = j then pulse else 0
  have level (k d) : val v k d = if (k = i ∨ k = j) ∧ d ≤ c then 1 else 0 := by
    by_cases h : k = i ∨ k = j <;> by_cases a : d ≤ c <;>
      simp only [val,v,pulse,h,a, ↓reduceIte, and_true, and_false] <;> rfl
  have bound : Below v b := by
    intro k d
    change val v k d ≤ val b k d
    rw [level]
    split
    · next h =>
        have p : val b k c ≤ val b k d := (b k).ordered d c h.2
        rcases h.1 with rfl | rfl <;> omega
    · exact Nat.zero_le _
  apply Classical.byContradiction
  intro missing
  have ok : accepts b f v := by
    refine ⟨bound, ?_⟩
    intro a z d h
    have az := (hf a z d h).1
    rw [level, level]
    by_cases both : a = i ∧ z = j ∧ d ≤ c
    · obtain ⟨rfl,rfl,dc⟩ := both
      exact (missing ⟨d,h,dc⟩).elim
    split <;> split <;> omega
  rw [← eq] at ok
  have bad := ok.2 i j c t
  simp [level] at bad

theorem unique {b b' : Demand n} {e f : Edges n}
    (he : Valid b e) (hf : Valid b' f) (eq : accepts b e = accepts b' f) :
    b = b' ∧ e = f := by
  have bb : b = b' := by
    funext i
    exact Grade.ext fun c => rank_injective (Nat.le_antisymm
      (recover_bounds he eq i c) (recover_bounds hf eq.symm i c))
  subst b'
  refine ⟨rfl, ?_⟩
  funext i j
  have a := recover_edge he hf eq i j
  have bwd := recover_edge hf he eq.symm i j
  cases x : e i j <;> cases y : f i j <;> simp [x,y] at a bwd ⊢ <;> omega

/- The finite dependent product of lists, with no decidable equality
requirement on the entries (in particular, they can be functions). -/
private def vectors {α : Type} : {m : Nat} → (Fin m → List α) → List (Fin m → α)
  | 0, _ => [Fin.elim0]
  | _+1, xs => (xs 0).flatMap fun x =>
      (vectors fun i => xs i.succ).map fun v => Fin.cases x v

private theorem vectors_mem {α : Type} (xs : Fin n → List α) (v : Fin n → α) :
    v ∈ vectors xs ↔ ∀ i, v i ∈ xs i := by
  induction n with
  | zero =>
    have eq : v = Fin.elim0 := funext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i, fun _ => by simp [vectors,eq]⟩
  | succ n ih =>
    rw [vectors, List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,m⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => exact (ih _ w).mp hw i
    · intro h
      refine ⟨v 0,h 0,List.mem_map.mpr ⟨fun i => v i.succ, (ih _ _).mpr (fun i => h _), ?_⟩⟩
      funext i
      cases i using Fin.cases <;> rfl

private theorem vectors_nodup {α : Type} (xs : Fin n → List α)
    (h : ∀ i, (xs i).Nodup) : (vectors xs).Nodup := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (ih (fun i => xs i.succ) (fun i => h _))
      intro v w ne eq
      exact ne (funext fun i => congrFun eq i.succ)
    · apply List.Pairwise.imp _ (h 0)
      intro a b ne v mv w mw eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mw
      exact ne (congrFun eq 0)

private theorem vectors_size {α : Type} (xs : Fin n → List α) :
    (vectors xs).length = ((List.finRange n).map fun i => (xs i).length).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vectors, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat, List.finRange_succ, List.map_cons, List.prod_cons,
      List.map_map, ih, Function.comp_def]

private def grades : List D :=
  [0, pair 1 0 (by decide), 1, pair .many 0 (by decide),
   pair .many 1 (by decide), pair .many .many (by decide)]

private theorem all_grades (d : D) : d ∈ grades := by
  have h : (d.get 0,d.get 1) ∈ grades.map (fun v => (v.get 0,v.get 1)) := six d
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
  have same : v = d := by
    apply Grade.ext
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  exact same ▸ hv

private theorem distinct_grades : grades.Nodup := by
  have h : (grades.map fun d => (d.get 0, d.get 1)).Nodup := by decide
  exact (List.pairwise_map.mp h).imp fun _ eq => by subst_vars; contradiction

private def choices (b : Demand n) (i j : Fin n) : List (Option (Fin 2)) :=
  none :: (([0,1] : List (Fin 2)).filter fun c =>
    decide (i < j ∧ val b i c = 1 ∧ val b j c = 1)).map some

private theorem choices_nodup (b : Demand n) (i j : Fin n) :
    (choices b i j).Nodup := by
  rw [choices, List.nodup_cons]
  refine ⟨by simp, List.pairwise_map.mpr ?_⟩
  have h : ([0,1] : List (Fin 2)).Nodup := by decide
  exact (h.filter _).imp fun ne eq => ne (Option.some.inj eq)

private def edgeLists (b : Demand n) : List (Edges n) :=
  vectors fun i => vectors (choices b i)

private theorem edges_mem (b : Demand n) (e : Edges n) :
    e ∈ edgeLists b ↔ Valid b e := by
  simp only [edgeLists, vectors_mem, choices, List.mem_cons, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · intro h i j c eq
    rcases h i j with z | ⟨d,⟨_,a⟩,p⟩
    · rw [z] at eq; contradiction
    · rw [eq] at p
      cases p
      exact a
  · intro h i j
    cases eq : e i j with
    | none => exact .inl rfl
    | some c =>
      exact .inr ⟨c, ⟨by simp; omega,h i j c eq⟩,rfl⟩

private def factor (a b : D) :=
  1 + (if rank (a.get 0) = 1 ∧ rank (b.get 0) = 1 then 1 else 0)
    + (if rank (a.get 1) = 1 ∧ rank (b.get 1) = 1 then 1 else 0)

private def ways (b : Demand n) :=
  ((List.finRange n).map fun i =>
    ((List.finRange n).map fun j => if i < j then factor (b i) (b j) else 1).prod).prod

/-- For each of the six grades per labelled slot, multiply over i < j.
One choice means no edge. Each channel in which both endpoints have
upper bound one contributes one more choice. -/
def closedCount (n : Nat) : Nat :=
  ((vectors (fun _ : Fin n => grades)).map ways).sum

private theorem choices_size (b : Demand n) (i j : Fin n) :
    (choices b i j).length = if i < j then factor (b i) (b j) else 1 := by
  change _ = if i < j then 1 + (if val b i 0 = 1 ∧ val b j 0 = 1 then 1 else 0) +
    (if val b i 1 = 1 ∧ val b j 1 = 1 then 1 else 0) else 1
  by_cases lt : i < j
  · by_cases a : val b i 0 = 1 ∧ val b j 0 = 1 <;>
      by_cases r : val b i 1 = 1 ∧ val b j 1 = 1 <;>
      simp [choices, lt, a, r]
  · simp [choices, lt]

private def contracts (n : Nat) : List (Demand n → Prop) :=
  (vectors (fun _ : Fin n => grades)).flatMap fun b => (edgeLists b).map (accepts b)

private theorem contracts_mem (P : Demand n → Prop) :
    P ∈ contracts n ↔ Closed test P := by
  rw [contracts, List.mem_flatMap]
  constructor
  · rintro ⟨b,_,h⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact closed_contract b e
  · intro hp
    obtain ⟨b,e,he,rfl⟩ := represent P hp
    exact ⟨b,(vectors_mem ..).mpr (fun i => all_grades _),
      List.mem_map.mpr ⟨e,(edges_mem ..).mpr he,rfl⟩⟩

private theorem contracts_nodup (n : Nat) : (contracts n).Nodup := by
  rw [contracts, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro b _
    have h : (edgeLists b).Nodup :=
      vectors_nodup _ fun i => vectors_nodup _ (choices_nodup b i)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ h
    intro e f he hf ne eq
    exact ne (unique ((edges_mem ..).mp he) ((edges_mem ..).mp hf) eq).2
  · apply List.Pairwise.imp _ (vectors_nodup _ fun _ => distinct_grades)
    intro a b ne P hp R hr eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
    exact ne (unique ((edges_mem ..).mp he) ((edges_mem ..).mp hf) eq).1

private theorem contracts_size (n : Nat) : (contracts n).length = closedCount n := by
  simp only [contracts, List.length_flatMap, List.length_map, edgeLists,
    vectors_size, choices_size, closedCount]
  rfl

/-- Exact cardinality by duplicate-free enumeration of predicates. -/
theorem closed_count (n : Nat) :
    ∃ xs : List (Demand n → Prop), xs.Nodup ∧
      (∀ P, P ∈ xs ↔ Closed test P) ∧ xs.length = closedCount n :=
  ⟨contracts n,contracts_nodup n,contracts_mem,contracts_size n⟩

/-- Every homogeneous budget check accepts zero. Adjoining an impossible
contract adds precisely one predicate, including at arity zero. -/
theorem with_empty (n : Nat) :
    ∃ xs : List (Demand n → Prop), xs.Nodup ∧
      (∀ P, P ∈ xs ↔ P = (fun _ => False) ∨ Closed test P) ∧
      xs.length = closedCount n + 1 := by
  obtain ⟨xs,nd,all,len⟩ := closed_count n
  refine ⟨(fun _ => False) :: xs, List.nodup_cons.mpr ⟨?_,nd⟩,
    fun P => by rw [List.mem_cons, all], by rw [List.length_cons, len]⟩
  intro bad
  obtain ⟨b,e,_,eq⟩ := represent _ ((all _).mp bad)
  have z : accepts b e (fun _ => 0) :=
    ⟨fun _ _ => Nat.zero_le _,fun _ _ _ _ => Nat.zero_le _⟩
  rw [eq] at z
  exact z

private theorem ways_cons (d : D) (b : Demand n) :
    ways (n := n+1) (Fin.cases d b) =
    ((List.finRange n).map fun i => factor d (b i)).prod * ways b := by
  simp only [ways, List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
    List.prod_cons, Fin.cases_zero, Fin.cases_succ, Fin.not_lt_zero, Fin.succ_pos,
    Fin.succ_lt_succ_iff, ↓reduceIte, Nat.one_mul]

private def mass (n : Nat) (w : D → Nat) :=
  ((vectors (fun _ : Fin n => grades)).map fun b =>
    ((List.finRange n).map fun i => w (b i)).prod * ways b).sum

private theorem prod_mul {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun i => f i * g i).prod = (xs.map f).prod * (xs.map g).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, Nat.mul_assoc]
    rw [Nat.mul_left_comm (g i)]

private theorem sum_mul {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map fun i => k * f i).sum = k * (xs.map f).sum := by
  induction xs <;> simp_all [Nat.mul_add]

private theorem mass_step (w : D → Nat) :
    mass (n+1) w = (grades.map fun d => w d * mass n (fun a => w a * factor d a)).sum := by
  unfold mass
  rw [vectors]
  generalize grades = ds
  generalize vectors (fun _ : Fin n => ds) = vs
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    apply congrArg (· + _)
    rw [List.map_map, ← sum_mul]
    congr 1
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply, ways_cons, List.finRange_succ, List.map_cons,
      List.map_map, Fin.cases_zero, Fin.cases_succ, List.prod_cons, Function.comp_def,
      prod_mul (List.finRange n) (fun i => w (b i)) (fun i => factor d (b i)), Nat.mul_assoc]

-- The active grades are (1,0), (1,1), (2,1). The other three
-- grades have no endpoint of bound one and contribute the same weight.
private def weight (x y z : Nat) (a : D) : Nat :=
  match a.get 0, a.get 1 with
  | .once, .none => x
  | .once, .once => y
  | .many, .once => z
  | _, _ => 1

/-- Add a labelled vertex. Each existing endpoint of the same active
channel gives a factor of two, or three when both channels match. -/
def recurrence : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n+1, x, y, z =>
    3 * recurrence n x y z +
    x * recurrence n (x*2) (y*2) z +
    y * recurrence n (x*2) (y*3) (z*2) +
    z * recurrence n x (y*2) (z*2)

private theorem mass_eq (n x y z : Nat) :
    mass n (weight x y z) = recurrence n x y z := by
  induction n generalizing x y z with
  | zero => rfl
  | succ n ih =>
    let w := weight x y z
    have step (d : D) : (fun a => w a * factor d a) =
        weight (x * factor d (pair 1 0 (by decide))) (y * factor d 1)
          (z * factor d (pair .many 1 (by decide))) := by
      funext a
      have ha := all_grades a
      simp only [grades,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · change 1 * factor d 0 = 1
        simp [factor,show rank ((0 : D).get 0) = 0 from rfl,
          show rank ((0 : D).get 1) = 0 from rfl]
      · rfl
      · rfl
      · change 1 * factor d (pair .many 0 (by decide)) = 1
        simp [factor,pair,rank,show (0 : Q) = .none from rfl]
      · rfl
      · change 1 * factor d (pair .many .many (by decide)) = 1
        simp [factor,pair,rank]
    change mass (n+1) w = _
    rw [mass_step, recurrence]
    simp only [step, ih, grades, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 1 * recurrence n (x*1) (y*1) (z*1) +
      (x * recurrence n (x*2) (y*2) (z*1) +
      (y * recurrence n (x*2) (y*3) (z*2) +
      (1 * recurrence n (x*1) (y*1) (z*1) +
      (z * recurrence n (x*1) (y*2) (z*2) +
      (1 * recurrence n (x*1) (y*1) (z*1) + 0))))) = _
    simp only [Nat.mul_one, Nat.one_mul]
    omega

theorem formula (n : Nat) : closedCount n = recurrence n 1 1 1 := by
  rw [← mass_eq]
  have one (a : D) : weight 1 1 1 a = 1 := by unfold weight; split <;> rfl
  have ones (l : List (Fin n)) : (l.map fun _ => 1 : List Nat).prod = 1 := by
    induction l <;> simp_all
  simp only [mass,one,ones,Nat.one_mul,closedCount]

theorem values : closedCount 2 + 1 = 45 ∧ closedCount 3 + 1 = 461 ∧
    closedCount 4 + 1 = 9009 := by
  simp only [formula]
  decide +kernel

end YutaUsage.Correlation.Count
