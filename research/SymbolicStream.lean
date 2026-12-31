import Std

/-! B3.2i. Count ordered occurrences (not necessarily adjacent).
Patterns are finite. Inputs and counter values are unbounded. -/
namespace SymbolicStream
variable {A : Type} [DecidableEq A]

def hits : List A → List A → Nat
  | [],_ => 1
  | _::_,[] => 0
  | a::p,x::xs => hits (a::p) xs + if a = x then hits p xs else 0
termination_by structural _ xs => xs

-- A finite sum over all cuts of p. The left function is shifted by
-- one constructor, so this is executable without enumerating inputs.
def cuts : List A → (List A → Nat) → (List A → Nat) → Nat
  | [],f,g => f [] * g []
  | a::p,f,g => f [] * g (a::p) + cuts p (fun q => f (a::q)) g

omit [DecidableEq A] in
theorem linear (p : List A) (f h g : List A → Nat) :
    cuts p (fun q => f q + h q) g = cuts p f g + cuts p h g := by
  induction p generalizing f h with
  | nil => simp [cuts,Nat.add_mul]
  | cons x xs ih =>
    rw [cuts,cuts,cuts,ih (fun q => f (x::q)) (fun q => h (x::q)),Nat.add_mul]
    omega

omit [DecidableEq A] in
theorem vanish (p : List A) (g : List A → Nat) :
    cuts p (fun _ => 0) g = 0 := by
  induction p <;> simp_all [cuts]

theorem append (p xs ys : List A) :
    hits p (xs++ys) = cuts p (fun u => hits u xs) (fun v => hits v ys) := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | nil => simp [hits,cuts]
    | cons a p =>
      rw [cuts,show (fun q => hits (a::q) []) = (fun _ => 0) by funext; rw [hits],vanish]
      simp [hits]
  | cons x xs ih =>
    cases p with
    | nil => simp [cuts,hits]
    | cons a p =>
      rw [List.cons_append,hits,ih,ih,cuts,cuts]
      have h : (fun q => hits (a::q) (x::xs)) =
          (fun q => hits (a::q) xs + if a = x then hits q xs else 0) := by
        funext; rw [hits]
      rw [h,linear]
      by_cases e : a = x
      · simp [e,hits,Nat.add_assoc]
      · simp [e,hits,vanish]

private theorem hits_snoc_nil (p : List A) (a : A) : hits (p ++ [a]) [] = 0 := by
  cases p <;> simp [hits]

theorem snoc (p : List A) (a : A) (xs : List A) (x : A) :
    hits (p++[a]) (xs++[x]) = hits (p++[a]) xs + if a = x then hits p xs else 0 := by
  induction xs generalizing p with
  | nil => cases p <;> simp [hits,hits_snoc_nil]
  | cons y ys ih =>
    have eq := ih p
    cases p with
    | nil =>
      simp only [List.nil_append,hits,List.cons_append] at eq ⊢
      omega
    | cons z p =>
      have tail := ih p
      simp only [List.cons_append,hits] at eq ⊢
      rw [eq,tail]; split <;> split <;> omega

-- Left and right recursion share the same transition theorem after
-- reversal. The reversal is logical and need not be materialized.
theorem reverse (p xs : List A) :
    hits p.reverse xs.reverse = hits p xs := by
  induction xs generalizing p with
  | nil => cases p <;> simp [hits,hits_snoc_nil]
  | cons x xs ih =>
    cases p with
    | nil => simp [hits]
    | cons a p =>
      rw [List.reverse_cons,List.reverse_cons,snoc,hits,ih,← List.reverse_cons,ih]

variable {S : Type}
omit [DecidableEq A] in
theorem certify (update : S → A → S) (view : List A → S)
    (step : ∀ p a, update (view p) a = view (p++[a]))
    (p xs : List A) :
    xs.foldl update (view p) = view (p ++ xs) := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,step,ih]; simp

omit [DecidableEq A] in
theorem congruent (update : S → A → S) (view : List A → S)
    (step : ∀ p a, update (view p) a = view (p++[a]))
    {p q} (e : view p = view q) (t : List A) :
    view (p++t) = view (q++t) := by
  rw [← certify update view step, ← certify update view step, e]

-- A sum of pattern counts. Keep multiplicity; for mixed lengths, the
-- empty pattern contributes a constant and is never a live register.
def score (ps : List (List A)) (xs : List A) :=
  (ps.map (fun p => hits p xs)).sum

def part (a : A) (ps : List (List A)) :=
  ps.filterMap fun p => match p.reverse with
    | [] => none
    | b::q => if b = a then some q.reverse else none

theorem delta (ps : List (List A)) (xs : List A) (a : A) :
    score ps (xs++[a]) = score ps xs + score (part a ps) xs := by
  induction ps with
  | nil => simp [score,part]
  | cons p ps ih =>
    cases eq : p.reverse with
    | nil =>
      have h := List.reverse_eq_nil_iff.mp eq
      subst p
      simp only [score,part,hits,List.map_cons,List.sum_cons,List.filterMap_cons,List.reverse_nil] at ih ⊢
      omega
    | cons b q =>
      have h : p = q.reverse ++ [b] := by simpa using congrArg List.reverse eq
      unfold score part at *
      rw [List.filterMap_cons,eq]
      by_cases e : b = a <;>
        simp only [List.map_cons,List.sum_cons,ite_true,ite_false,e] <;>
        rw [h,snoc] <;> simp only [e,ite_true,ite_false] <;> omega

def Future (ps : List (List A)) (p q : List A) :=
  ∀ t, score ps (p++t) = score ps (q++t)

-- A pair of histories giving the same future answers must also give the
-- same answers for every derived sum. This supplies separating contexts.
theorem forced (ps : List (List A)) {p q : List A} (h : Future ps p q) (a : A) :
    Future (part a ps) p q := by
  intro t
  have e := h (t++[a])
  rw [← List.append_assoc,← List.append_assoc,delta,delta,h t] at e
  exact Nat.add_left_cancel e

theorem now (ps : List (List A)) {p q : List A} (h : Future ps p q) :
    score ps p = score ps q := by simpa using h []

/-- The first register is the requested score. The other two count
patterns left after removing specified suffix letters, last letter first. -/
structure Registers where
  value : Nat
  first : Nat
  second : Nat

def derived (ps : List (List A)) (suffix : List A) :=
  suffix.foldl (fun qs a => part a qs) ps

def registers (ps : List (List A)) (u v : List A) (p : List A) : Registers :=
  ⟨score ps p, score (derived ps u) p, score (derived ps v) p⟩

theorem forcedSuffix (ps : List (List A)) {p q : List A} (h : Future ps p q) (w : List A) :
    Future (derived ps w) p q := by
  induction w generalizing ps with
  | nil => exact h
  | cons a w ih => exact ih _ (forced _ h a)

/-- The update law makes the registers sufficient. Each field is forced
by the observations, so the representation is also necessary. -/
theorem registers_exact (ps : List (List A)) (u v : List A)
    (update : Registers → A → Registers)
    (step : ∀ p a, update (registers ps u v p) a = registers ps u v (p ++ [a]))
    (p q : List A) : registers ps u v p = registers ps u v q ↔ Future ps p q := by
  constructor
  · exact fun h t => congrArg Registers.value (congruent update _ step h t)
  · intro h
    rw [registers,registers,now _ h,now _ (forcedSuffix ps h u),now _ (forcedSuffix ps h v)]

theorem mirror (ps : List (List A)) (xs : List A) :
    score (ps.map List.reverse) xs.reverse = score ps xs := by
  simp [score,Function.comp_def,reverse]

inductive Tree (A : Type) where
  | leaf (xs : List A)
  | fork (l r : Tree A)

def flat : Tree A → List A
  | .leaf xs => xs
  | .fork l r => flat l ++ flat r

def reduce (view : List A → S) (merge : S → S → S) : Tree A → S
  | .leaf xs => view xs
  | .fork l r => merge (reduce view merge l) (reduce view merge r)

omit [DecidableEq A] in
theorem treeCorrect (view : List A → S) (merge : S → S → S)
    (law : ∀ p q, merge (view p) (view q) = view (p++q)) (t : Tree A) :
    reduce view merge t = view (flat t) := by
  induction t <;> simp_all [reduce,flat]

end SymbolicStream
