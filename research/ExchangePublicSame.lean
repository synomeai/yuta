import research.PrinciplesRulesSource

/-! UK-H68. One abstract state sort, a total transition and a visible output.
The carrier types of the two implementations need not coincide. -/
namespace Yuta.Foundation.PublicSame
variable {X Y A O : Type}

structure Machine (X A O : Type) where
  start : X
  step : X → A → X
  out : X → O

variable (m : Machine X A O) (n : Machine Y A O)

def Agree (x : X) (y : Y) :=
  ∀ w : List A, m.out (w.foldl m.step x) = n.out (w.foldl n.step y)

def next : X ⊕ Y → A → Option (X ⊕ Y)
  | .inl x,a => some (.inl (m.step x a))
  | .inr y,a => some (.inr (n.step y a))

def view := Sum.elim m.out n.out
abbrev system := History.model (view m n) (next m n)

theorem same {x : X} {y : Y} :
    Same (system m n) (.inl x) (.inr y) ↔ Agree m n x y := by
  rw [← saved, History.test]
  have left (v : X) (w : List A) :
      History.ask (view m n) (next m n) (.inl v) w = some (m.out (w.foldl m.step v)) := by
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => exact ih (m.step v a)
  have right (v : Y) (w : List A) :
      History.ask (view m n) (next m n) (.inr v) w = some (n.out (w.foldl n.step v)) := by
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => exact ih (n.step v a)
  simp only [left,right,Option.some.injEq,Agree]

structure Closed (R : X → Y → Prop) : Prop where
  out : ∀ {x y}, R x y → m.out x = n.out y
  step : ∀ {x y}, R x y → ∀ a, R (m.step x a) (n.step y a)

theorem greatest {R} (h : Closed m n R) {x y} (p : R x y) : Agree m n x y := by
  intro w
  induction w generalizing x y with
  | nil => exact h.out p
  | cons a w ih => exact ih (h.step p a)

theorem closed : Closed m n (Agree m n) :=
  ⟨fun h => h [],fun h a w => h (a::w)⟩

/-- The four obligations of Exchange for M, interpreted on total tables. -/
structure Exchange (f : X → Y) (R : X → Y → Prop) : Prop extends Closed m n R where
  begin : R m.start n.start
  moved : ∀ x, R x (f x)

def Initial := Agree m n m.start n.start
def Possible := ∃ f R, Exchange m n f R

theorem fixed (f : X → Y) :
    (∃ R, Exchange m n f R) ↔ Initial m n ∧ ∀ x, Agree m n x (f x) := by
  constructor
  · rintro ⟨R,h⟩
    exact ⟨greatest m n h.toClosed h.begin,fun x => greatest m n h.toClosed (h.moved x)⟩
  · rintro ⟨i,t⟩
    exact ⟨_,closed m n,i,t⟩

theorem possible :
    Possible m n ↔ Initial m n ∧ ∀ x, ∃ y, Agree m n x y := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨i,t⟩ := (fixed m n f).mp h
    exact ⟨i,fun x => ⟨_,t x⟩⟩
  · rintro ⟨i,t⟩
    exact ⟨_,(fixed m n (fun x => Classical.choose (t x))).mpr
      ⟨i,fun x => Classical.choose_spec (t x)⟩⟩

theorem reachable (cover : ∀ x, ∃ w : List A, w.foldl m.step m.start = x) :
    Possible m n ↔ Initial m n := by
  rw [possible]
  refine ⟨And.left,fun i => ⟨i,?_⟩⟩
  intro x
  obtain ⟨w,rfl⟩ := cover x
  refine ⟨w.foldl n.step n.start,fun t => ?_⟩
  simpa only [List.foldl_append] using i (w ++ t)

structure Enum (X : Type) where
  vals : List X
  full : ∀ x, x ∈ vals

variable [DecidableEq X] [DecidableEq Y] [DecidableEq O]
variable (letters : Enum A)

def good (r : List (X × Y)) (p : X × Y) : Bool :=
  decide (m.out p.1 = n.out p.2) &&
    letters.vals.all fun a => decide ((m.step p.1 a,n.step p.2 a) ∈ r)

theorem good_iff (r : List (X × Y)) (x y) :
    good m n letters r (x,y) = true ↔ m.out x = n.out y ∧
      ∀ a, (m.step x a,n.step y a) ∈ r := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,letters.full,true_implies]

def prune (r : List (X × Y)) := r.filter (good m n letters r)

/-- Strict deletion, no guessed depth. -/
def refinePairs (r : List (X × Y)) : List (X × Y) :=
  let t := prune m n letters r
  if _h : t.length < r.length then refinePairs t else r
termination_by r.length
decreasing_by exact _h

theorem exactPairs (r : List (X × Y)) (all : ∀ x y, Agree m n x y → (x,y) ∈ r) :
    ∀ x y, (x,y) ∈ refinePairs m n letters r ↔ Agree m n x y := by
  induction r using refinePairs.induct m n letters with
  | case1 r t lt ih =>
    rw [refinePairs]; dsimp only; rw [dite_eq_left lt]
    apply ih
    intro x y h
    exact List.mem_filter.mpr ⟨all x y h,(good_iff m n letters r x y).mpr
      ⟨h [],fun a => all _ _ ((closed m n).step h a)⟩⟩
  | case2 r t ge =>
    rw [refinePairs]; dsimp only; rw [dite_eq_right ge]
    have sub : t.Sublist r := List.filter_sublist
    have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt ge))
    have ok {x y} (p : (x,y) ∈ r) := (good_iff m n letters r x y).mp
      (List.mem_filter.mp (show (x,y) ∈ t from eq.symm ▸ p)).2
    have h : Closed m n (fun x y => (x,y) ∈ r) :=
      ⟨fun p => (ok p).1,fun p => (ok p).2⟩
    exact fun x y => ⟨greatest m n h,all x y⟩

variable (xs : Enum X) (ys : Enum Y)
def pairs := refinePairs m n letters (xs.vals.flatMap fun x => ys.vals.map (x,·))

theorem mem (x y) : (x,y) ∈ pairs m n letters xs ys ↔ Agree m n x y := by
  apply exactPairs
  intro a b _
  exact List.mem_flatMap.mpr ⟨a,xs.full a,List.mem_map.mpr ⟨b,ys.full b,rfl⟩⟩

def check : Bool × Bool :=
  let r := pairs m n letters xs ys
  let i := decide ((m.start,n.start) ∈ r)
  (i,i && xs.vals.all fun x => ys.vals.any fun y => decide ((x,y) ∈ r))

theorem correct :
    ((check m n letters xs ys).1 = true ↔ Same (system m n) (.inl m.start) (.inr n.start)) ∧
    ((check m n letters xs ys).2 = true ↔ Possible m n) := by
  simp only [check,same,possible,Initial,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,mem,xs.full,ys.full,true_and,true_implies,and_self,iff_self]

def checkMove (f : X → Y) : Bool :=
  let r := pairs m n letters xs ys
  decide ((m.start,n.start) ∈ r) && xs.vals.all fun x => decide ((x,f x) ∈ r)

theorem move_iff (f : X → Y) :
    checkMove m n letters xs ys f = true ↔ ∃ R, Exchange m n f R := by
  simp only [checkMove,fixed,Initial,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,mem,xs.full,true_implies]

def checkWitness (f : X → Y) (r : List (X × Y)) : Bool :=
  decide ((m.start,n.start) ∈ r) && (xs.vals.all fun x => decide ((x,f x) ∈ r)) &&
    r.all (good m n letters r)

theorem witness_iff (f : X → Y) (r : List (X × Y)) :
    checkWitness m n letters xs f r = true ↔ Exchange m n f (fun x y => (x,y) ∈ r) := by
  simp only [checkWitness,Bool.and_eq_true,List.all_eq_true,Prod.forall,good_iff,
    decide_eq_true_eq,xs.full,true_implies]
  constructor
  · rintro ⟨⟨i,t⟩,h⟩
    exact ⟨⟨fun p => (h _ _ p).1,fun p => (h _ _ p).2⟩,i,t⟩
  · intro h
    exact ⟨⟨h.begin,h.moved⟩,fun _ _ p => ⟨h.out p,h.step p⟩⟩

end Yuta.Foundation.PublicSame
