import Yuta.Kernel_B64D_Representation
import Yuta.Kernel_History

/-! UK-H68. One abstract state sort, a total transition and a visible output.
The carrier types of the two implementations need not coincide. -/
namespace Yuta.Foundation.PublicSame
variable {X Y A O : Type}

export B64D (Machine Representation)

variable (m : Machine X A O) (n : Machine Y A O)

def Agree (x : X) (y : Y) :=
  ∀ w : List A, m.view (w.foldl m.step x) = n.view (w.foldl n.step y)

def next : X ⊕ Y → A → Option (X ⊕ Y)
  | .inl x,a => some (.inl (m.step x a))
  | .inr y,a => some (.inr (n.step y a))

def view := Sum.elim m.view n.view
abbrev system := History.model (view m n) (next m n)

theorem same {x : X} {y : Y} :
    Same (system m n) (.inl x) (.inr y) ↔ Agree m n x y := by
  rw [← saved, History.test]
  have run {Z : Type} (i : Z → X ⊕ Y) (step : Z → A → Z)
      (h : ∀ z a, next m n (i z) a = some (i (step z a))) (z : Z) (w : List A) :
      History.ask (view m n) (next m n) (i z) w = some (view m n (i (w.foldl step z))) := by
    induction w generalizing z with
    | nil => rfl
    | cons a w ih => rw [History.ask, h]; exact ih (step z a)
  unfold Agree
  apply forall_congr'
  intro w
  rw [run Sum.inl m.step (fun _ _ => rfl), run Sum.inr n.step (fun _ _ => rfl),
    Option.some.injEq]
  rfl

/-- Starting at any pair turns agreement into the usual representation criterion. -/
theorem agree_iff (x : X) (y : Y) :
    Agree m n x y ↔ Nonempty (B64D.Representation {m with start := x} {n with start := y}) :=
  (B64D.exactCriterion {m with start := x} {n with start := y}).symm

theorem greatest {R} (h : B64D.Laws m n R) {x y} (p : R x y) : Agree m n x y :=
  fun w => h.see (h.history p w).1

theorem agreeLaws (i : Agree m n m.start n.start) : B64D.Laws m n (Agree m n) :=
  ⟨i,fun h a w => h (a::w),fun h => h []⟩

/-- Migration adds a requirement for every old state, including unreachable ones. -/
def Possible := ∃ (f : X → Y) (c : Representation m n), ∀ x, c.val x (f x)

theorem fixed (f : X → Y) :
    (∃ c : Representation m n, ∀ x, c.val x (f x)) ↔
    Agree m n m.start n.start ∧ ∀ x, Agree m n x (f x) := by
  constructor
  · rintro ⟨⟨R,h⟩,move⟩
    exact ⟨greatest m n h h.init,fun x => greatest m n h (move x)⟩
  · rintro ⟨i,t⟩
    exact ⟨⟨_,agreeLaws m n i⟩,t⟩

theorem possible :
    Possible m n ↔ Agree m n m.start n.start ∧ ∀ x, ∃ y, Agree m n x y := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨i,t⟩ := (fixed m n f).mp h
    exact ⟨i,fun x => ⟨_,t x⟩⟩
  · rintro ⟨i,t⟩
    exact ⟨_,(fixed m n (fun x => Classical.choose (t x))).mpr
      ⟨i,fun x => Classical.choose_spec (t x)⟩⟩

theorem reachable (cover : ∀ x, ∃ w : List A, w.foldl m.step m.start = x) :
    Possible m n ↔ Agree m n m.start n.start := by
  rw [possible]
  refine ⟨And.left,fun i => ⟨i,?_⟩⟩
  intro x
  obtain ⟨w,rfl⟩ := cover x
  exact ⟨_,((agreeLaws m n i).history i w).1⟩

structure Enum (X : Type) where
  vals : List X
  full : ∀ x, x ∈ vals

variable [DecidableEq X] [DecidableEq Y] [DecidableEq O]
variable (letters : Enum A)

def good (r : List (X × Y)) (p : X × Y) : Bool :=
  decide (m.view p.1 = n.view p.2) &&
    letters.vals.all fun a => decide ((m.step p.1 a,n.step p.2 a) ∈ r)

theorem good_iff (r : List (X × Y)) (x y) :
    good m n letters r (x,y) = true ↔ m.view x = n.view y ∧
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
      ⟨h [],fun a => all _ _ (fun w => h (a::w))⟩⟩
  | case2 r t ge =>
    rw [refinePairs]; dsimp only; rw [dite_eq_right ge]
    have sub : t.Sublist r := List.filter_sublist
    have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt ge))
    have ok {x y} (p : (x,y) ∈ r) := (good_iff m n letters r x y).mp
      (List.mem_filter.mp (show (x,y) ∈ t from eq.symm ▸ p)).2
    intro x y
    refine ⟨fun p => (agree_iff m n x y).mpr ?_,all x y⟩
    exact ⟨⟨fun a b => (a,b) ∈ r,p,fun q => (ok q).2,fun q => (ok q).1⟩⟩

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
  simp only [check,same,possible,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,mem,xs.full,ys.full,true_and,true_implies,and_self,iff_self]

def checkMove (f : X → Y) : Bool :=
  let r := pairs m n letters xs ys
  decide ((m.start,n.start) ∈ r) && xs.vals.all fun x => decide ((x,f x) ∈ r)

theorem move_iff (f : X → Y) :
    checkMove m n letters xs ys f = true ↔ ∃ c : Representation m n, ∀ x, c.val x (f x) := by
  simp only [checkMove,fixed,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,mem,xs.full,true_implies]

def checkWitness (f : X → Y) (r : List (X × Y)) : Bool :=
  decide ((m.start,n.start) ∈ r) && (xs.vals.all fun x => decide ((x,f x) ∈ r)) &&
    r.all (good m n letters r)

theorem witness_iff (f : X → Y) (r : List (X × Y)) :
    checkWitness m n letters xs f r = true ↔
    B64D.Laws m n (fun x y => (x,y) ∈ r) ∧ ∀ x, (x,f x) ∈ r := by
  simp only [checkWitness,Bool.and_eq_true,List.all_eq_true,Prod.forall,good_iff,
    decide_eq_true_eq,xs.full,true_implies]
  constructor
  · rintro ⟨⟨i,t⟩,h⟩
    exact ⟨⟨i,fun p => (h _ _ p).2,fun p => (h _ _ p).1⟩,t⟩
  · rintro ⟨h,t⟩
    exact ⟨⟨h.init,t⟩,fun _ _ p => ⟨h.see p,h.keep p⟩⟩

end Yuta.Foundation.PublicSame
