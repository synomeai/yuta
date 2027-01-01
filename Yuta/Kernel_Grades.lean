import Init

/-! Ordered usage grades, shared by every kernel and independent of the substitution machinery. -/
namespace YutaUsage

-- Counts, not permissions: many means at least two occurrences.
inductive Q where
  | none | once | many
  deriving DecidableEq, Repr

instance : Zero Q := ⟨.none⟩
instance : One Q := ⟨.once⟩
instance : Add Q := ⟨fun a b => match a,b with
  | .none,x | x,.none => x
  | _,_ => .many⟩
instance : Mul Q := ⟨fun a b => match a,b with
  | .none,_ | _,.none => .none
  | .once,x | x,.once => x
  | .many,.many => .many⟩

class Rig (R : Type) extends Zero R, One R, Add R, Mul R where
  za : ∀ a : R, 0 + a = a
  ac : ∀ a b : R, a + b = b + a
  aa : ∀ a b c : R, (a + b) + c = a + (b + c)
  zm : ∀ a : R, 0 * a = 0
  om : ∀ a : R, 1 * a = a
  mc : ∀ a b : R, a * b = b * a
  ma : ∀ a b c : R, (a * b) * c = a * (b * c)
  dist : ∀ a b c : R, a * (b + c) = a * b + a * c

theorem Rig.az {R : Type} [Rig R] (a : R) : a + 0 = a := (Rig.ac _ _).trans (Rig.za _)

instance : Rig Q where
  za := by intro a; cases a <;> rfl
  ac := by intro a b; cases a <;> cases b <;> rfl
  aa := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zm := by intro a; cases a <;> rfl
  om := by intro a; cases a <;> rfl
  mc := by intro a b; cases a <;> cases b <;> rfl
  ma := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  dist := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- The usage semiring distinguishes zero, one, and two or more uses. -/
def clip : Nat → Q
  | 0 => .none
  | 1 => .once
  | _ => .many

theorem clip_one (n : Nat) : clip n = 1 ↔ n = 1 := by
  match n with | 0 | 1 | _+2 => simp [clip] <;> decide

def rank : Q → Nat | .none => 0 | .once => 1 | .many => 2

theorem rank_add (a b : Q) : rank (a+b) = min 2 (rank a + rank b) := by
  cases a <;> cases b <;> rfl

theorem rank_mul (a b : Q) : rank (a*b) = min 2 (rank a * rank b) := by
  cases a <;> cases b <;> rfl

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

theorem rank_le (x : Q) : rank x ≤ 2 := by cases x <;> decide

theorem addMono (a b c d : Q) (h : rank a ≤ rank b) (k : rank c ≤ rank d) :
    rank (a+c) ≤ rank (b+d) := by
  rw [rank_add,rank_add]
  exact Nat.le_min.mpr ⟨Nat.min_le_left ..,Nat.le_trans (Nat.min_le_right ..) (Nat.add_le_add h k)⟩

theorem mulMono (a b c d : Q) (h : rank a ≤ rank b) (k : rank c ≤ rank d) :
    rank (a*c) ≤ rank (b*d) := by
  rw [rank_mul,rank_mul]
  exact Nat.le_min.mpr ⟨Nat.min_le_left ..,Nat.le_trans (Nat.min_le_right ..) (Nat.mul_le_mul h k)⟩

theorem Q.mul_once {x y : Q} (h : x * y = .once) : x = .once ∧ y = .once := by
  revert h
  cases x <;> cases y <;> decide

theorem Q.nonzero {x y : Q} (h : rank x ≤ rank y) (n : x ≠ 0) : y ≠ 0 :=
  fun e => n (rank_injective (Nat.le_antisymm (e ▸ h : rank x ≤ rank 0) (Nat.zero_le _)))

theorem Q.le_add (x y : Q) : rank x ≤ rank (x+y) := by
  rw [rank_add]
  exact Nat.le_min.mpr ⟨rank_le _,Nat.le_add_right ..⟩

theorem Q.le_mul {x : Q} (n : x ≠ 0) (y : Q) : rank y ≤ rank (x*y) := by
  have h : rank 1 ≤ rank x := by cases x <;> first | decide | contradiction
  simpa only [Rig.om] using mulMono 1 x y y h (Nat.le_refl _)

-- Channels ordered from broadest to narrowest. D has two (logical,
-- runtime).
structure Grade (n : Nat) where
  get : Fin n → Q
  ordered : ∀ i j, i ≤ j → rank (get j) ≤ rank (get i)

variable {n : Nat}

theorem Grade.ext {a b : Grade n} (h : ∀ i, a.get i = b.get i) : a = b := by
  cases a; cases b; congr; exact funext h

instance : Zero (Grade n) := ⟨⟨fun _ => 0,fun _ _ _ => Nat.le_refl _⟩⟩
instance : One (Grade n) := ⟨⟨fun _ => 1,fun _ _ _ => Nat.le_refl _⟩⟩
instance : Add (Grade n) := ⟨fun a b => ⟨fun i => a.get i + b.get i,
  fun i j h => addMono _ _ _ _ (a.ordered i j h) (b.ordered i j h)⟩⟩
instance : Mul (Grade n) := ⟨fun a b => ⟨fun i => a.get i * b.get i,
  fun i j h => mulMono _ _ _ _ (a.ordered i j h) (b.ordered i j h)⟩⟩

instance : Rig (Grade n) where
  za := fun a => Grade.ext fun i => Rig.za (a.get i)
  ac := fun a b => Grade.ext fun i => Rig.ac (a.get i) (b.get i)
  aa := fun a b c => Grade.ext fun i => Rig.aa (a.get i) (b.get i) (c.get i)
  zm := fun a => Grade.ext fun i => Rig.zm (a.get i)
  om := fun a => Grade.ext fun i => Rig.om (a.get i)
  mc := fun a b => Grade.ext fun i => Rig.mc (a.get i) (b.get i)
  ma := fun a b c => Grade.ext fun i => Rig.ma (a.get i) (b.get i) (c.get i)
  dist := fun a b c => Grade.ext fun i => Rig.dist (a.get i) (b.get i) (c.get i)

abbrev D := Grade 2

def pair (l r : Q) (ok : rank r ≤ rank l) : D :=
  ⟨fun i => if i.val = 0 then l else r, by
    intro i j h
    split <;> split <;> omega⟩

theorem six (d : D) :
    (d.get 0,d.get 1) ∈ ([(0,0),(1,0),(1,1),(.many,0),(.many,1),(.many,.many)] : List (Q × Q)) := by
  have h := d.ordered 0 1 (by decide)
  generalize d.get 0 = a at *
  generalize d.get 1 = b at *
  cases a <;> cases b <;> first | decide | contradiction

theorem pairEta (d : D) : pair (d.get 0) (d.get 1) (d.ordered 0 1 (by decide)) = d := by
  apply Grade.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

end YutaUsage
