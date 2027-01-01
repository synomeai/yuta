import research.CoGeneration.Shared

/-! What arithmetic is forced by which observations? The primitive
operations on lists are juxtaposition and replacing each occurrence. -/
namespace CoGeneration.Usage
open Wiring CompositionOrigin.Incidence

variable {A B : Type}

theorem priceUnique (c : A → Nat) (f : List A → Nat) :
    (f [] = 0 ∧ ∀ a l, f (a::l) = c a + f l) ↔ f = bill c := by
  constructor
  · rintro ⟨z,k⟩
    funext l
    induction l with
    | nil => exact z
    | cons x l ih => rw [k,ih]; rfl
  · rintro rfl; exact ⟨rfl,fun _ _ => rfl⟩

theorem counts [DecidableEq A] (xs : List A) (a : A) :
    load xs a = xs.count a := by
  unfold load
  induction xs with
  | nil => rfl
  | cons x l ih => simp [bill,unitAt,ih,List.count_cons,Nat.add_comm]

theorem budgets [DecidableEq A] (x y : List A) :
    row Wiring.fits x = row Wiring.fits y ↔ x.Perm y := by
  rw [rows,replacement,replacement,List.perm_iff_count]
  simp only [counts]
  exact ⟨fun h i => Nat.le_antisymm (h.2 i) (h.1 i),
    fun h => ⟨fun i => Nat.le_of_eq (h i).symm,fun i => Nat.le_of_eq (h i)⟩⟩

theorem prices [DecidableEq A] (x y : List A) :
    (∀ c, bill c x = bill c y) ↔ row Wiring.fits x = row Wiring.fits y := by
  rw [budgets]
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro i
    rw [← counts,← counts]
    exact h (unitAt i)
  · exact fun h c => perm c h

theorem substitute [DecidableEq A] [DecidableEq B] {x y : List A} {f g : A → List B}
    (a : row Wiring.fits x = row Wiring.fits y) (b : ∀ i, row Wiring.fits (f i) = row Wiring.fits (g i)) :
    row Wiring.fits (x.flatMap f) = row Wiring.fits (y.flatMap g) := by
  apply (prices ..).mp
  intro c
  have k : (fun i => bill c (f i)) = (fun i => bill c (g i)) :=
    funext fun i => (prices ..).mpr (b i) c
  rw [splice,splice,k]
  exact (prices ..).mpr a _

/-- Existence and uniqueness of the arithmetic induced on the quotient
of one-colour occurrences. No multiplication axiom on syntax. -/
def product (x y : List Unit) := x.flatMap (fun _ => y)

theorem times (x y : List Unit) : (product x y).length = x.length * y.length := by
  unfold product
  induction x with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem forced (plus mul : Nat → Nat → Nat) :
    (∀ x y : List Unit, (x ++ y).length = plus x.length y.length ∧
      (product x y).length = mul x.length y.length) ↔
    plus = Nat.add ∧ mul = Nat.mul := by
  constructor
  · intro e
    have h (m n : Nat) := e (List.replicate m ()) (List.replicate n ())
    simp only [List.length_append,times,List.length_replicate] at h
    exact ⟨funext fun m => funext fun n => (h m n).1.symm,
      funext fun m => funext fun n => (h m n).2.symm⟩
  · rintro ⟨rfl,rfl⟩ x y; exact ⟨List.length_append,times x y⟩

theorem byLength (x y : List Unit) : x.length = y.length → x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp
  | cons a l ih =>
    cases y with
    | nil => simp
    | cons b k =>
      intro e
      exact congrArg (List.cons a) (ih k (Nat.succ.inj e))

/-- The laws hold already for one-colour lists. -/
theorem laws (x y z : List Unit) :
    product x [()] = x ∧ product [()] x = x ∧ product x [] = [] ∧
    product x y = product y x ∧ product (product x y) z = product x (product y z) ∧
    product x (y ++ z) = product x y ++ product x z ∧
    product (x ++ y) z = product x z ++ product y z := by
  repeat' first | apply And.intro | apply byLength
  all_goals simp [times,Nat.mul_comm,Nat.mul_assoc,Nat.add_mul,Nat.mul_add]

/-- If the observer sees presence alone, identical constructors yield
idempotent addition and multiplication on booleans instead. -/
def present (x : List Unit) := decide (0 < x.length)

theorem coarse (x y : List Unit) :
    present (x ++ y) = (present x || present y) ∧
    present (product x y) = (present x && present y) := by
  simp only [present,times,List.length_append]
  cases x.length <;> cases y.length <;> simp <;> omega

theorem orderLoss :
    ([true,false] : List Bool).Perm [false,true] ∧
    [true,false] ≠ [false,true] := ⟨List.Perm.swap ..,by decide⟩

/-- Even arbitrary scalar rankings cannot recover inclusion of
all stock tests by numerical comparison for two independent colours. -/
theorem noScalar :
    ¬ ∃ score : List Bool → Nat, ∀ x y,
      le Wiring.fits x y ↔ score y ≤ score x := by
  rintro ⟨score,h⟩
  have bad (a b : Bool) (ne : a ≠ b) : ¬ le Wiring.fits [a] [b] := by
    intro e
    have k := (replacement ..).mp e b
    simp [counts,ne] at k
  rcases Nat.le_total (score [true]) (score [false]) with e|e
  · exact bad false true (by decide) ((h ..).mpr e)
  · exact bad true false (by decide) ((h ..).mpr e)

/-- All finite resource substitutions act on the budget quotient. The
matrix entry is the number of calls to b in the expansion of one a. -/
theorem matrix [DecidableEq B] (x : List A) (f : A → List B) (b : B) :
    load (x.flatMap f) b = bill (fun a => load (f a) b) x :=
  splice (unitAt b) f x

/-- Each repeated request has a unique additive price. -/
theorem uniform (c : A → Nat) (a : A) (n : Nat) :
    bill c (List.replicate n a) = n * c a := by
  induction n with
  | zero => simp [bill]
  | succ n ih => rw [List.replicate_succ,bill,ih,Nat.succ_mul,Nat.add_comm]

end CoGeneration.Usage
