import Std

/-! B3.2l. The mathematical contract for propagators. No finiteness assumption
for preservation. Quiescence has to be established separately. -/
namespace Propagation
variable {I V : Type}
abbrev Box (I V : Type) := I → V → Prop
def Inside (d : Box I V) (x : I → V) := ∀ i, d i (x i)
def Sub (a b : Box I V) := ∀ i v, a i v → b i v

-- x describes a whole assignment. A local predicate may ignore most slots.
def narrow (r : (I → V) → Prop) (d : Box I V) : Box I V :=
  fun i v => ∃ x, Inside d x ∧ r x ∧ x i = v

theorem decreases (r : (I → V) → Prop) (d : Box I V) : Sub (narrow r d) d := by
  rintro i _ ⟨x,h,_,rfl⟩
  exact h i

theorem monotone (r : (I → V) → Prop) {a b : Box I V} (h : Sub a b) :
    Sub (narrow r a) (narrow r b) := by
  rintro i _ ⟨x,p,q,rfl⟩
  exact ⟨x,fun j => h j _ (p j),q,rfl⟩

variable {G : (I → V) → Prop}
structure Rule (G : (I → V) → Prop) where
  step : Box I V → Box I V
  shrink : ∀ d, Sub (step d) d
  mono : ∀ {a b}, Sub a b → Sub (step a) (step b)
  safe : ∀ d x, G x → Inside d x → Inside (step d) x

def localRule (r : (I → V) → Prop) (h : ∀ x, G x → r x) : Rule G :=
  ⟨narrow r,decreases r,monotone r,fun _ x g p _ => ⟨x,p,h x g,rfl⟩⟩

def run (d : Box I V) (steps : List (Rule G)) := steps.foldl (fun a r => r.step a) d

theorem preserve (rs : List (Rule G)) (d : Box I V) (x : I → V) (h : G x) :
    Inside (run d rs) x ↔ Inside d x := by
  induction rs generalizing d with
  | nil => exact Iff.rfl
  | cons r rs ih =>
    change Inside (run (r.step d) rs) x ↔ _
    rw [ih]
    exact ⟨fun p i => r.shrink d i _ (p i),r.safe d x h⟩

theorem resume (d : Box I V) (xs ys : List (Rule G)) :
    run (run d xs) ys = run d (xs ++ ys) := by simp [run]

theorem lower {d a : Box I V} (rs : List (Rule G)) (h : Sub a d)
    (fixed : ∀ r ∈ rs, Sub a (r.step a)) : Sub a (run d rs) := by
  induction rs generalizing d with
  | nil => exact h
  | cons r rs ih =>
    apply ih (d := r.step d)
    · exact fun i v p => r.mono h i v (fixed r (by simp) i v p)
    · exact fun s hs => fixed s (by simp [hs])

theorem orderIndependent {d : Box I V} {xs ys : List (Rule G)}
    (left : ∀ r ∈ ys, Sub (run d xs) (r.step (run d xs)))
    (right : ∀ r ∈ xs, Sub (run d ys) (r.step (run d ys))) :
    run d xs = run d ys := by
  have shrink (rs : List (Rule G)) (a : Box I V) : Sub (run a rs) a := by
    induction rs generalizing a with
    | nil => exact fun _ _ h => h
    | cons r rs ih => exact fun i v h => r.shrink a i v (ih (r.step a) i v h)
  funext i v
  exact propext ⟨lower ys (shrink xs d) left i v,lower xs (shrink ys d) right i v⟩

-- Splitting a domain after propagation cannot lose any assignment as
-- long as all its possible values are considered.
theorem split (d : Box I V) (x : I → V) (i : I) :
    Inside d x ↔ ∃ v, d i v ∧ Inside d x ∧ x i = v :=
  ⟨fun h => ⟨_,h i,h,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

-- Increasing information: a stored prefix is reusable if every old
-- pruning step was sound for the NEW set of valid answers as well.
theorem incremental {H : (I → V) → Prop} (stronger : ∀ x, H x → G x)
    (d : Box I V) (old : List (Rule G)) (fresh : List (Rule H))
    (x : I → V) (h : H x) :
    Inside (run (run d old) fresh) x ↔ Inside (run d fresh) x := by
  rw [preserve fresh _ x h, preserve old d x (stronger x h), preserve fresh d x h]

-- Waiting for a unique input is safe: skip while the input domain has
-- multiple values. Once enabled, further narrowing cannot disable it.
def guardRule (r : Rule G) (ready : Box I V → Prop)
    [DecidablePred ready] (stable : ∀ a b, Sub a b → ready b → ready a) : Rule G where
  step d := if ready d then r.step d else d
  shrink d := by split; exact r.shrink d; exact fun _ _ h => h
  mono := by
    intro a b h
    by_cases e : ready b
    · rw [ite_eq_left e,ite_eq_left (stable a b h e)]
      exact r.mono h
    · rw [ite_eq_right e]
      split
      · exact fun i v p => h i v (r.shrink a i v p)
      · exact h
  safe d x g p := by split; exact r.safe d x g p; exact p

def determined (i : I) (d : Box I V) := ∀ u v, d i u → d i v → u = v
theorem stableInput (i : I) (a b : Box I V) (h : Sub a b)
    (p : determined i b) : determined i a :=
  fun u v x y => p u v (h i u x) (h i v y)
end Propagation
