import Yuta.Kernel_CoGeneration_Family
import Yuta.Kernel_LeastClosure
import Yuta.Kernel_CompositionOrigin_Incidence

/-! Induction from initiality, and the observations induced by a local law.
No shape or arity is assumed finite. -/
namespace CoGeneration.Observation
open CompositionOrigin.Incidence
variable {I : Type} (S : Sig I)

/-- Use the initial map into a subtype. Only uniqueness at the original
carrier is needed to show that the map projects back to its input. -/
theorem inductionOf (P : ∀ i, Tree S i → Prop)
    (step : ∀ i a k, (∀ p, P _ (k p)) → P i (.node a k)) :
    ∀ i t, P i t := by
  let b : Alg S (fun i => {t : Tree S i // P i t}) :=
    fun i a k => ⟨.node a (fun p => (k p).val),step i a _ (fun p => (k p).property)⟩
  let node : Alg S (Tree S) := fun _ a k => .node a k
  have h : (fun i t => (fold b i t).val) = (fun _ t => t) :=
    ((initial _ node).mp (fun _ _ _ => rfl)).trans
      ((initial (fun _ t => t) node).mp (fun _ _ _ => rfl)).symm
  intro i t
  exact (congrArg (P i) (congrFun (congrFun h i) t)).mp (fold b i t).property

def step (P : I → Prop) (i : I) := ∃ a : S.Rule i, ∀ p, P (S.next i a p)

theorem fixed (i : I) :
    Nonempty (Tree S i) ↔ step S (fun j => Nonempty (Tree S j)) i := by
  constructor
  · rintro ⟨⟨a,k⟩⟩
    exact ⟨a,fun p => ⟨k p⟩⟩
  · rintro ⟨a,k⟩
    exact ⟨.node a (fun p => Classical.choice (k p))⟩

theorem least (P : I → Prop) (h : ∀ i, step S P i → P i) :
    ∀ i, Nonempty (Tree S i) → P i :=
  fun i ⟨t⟩ => inductionOf S (fun j _ => P j) (fun j a _ ih => h j ⟨a,ih⟩) i t

/-- An index has a derivation exactly when every rule-closed predicate contains it. -/
theorem derivable (i : I) :
    Nonempty (Tree S i) ↔ Yuta.Closure.Least (step S) i :=
  ⟨fun t P h => least S P (fun _ => h) i t,
   fun h => h (fun j => Nonempty (Tree S j)) (fun {j} => (fixed S j).mpr)⟩

variable {S} {R : I → Type} (L : Law S R) {i : I}

def holds (t : Tree S i) (r : R i) := Nonempty (Check L i t r)

/-- The same least-fixed-point construction works on the joint signature. -/
theorem possible (i : I) (r : R i) :
    Nonempty (Joint L i r) ↔ ∃ t : Tree S i, holds L t r := by
  constructor
  · rintro ⟨u⟩
    exact ⟨_,⟨recover L _ u⟩⟩
  · rintro ⟨t,⟨h⟩⟩
    exact ⟨attach L i t r h⟩

theorem localIff (a : S.Rule i) (k : ∀ p, Tree S (S.next i a p)) (r : R i) :
    holds L (.node a k) r ↔ ∃ u, L i a r u ∧ ∀ p, holds L (k p) (u p) := by
  constructor
  · rintro ⟨⟨u,h⟩⟩
    exact ⟨u,h.property,fun p => ⟨h.val p⟩⟩
  · rintro ⟨u,h,w⟩
    exact ⟨⟨u,⟨fun p => Classical.choice (w p),h⟩⟩⟩

/-- Success inclusion is a precongruence for every local law. No
monotonicity in the annotation and no choice of a canonical split. -/
theorem node (a : S.Rule i) (x y : ∀ p, Tree S (S.next i a p))
    (h : ∀ p, le (holds L) (x p) (y p)) :
    le (holds L) (.node a x) (.node a y) := by
  intro r e
  obtain ⟨u,k,w⟩ := (localIff L a x r).mp e
  exact (localIff L a y r).mpr ⟨u,k,fun p => h p _ (w p)⟩

/-- Well-founded constructor contexts, including duplicated holes. -/
inductive Context (S : Sig I) (i : I) : I → Type where
  | hole : Context S i i
  | plug {j} (a : S.Rule j) (k : ∀ p, Context S i (S.next j a p)) : Context S i j

def fill (t : Tree S i) : ∀ {j}, Context S i j → Tree S j
  | _, .hole => t
  | _, .plug a k => .node a (fun p => fill t (k p))

/-- Transport the actual allocation witness. Every internal split
outside the holes is reused, even for infinitely branching rules. -/
def transport {x y : Tree S i} (f : ∀ r, Check L i x r → Check L i y r) :
    ∀ {j} (c : Context S i j) (r : R j),
      Check L j (fill x c) r → Check L j (fill y c) r
  | _, .hole, r, w => f r w
  | _, .plug _ k, _, w =>
    ⟨w.1,⟨fun p => transport f (k p) (w.1 p) (w.2.val p),w.2.property⟩⟩

theorem witnessed {x y : Tree S i} (f : ∀ r, Check L i x r → Check L i y r)
    {j} (c : Context S i j) : le (holds L) (fill x c) (fill y c) :=
  fun r ⟨w⟩ => ⟨transport L f c r w⟩

theorem complete (x y : Tree S i) :
    le (holds L) x y ↔ ∀ j (c : Context S i j), le (holds L) (fill x c) (fill y c) := by
  constructor
  · intro h j c
    induction c with
    | hole => exact h
    | plug a k ih => exact node L a _ _ ih
  · exact fun h => h _ .hole

theorem exactRow (b : Alg S R) (x y : Tree S i) :
    le (holds (computed b)) x y ↔ fold b i x = fold b i y := by
  constructor
  · exact fun h => (computedIff ..).mp (h _ ⟨certify b i x⟩)
  · intro h r e
    exact (computedIff ..).mpr (((computedIff ..).mp e).trans h)

namespace Limits
def need (A : Type) : Sig Unit := ⟨fun _ => Unit,fun _ _ => A,fun _ _ _ => ()⟩
def demands (A : Type) (n : Nat) :=
  ∃ f : A → Fin n, ∀ i j, f i = f j → i = j

theorem multiplicity :
    (∀ P i, step (need Unit) P i ↔ step (need Bool) P i) ∧
    demands Unit 1 ∧ ¬ demands Bool 1 ∧ demands Bool 2 := by
  refine ⟨fun _ _ => ⟨fun ⟨a,k⟩ => ⟨a,fun _ => k ()⟩,fun ⟨a,k⟩ => ⟨a,fun _ => k false⟩⟩,
    ⟨fun _ => 0,fun i j _ => Subsingleton.elim i j⟩,?_,?_⟩
  · rintro ⟨f,h⟩
    exact Bool.false_ne_true (h false true (Subsingleton.elim _ _))
  · refine ⟨fun b => if b then 1 else 0,?_⟩
    intro i j
    cases i <;> cases j <;> decide
end Limits
end CoGeneration.Observation
