import Std

/-! An indexed polynomial. A shape is a rule concluding i. Its positions
index the premises and next computes the index required at each premise. -/
namespace CoGeneration
structure Sig (I : Type) where
  Rule : I → Type
  Pos : ∀ i, Rule i → Type
  next : ∀ i a, Pos i a → I

variable {I : Type}
inductive Tree (S : Sig I) : I → Type where
  | node {i} (a : S.Rule i) (k : ∀ p, Tree S (S.next i a p)) : Tree S i

variable {S : Sig I} {X : I → Type}
abbrev Alg (S : Sig I) (X : I → Type) :=
  ∀ i (a : S.Rule i), (∀ p, X (S.next i a p)) → X i

def fold (b : Alg S X) : ∀ i, Tree S i → X i
  | _, .node a k => b _ a (fun p => fold b _ (k p))

abbrev View (S : Sig I) (B : I → Type) := ∀ i, Tree S i → B i

def Local (o : View S B) (b : Alg S B) :=
  ∀ i a k, o i (.node a k) = b i a (fun p => o _ (k p))

/-- The fold is the unique map satisfying the node equations. -/
theorem initial (f : View S X) (b : Alg S X) : Local f b ↔ f = fold b := by
  refine ⟨fun e => ?_, by rintro rfl; exact fun _ _ _ => rfl⟩
  funext i t
  induction t with
  | node a k ih =>
    rw [e,fold]
    exact congrArg _ (funext ih)

/-- R i is the type of annotations for judgment i. Laws need not be
functional, total, or decidable. -/
abbrev Law (S : Sig I) (R : I → Type) :=
  ∀ i (a : S.Rule i), R i → (∀ p, R (S.next i a p)) → Prop

variable {R : I → Type} (L : Law S R)

structure Choice (i : I) (r : R i) where
  rule : S.Rule i
  parts : ∀ p, R (S.next i rule p)
  ok : L i rule r parts

def total : Sig (Sigma R) where
  Rule z := Choice L z.1 z.2
  Pos z a := S.Pos z.1 a.rule
  next z a p := ⟨S.next z.1 a.rule p,a.parts p⟩

abbrev Joint (i : I) (r : R i) := Tree (total L) ⟨i,r⟩

def erase : ∀ z, Tree (total L) z → Tree S z.1 :=
  fold (S := total L) (X := fun z => Tree S z.1) (fun _ a k => .node a.rule k)

/-- An independent, second pass on a fixed unannotated tree. A Type
keeps all choices including distinct splits with the same conclusion. -/
def Check : ∀ i, Tree S i → R i → Type
  | i, .node a k, r =>
    (u : ∀ p, R (S.next i a p)) ×
      {_h : ∀ p, Check (S.next i a p) (k p) (u p) // L i a r u}

def attach : ∀ i (t : Tree S i) r, Check L i t r → Joint L i r
  | _, .node a k, _, d =>
    .node ⟨a,d.1,d.2.property⟩ (fun p => attach _ (k p) (d.1 p) (d.2.val p))

theorem forget (i) (t : Tree S i) (r) (h : Check L i t r) :
    erase L _ (attach L i t r h) = t := by
  induction t with
  | node a k ih =>
    obtain ⟨u,h⟩ := h
    exact congrArg (Tree.node a) (funext fun p => ih p (u p) (h.val p))

def recover : ∀ z (t : Tree (total L) z), Check L z.1 (erase L z t) z.2
  | _, .node a k =>
    ⟨a.parts,⟨fun p => recover _ (k p),a.ok⟩⟩

theorem rebuild (z) (t : Tree (total L) z) :
    attach L _ (erase L z t) z.2 (recover L z t) = t := by
  induction t with
  | node a k ih => exact congrArg (Tree.node a) (funext ih)

theorem exact (i) (r : R i) (t : Tree S i) :
    (∃ u : Joint L i r, erase L _ u = t) ↔ Nonempty (Check L i t r) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨recover L _ u⟩
  · rintro ⟨h⟩
    exact ⟨_,forget L i t r h⟩

def computed (b : Alg S R) : Law S R := fun i a r u => r = b i a u

def certify (b : Alg S R) : ∀ i (t : Tree S i), Check (computed b) i t (fold b i t)
  | _, .node _ k => ⟨_,⟨fun p => certify b _ (k p),rfl⟩⟩

theorem computedIff (b : Alg S R) (i) (t : Tree S i) (r : R i) :
    Nonempty (Check (computed b) i t r) ↔ r = fold b i t := by
  induction t with
  | node a k ih =>
    constructor
    · rintro ⟨⟨u,h⟩⟩
      exact h.property.trans (congrArg (b _ a) (funext fun p => (ih p _).mp ⟨h.val p⟩))
    · rintro rfl
      exact ⟨certify b _ _⟩
end CoGeneration
