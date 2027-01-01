import Yuta.Kernel_CoGeneration_Observation

/-! Select a premise of an existing rule. Its index is forced by next.
The missing child is not stored among the siblings. -/
namespace HoleOrigin
open CoGeneration CoGeneration.Observation CompositionOrigin.Incidence
variable {I : Type} {S : Sig I} {i j : I}

def Rest (a : S.Rule i) (p : S.Pos i a) :=
  ∀ q, q ≠ p → Tree S (S.next i a q)

def remove {a : S.Rule i} (p : S.Pos i a)
    (k : ∀ q, Tree S (S.next i a q)) : Rest (S := S) a p :=
  fun q _ => k q

noncomputable def insert {a : S.Rule i} {p : S.Pos i a} (s : Rest (S := S) a p)
    (x : Tree S (S.next i a p)) : ∀ q, Tree S (S.next i a q) := by
  classical
  exact fun q => if e : q = p then e.symm ▸ x else s q e

theorem reconstruct {a : S.Rule i} (p : S.Pos i a)
    (k : ∀ q, Tree S (S.next i a q)) :
    insert (remove (S := S) p k) (k p) = k := by
  funext q
  by_cases h : q = p
  · subst q; simp [insert]
  · simp [insert,remove,h]

theorem recoverParts {a : S.Rule i} {p : S.Pos i a} (s : Rest (S := S) a p)
    (x : Tree S (S.next i a p)) :
    remove (S := S) p (insert s x) = s ∧ insert s x p = x := by
  constructor
  · funext q h; simp [remove,insert,h]
  · simp [insert]

inductive Frame (S : Sig I) : I → I → Type where
  | atPos {i : I} (a : S.Rule i) (p : S.Pos i a) (s : Rest (S := S) a p) :
      Frame S (S.next i a p) i

noncomputable def plug : Frame S i j → Tree S i → Tree S j
  | .atPos a _ s, x => .node a (insert s x)

variable {R : I → Type} (L : Law S R)
noncomputable def experiments : CompositionOrigin.Language I (Tree S) where
  Op := Frame S
  act := plug
  Test := R
  read := fun r x => holds L x r

/-- One-premise experiments generate precisely the success preorder
for a local law, even when rules have infinitely many premises. -/
theorem full {x y : Tree S i} :
    (experiments L).Refines x y ↔ le (holds L) x y := by
  constructor
  · exact fun h r => h .done r
  · intro e
    apply (experiments L).greatest (R := fun _ => le (holds L)) _ e
    constructor
    · exact fun _ _ _ h => h
    · intro k m o u v h
      change Frame S k m at o
      cases o with
      | atPos a p s =>
        apply node L a (insert s u) (insert s v)
        intro q
        by_cases eq : q = p
        · subst q; simpa only [(recoverParts s u).2,(recoverParts s v).2] using h
        · simp only [insert,dite_eq_right eq]
          exact fun _ z => z
end HoleOrigin
