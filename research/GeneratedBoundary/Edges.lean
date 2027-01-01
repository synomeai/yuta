import research.GeneratedBoundary.Joint

namespace GeneratedBoundary
open CoGeneration.Simultaneous
variable {g : World}

theorem typeStart (l : Layout g) {a : Fam g} (t : Ty g a) : ∃ A, Good l a A := by
  obtain ⟨cut,sub,_⟩ := hull l (deps t)
  exact ⟨_,admissible l cut,fun _ _ same => typeStable t (fun i h => same i (sub i h))⟩

/-- The new slot depends exactly on the least support of its type
in the previous telescope. Old edges are shifted under extension. -/
def edge : {g : World} → Layout g → Nat → Nat → Prop
  | _, .empty, _, _ => False
  | _, .snoc _ _, _, 0 => False
  | _, .snoc (a := a) l _, 0, j+1 => least l a j
  | _, .snoc l _, i+1, j+1 => edge l i j

theorem older (l : Layout g) {i j} (h : edge l i j) : i < j := by
  induction l generalizing i j with
  | empty => contradiction
  | snoc l t ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (ih h)

theorem graph (l : Layout g) (A : Mask) :
    Cut l A ↔ ∀ i j, A i → edge l i j → A j := by
  induction l generalizing A with
  | empty => exact ⟨fun _ _ _ _ h => h.elim,fun _ => trivial⟩
  | snoc l t ih =>
    constructor
    · rintro ⟨c,s⟩ i (_|j) u e
      · contradiction
      cases i with
      | zero => exact (exactCut (typeStart l t) c).mp (s u) j e
      | succ i => exact (ih (tail A)).mp c i j u e
    · intro sub
      have c := (ih (tail A)).mpr (fun i j => sub (i+1) (j+1))
      exact ⟨c,fun h => (exactCut (typeStart l t) c).mpr (fun j e => sub 0 (j+1) h e)⟩

/-- Independent observation channels compose by union, with exact
minimality. This need not hold after a lossy postprocessing step. -/
theorem channels (l : Layout g) {X : Type u} {Y : Type v}
    (F : g.Env → X) (G : g.Env → Y) (f : ∃ A, Good l F A) (g' : ∃ B, Good l G B) (i : Nat) :
    least l (fun d => (F d,G d)) i ↔ least l F i ∨ least l G i := by
  constructor
  · intro h
    have p := minimum f
    have q := minimum g'
    apply h (fun j => least l F j ∨ least l G j)
    constructor
    · apply (graph l _).mpr
      intro j k u e
      exact u.imp (fun a => (graph l _).mp p.1 j k a e) (fun b => (graph l _).mp q.1 j k b e)
    · intro d e a
      exact Prod.ext (p.2 d e (fun j b => a j (.inl b))) (q.2 d e (fun j b => a j (.inr b)))
  · rintro (h|h) A ⟨c,s⟩
    · exact h A ⟨c,fun d e u => congrArg Prod.fst (s d e u)⟩
    · exact h A ⟨c,fun d e u => congrArg Prod.snd (s d e u)⟩
end GeneratedBoundary
