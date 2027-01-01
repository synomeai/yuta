import Yuta.Kernel_CompositionOrigin_Relation

/-! Relational substitution, the separating implication, and
fault-sensitive partial correctness. -/
namespace CompositionOrigin.Relation
open Yuta.Relational
variable {A B C : Type}

theorem pullPure (f : A → B) (Q : B → Prop) : box (graph f) Q = Q ∘ f := by
  funext a
  simp [box,graph]

def extend (J : A → C → A → Prop) (F : C → Prop) : Rel A A :=
  fun a w => ∃ f, F f ∧ J a f w

theorem spatial (J : A → C → A → Prop) (F : C → Prop) (P : A → Prop) :
    image (extend J F) P = sep J P F := by
  funext w
  exact propext ⟨fun ⟨a,p,f,g,e⟩ => ⟨a,f,e,p,g⟩,fun ⟨a,f,e,p,g⟩ => ⟨a,p,f,g,e⟩⟩

theorem wand (J : A → C → A → Prop) (F : C → Prop) (P Q : A → Prop) :
    entails (sep J P F) Q ↔ entails P (box (extend J F) Q) := by
  rw [← spatial,adjunction]

/-- If a client must run safely beside every admissible neighbour,
its most permissive contract is determined by the spatial join. -/
theorem wand_iff (J : A → C → A → Prop) (Q : C → Prop) (R W : A → Prop) :
    (∀ P, entails (sep J P Q) R ↔ entails P W) ↔ W = box (extend J Q) R := by
  simp only [wand,entails_ext]

/-- Finite outcomes. Fault is explicit. Divergence alone generates no
finite outcome. Nondeterminism is allowed. -/
abbrev Program (A B : Type) := Rel A (Option B)

def safe (r : Program A B) (Q : B → Prop) : A → Prop :=
  box r (fun o => match o with | none => False | some b => Q b)

def continueWith (s : Program B C) : Program (Option B) C
  | none => (· = none)
  | some b => s b

theorem safeSeq (r : Program A B) (s : Program B C) :
    safe (seq r (continueWith s)) = safe r ∘ safe s := by
  funext q
  unfold Function.comp safe
  rw [box_seq]
  congr 1
  funext o
  cases o <;> simp [box,continueWith]

def done (r : Program A B) : Rel A B := fun a b => r a (some b)

theorem hiddenFault :
    let loop : Program Unit Unit := fun _ _ => False
    let fault : Program Unit Unit := fun _ o => o = none
    done loop = done fault ∧ safe loop (fun _ => True) () ∧ ¬ safe fault (fun _ => True) () := by
  simp [done,funext_iff,safe,box]

/-- An extra erroneous branch is invisible to every may-success test. -/
theorem mayGap :
    let good : Program Unit Unit := fun _ o => o = some ()
    let mixed : Program Unit Unit := fun _ _ => True
    pre (done good) = pre (done mixed) ∧
      safe good (fun _ => True) () ∧ ¬ safe mixed (fun _ => True) () := by
  dsimp only
  rw [recover]
  simp [done,funext_iff,safe,box]
  exact ⟨none,fun h => h⟩

/-- Deleting a strict unused computation, with only preservation of
partial safety required in the original-to-optimized direction. -/
theorem deleteSafe (r : Program A A) :
    (∀ Q, entails (safe r Q) Q) ↔ ∀ a, ¬ r a none → r a (some a) := by
  constructor
  · intro h a g
    apply h (fun b => r a (some b)) a
    intro o e
    cases o with
    | none => exact g e
    | some _ => exact e
  · intro h Q a d
    exact d (some a) (h a (fun g => d none g))

theorem deleteExact (r : Program A A) :
    (∀ Q, safe r Q = Q) ↔ (∀ a, ¬ r a none) ∧ done r = graph id := by
  constructor
  · intro h
    have good (a) : ¬ r a none := by
      have g : safe r (fun _ => True) a := by rw [h]; trivial
      exact fun e => g none e
    have ret := (deleteSafe r).mp (fun Q => by rw [h]; exact fun _ x => x)
    refine ⟨good,?_⟩
    funext a b
    change r a (some b) = (a = b)
    apply propext
    constructor
    · intro e
      have g : safe r (a = ·) a := by rw [h]
      exact g (some b) e
    · rintro rfl; exact ret a (good a)
  · rintro ⟨good,e⟩ Q
    funext a
    have eq (b) : r a (some b) = (a = b) := congrFun (congrFun e a) b
    apply propext
    refine ⟨fun d => d (some a) ((eq a).mpr rfl),?_⟩
    intro d o g
    cases o with
    | none => exact False.elim (good a g)
    | some b => exact (eq b).mp g ▸ d
end CompositionOrigin.Relation
