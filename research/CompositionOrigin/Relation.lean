import research.Relations
import research.CompositionOrigin.Context
import research.OpenCore.Experiment

/-! One composition law, two directions of reading. The pull below is
existential. It is a total-correctness test on deterministic partial
functions only. Unrestricted relations give *may* semantics. -/
namespace CompositionOrigin.Relation
open Yuta.Relational

variable {A B C D : Type}
abbrev Transformer (A B : Type) := (B → Prop) → (A → Prop)

def graph (f : A → B) : Rel A B := fun a b => f a = b
def pre (r : Rel A B) : Transformer A B :=
  fun q a => ∃ b, r a b ∧ q b

theorem comp (r : Rel A B) (s : Rel B C) :
    pre (seq r s) = pre r ∘ pre s := by
  funext q a
  apply propext
  exact ⟨fun ⟨c,⟨b,h,g⟩,k⟩ => ⟨b,h,c,g,k⟩,
         fun ⟨b,h,c,g,k⟩ => ⟨c,⟨b,h,g⟩,k⟩⟩

theorem pure (f : A → B) (q : B → Prop) : pre (graph f) q = q ∘ f := by
  funext a
  simp [pre,graph]

theorem path {I : Type} {X : I → Type} (L : Language I X) {i j} (p : L.Path i j) :
    pre (graph (L.run p)) = L.pull p := funext (pure _)

/-- Rebuild a relation from singleton queries. -/
def readBack (F : Transformer A B) : Rel A B := fun a b => F (· = b) a

theorem left (r : Rel A B) : readBack (pre r) = r := by
  funext a b
  simp [readBack,pre]

/-- Arbitrary unions include the empty one. -/
def Unions (F : Transformer A B) :=
  ∀ (I : Type) (P : I → B → Prop) a, F (fun b => ∃ i, P i b) a ↔ ∃ i, F (P i) a

theorem representation (F : Transformer A B) :
    Unions F ↔ pre (readBack F) = F := by
  constructor
  · intro h
    funext q a
    have d := h (Subtype q) (fun i b => b = i.val) a
    have e : (fun b => ∃ i : Subtype q, b = i.val) = q := by
      funext b
      exact propext ⟨fun ⟨i,g⟩ => g.symm ▸ i.property,fun g => ⟨⟨b,g⟩,rfl⟩⟩
    rw [e] at d
    apply propext
    rw [d]
    exact ⟨fun ⟨b,u,v⟩ => ⟨⟨b,v⟩,u⟩,fun ⟨i,u⟩ => ⟨_,u,i.property⟩⟩
  · intro h
    rw [← h]
    exact fun _ _ _ => ⟨fun ⟨b,u,i,v⟩ => ⟨i,b,u,v⟩,fun ⟨i,b,u,v⟩ => ⟨b,u,i,v⟩⟩

theorem recover (r s : Rel A B) : pre r = pre s ↔ r = s :=
  ⟨fun e => (left r).symm.trans ((congrArg readBack e).trans (left s)),congrArg pre⟩

theorem assoc (r : Rel A B) (s : Rel B C) (t : Rel C D) :
    seq (seq r s) t = seq r (seq s t) := by
  apply (recover _ _).mp
  simp only [comp]
  rfl

/-- Erasing an unused computation in a strict let is exact for all
postconditions just when its state relation is identity. -/
theorem discard (r : Rel A A) :
    (∀ q, pre r q = q) ↔ r = graph id := by
  rw [← recover]
  simp [funext_iff,pure]

/- Locality as a rule on predicates is equivalent to lifting runs.
Outputs may include returned values. No choice of a resource algebra
is needed for this equivalence. -/
variable (J : A → C → A → Prop) (K : B → C → B → Prop)
def sep (j : A → C → A → Prop) (P : A → Prop) (F : C → Prop) (w : A) :=
  ∃ a f, j a f w ∧ P a ∧ F f

theorem frame_iff (r : Rel A B) :
    (∀ a b f w, r a b → J a f w → ∃ z, r w z ∧ K b f z) ↔
    (∀ P F w, sep J (pre r P) F w → pre r (sep K P F) w) := by
  constructor
  · rintro h P F w ⟨a,f,d,⟨b,e,g⟩,l⟩
    obtain ⟨z,u,v⟩ := h a b f w e d
    exact ⟨z,u,b,f,v,g,l⟩
  · intro h a b f w e d
    obtain ⟨z,u,b',f',v,rfl,rfl⟩ :=
      h (· = b) (· = f) w ⟨a,f,d,⟨b,e,rfl⟩,rfl⟩
    exact ⟨_,u,v⟩

namespace Model
open OpenCore

def meaning (r : Env) (t : T) : Rel H (V × H) :=
  fun h y => Eval r h t y.1 y.2

theorem bind (r : Env) (t b : T) :
    meaning r (.letE t b) = seq (meaning r t) (fun y => meaning (y.1 :: r) b y.2) := by
  funext h y
  apply propext
  constructor
  · intro e
    cases e with
    | bind i d => exact ⟨(_, _),i,d⟩
  · rintro ⟨⟨u,j⟩,i,d⟩
    exact .bind i d

theorem validity (P : Pre) (t : T) (Q : Post) :
    Valid P t Q ↔ ∀ r h, P r h → pre (meaning r t) (fun y => Q r y.1 y.2) h :=
  ⟨fun a r h g => by obtain ⟨v,j,e,q⟩ := a r h g; exact ⟨(v,j),e,q⟩,
   fun a r h g => by obtain ⟨⟨v,j⟩,e,q⟩ := a r h g; exact ⟨v,j,e,q⟩⟩

theorem localRule (r : Env) (t : T) :
    ∀ P F w, sep Join (pre (meaning r t) P) F w →
      pre (meaning r t) (sep (fun x f y => x.1 = y.1 ∧ Join x.2 f y.2) P F) w := by
  apply (frame_iff _ _ _).mp
  intro h b f w e d
  obtain ⟨j,u,g⟩ := locality e d
  exact ⟨(b.1,j),u,rfl,g⟩
end Model
end CompositionOrigin.Relation
