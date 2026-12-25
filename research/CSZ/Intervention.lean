import research.ConstructionSpec
import research.Requirement

namespace Intervention
namespace Swap
variable {X Y : Type} (R : X → Y → Prop) (L : X → X → Prop) (D : Y → Y → Prop)

-- Local rectangle completion. Edges may be directed.
def Square := ∀ x y u v, R x y → L x u → R u y → D y v → R x v → R u v

inductive Walk (x : X) (y : Y) : X → Y → Prop
  | start : R x y → Walk x y x y
  | left {u v a} : Walk x y u v → L u a → R a v → Walk x y a v
  | right {u v b} : Walk x y u v → D v b → R u b → Walk x y u b

inductive Row (x : X) (y : Y) : Y → Prop
  | start : R x y → Row x y y
  | add {v b} : Row x y v → D v b → R x b → Row x y b

theorem liftRow (sq : Square R L D) {x u y v} (e : L x u) (base : R u y)
    (p : Row R D x y v) : Row R D u y v ∧ R x v ∧ R u v := by
  induction p with
  | start h => exact ⟨.start base,h,base⟩
  | add p d h ih =>
    have r := sq _ _ _ _ ih.2.1 e ih.2.2 d h
    exact ⟨.add ih.1 d r,h,r⟩

-- Move all right edits before the left ones, retaining legal prefixes.
theorem reorder (sq : Square R L D) (rev : ∀ x u, L x u → L u x)
    {x y u v} (p : Walk R L D x y u v) : Row R D x y v := by
  have strong : R u v ∧ ∀ z, Row R D u v z → Row R D x y z := by
    induction p with
    | start h => exact ⟨h,fun _ r => r⟩
    | left p e h ih =>
      exact ⟨h,fun z q => ih.2 z (liftRow R L D sq (rev _ _ e) ih.1 q).1⟩
    | right p e h ih =>
      refine ⟨h,fun z q => ih.2 z ?_⟩
      induction q with
      | start b => exact .add (.start ih.1) e b
      | add _ d b k => exact .add k d b
  exact strong.2 v (.start strong.1)

theorem localToGlobal (rev : ∀ x u, L x u → L u x)
    (conn : ∀ x y u v, R x y → R u v → Walk R L D x y u v) :
    Square R L D ↔ ∃ P : X → Prop, ∃ Q : Y → Prop, ∀ x y, R x y ↔ P x ∧ Q y := by
  rw [Requirement.independent]
  constructor
  · intro sq x y u v a b
    have z := reorder R L D sq rev (conn x y u v a b)
    cases z with
    | start t => exact t
    | add _ _ t => exact t
  · exact fun mix x y u v _ _ h _ k => mix u y x v h k
end Swap
end Intervention

namespace Intervention
namespace Probe
variable {K V : Type} [DecidableEq K]
def write (i : K) (v : V) (h : K → V) := fun j => if j = i then v else h j

-- Response at a read port to an independent intervention.
theorem identify (i j : K) (a b : V) (ne : a ≠ b) :
    (write i a (fun _ => b) j ≠ b) ↔ i = j := by
  by_cases e : i = j
  · subst j; simp [write,ne]
  · simp [write,Ne.symm e,e]

theorem commute (i j : K) (a b : V) (h : K → V) :
    write j b (write i a h) = write i a (write j b h) ↔ i ≠ j ∨ a = b := by
  by_cases e : i = j
  · subst j
    constructor
    · intro k
      exact Or.inr (by simpa [write] using (congrFun k i).symm)
    · rintro (u|rfl)
      · exact False.elim (u rfl)
      · rfl
  · refine ⟨fun _ => Or.inl e,fun _ => ?_⟩
    funext k
    by_cases t : k = i
    · subst k; simp [write,e]
    · simp [write,t]

-- Equal identifiers are recovered up to renaming, not as physical addresses.
theorem disjoint (i j : K) (a b : V) (ne : a ≠ b) (h : K → V) :
    write j b (write i a h) = write i a (write j b h) ↔ i ≠ j := by
  simp [commute,ne]

-- Graphs that agree under every single edge change from the initial setting.
def incremental (x y : Bool) := x && y
theorem masked :
    (∀ x y, x = false ∨ y = false → incremental x y = false) ∧
    incremental true true ≠ false := by decide
end Probe

namespace Machine
variable {S A O V : Type}
structure Model (S A O : Type) where
  next : S → A → S
  read : S → O
variable (m : Model S A O)
def trace (s : S) (xs : List A) := m.read (xs.foldl m.next s)
def Eqv (s t : S) := trace m s = trace m t

theorem stable (s t : S) (e : Eqv m s t) (a : A) :
    Eqv m (m.next s a) (m.next t a) :=
  funext fun xs => congrFun e (a::xs)
theorem largest (r : S → S → Prop)
    (out : ∀ s t, r s t → m.read s = m.read t)
    (go : ∀ s t, r s t → ∀ a, r (m.next s a) (m.next t a)) :
    ∀ s t, r s t → Eqv m s t := by
  intro s t e
  funext xs
  induction xs generalizing s t with
  | nil => exact out s t e
  | cons a xs ih => exact ih _ _ (go s t e a)

-- The reachable profiles are constructed from histories, not state identifiers.
def past (s : S) (h : List A) := trace m (h.foldl m.next s)
def advance (p : List A → O) (a : A) := fun xs => p (a::xs)
theorem residual (s : S) (h : List A) (a : A) :
    past m s (h++[a]) = advance (past m s h) a := by
  simp [past,List.foldl_append]; rfl
theorem reconstruct (shape : S → V) :
    (∃ f : {p : List A → O // ∃ s, trace m s = p} → V,
      ∀ s, f ⟨trace m s,s,rfl⟩ = shape s) ↔
    ∀ s t, Eqv m s t → shape s = shape t := by
  constructor
  · rintro ⟨f,h⟩ s t e
    rw [← h s,← h t]
    exact congrArg f (Subtype.ext e)
  · intro h
    exact ⟨fun p => shape p.property.choose,fun s =>
      h _ _ (Exists.choose_spec (show ∃ x, trace m x = trace m s from ⟨s,rfl⟩))⟩
end Machine
end Intervention

namespace Intervention
namespace Mixed
open Machine
inductive Act | edit | run
open Act
-- first bit is latent wiring, second is a pending reroute, third the visible result.
abbrev S := Bool × Bool × Bool
def model : Model S Act Bool where
  next s a := match a with
    | edit => (s.1,true,s.2.2)
    | run => (s.1,s.2.1,s.1 && s.2.1)
  read s := s.2.2
def init (b : Bool) : S := (b,false,false)
theorem alone (b : Bool) (a : Act) (n : Nat) :
    trace model (init b) (List.replicate n a) = false := by
  have k (s : S) (h : model.read s = false)
      (e : model.next (model.next s a) a = model.next s a)
      (d : model.read (model.next s a) = false) :
      trace model s (List.replicate n a) = false := by
    induction n generalizing s with
    | zero => exact h
    | succ n ih =>
      rw [List.replicate_succ]
      exact ih _ d (by rw [e]; exact e) (by rw [e]; exact d)
  apply k
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> rfl
theorem separated : ¬ Eqv model (init false) (init true) := by
  intro eq
  have k := congrFun eq [edit,run]
  contradiction
end Mixed

namespace Compose
open ModuleBoundary ConstructionSpec
universe u
structure Algebra (I : Type u) where
  Hom : I → I → Type
  id : ∀ i, Hom i i
  mul : ∀ {i j k}, Hom i j → Hom j k → Hom i k
  left : ∀ {i j} (a : Hom i j), mul (id i) a = a
  right : ∀ {i j} (a : Hom i j), mul a (id j) = a
  assoc : ∀ {i j k l} (a : Hom i j) (b : Hom j k) (c : Hom k l),
    mul (mul a b) c = mul a (mul b c)
def build : Algebra Interface where
  Hom := Component
  id := ident
  mul := chain
  left := left_id
  right := right_id
  assoc := associative
def execute (W : Type) : Algebra Type where
  Hom := Step W
  id _ := fun _ x y => x = y
  mul := pipe
  left := by intros; funext w x y; simp [pipe]
  right := by intros; funext w x y; simp [pipe]
  assoc := pipeAssoc

-- Future tests are closed under precomposition by an allowed extension.
variable {I : Type u} (C : Algebra I) {i j k l : I} {O : Type}
def sameUnder (see : C.Hom i l → O) (a b : C.Hom i j) :=
  ∀ p : C.Hom j l, see (C.mul a p) = see (C.mul b p)
theorem reuse (see : C.Hom i l → O) (a b : C.Hom i j) (p : C.Hom j k)
    (e : sameUnder C see a b) : sameUnder C see (C.mul a p) (C.mul b p) := by
  intro q
  rw [C.assoc,C.assoc]
  exact e _
end Compose

namespace Contract
open Machine ConstructionSpec
variable {S A O : Type} (m : Model S A O)
def sem : Sem S (List A) O := fun s w b => trace m s w = b
def observable (P : S → Prop) := ∀ s t, Eqv m s t → (P s ↔ P t)
theorem eraseShape (P : S → Prop) :
    observable m P ↔ ∃ law : Rel (List A) O → Prop, ∀ s,
      Meets (sem m) ⟨fun _ => True,fun _ r => law r⟩ s ↔ P s := by
  have total (s) : Total (sem m s) := fun _ => ⟨_,rfl⟩
  have eq (s t) : Eqv m s t ↔ sem m s = sem m t := by
    constructor
    · intro e; unfold sem; rw [show trace m s = trace m t from e]
    · intro e; funext w
      have d : sem m s w (trace m t w) := by rw [e]; rfl
      exact d
  constructor
  · intro h
    refine ⟨fun r => ∃ t, sem m t = r ∧ P t,fun s => ?_⟩
    constructor
    · rintro ⟨_,_,t,e,p⟩
      exact (h t s ((eq t s).mpr e)).mp p
    · exact fun p => ⟨trivial,total s,s,rfl,p⟩
  · rintro ⟨law,h⟩ s t e
    rw [← h s,← h t]
    unfold Meets
    rw [(eq s t).mp e]
end Contract
end Intervention

namespace Intervention
namespace Machine
variable {S A O : Type} (m : Model S A O)

-- Recovery of every predicate requires separation of every pair.
def faithful (P : S → Prop) := ∀ s t, Eqv m s t → (P s ↔ P t)
theorem allShapes :
    (∀ P : S → Prop, faithful m P) ↔ Function.Injective (trace m) := by
  constructor
  · intro h x y e
    exact (h (fun z => x = z) x y e).mp rfl
  · intro inj P x y e
    rw [inj e]

-- Hidden replicas can never be separated if the transition respects the projection.
variable {T : Type}
theorem project (n : Model T A O) (drop : S → T)
    (read : ∀ s, m.read s = n.read (drop s))
    (step : ∀ s a, drop (m.next s a) = n.next (drop s) a)
    (s : S) : trace m s = trace n (drop s) := by
  funext xs
  induction xs generalizing s with
  | nil => exact read s
  | cons a xs ih =>
    change trace m (m.next s a) xs = trace n (n.next (drop s) a) xs
    rw [ih,step]

def hidden : Model (S × Bool) A O :=
  ⟨fun z a => (m.next z.1 a,z.2),fun z => m.read z.1⟩
theorem noOrigin (s : S) : ¬ faithful (hidden m) (fun z => z.2 = true) := by
  have k (b : Bool) := project (hidden m) m Prod.fst (fun _ => rfl)
    (fun _ _ => rfl) (s,b)
  intro h
  exact Bool.false_ne_true ((h (s,true) (s,false) ((k true).trans (k false).symm)).mp rfl)

-- One common invariant for both operation families suffices for all mixed words.
theorem splitStable {E R : Type} (n : Model S (E ⊕ R) O) (p : S → S → Prop)
    (read : ∀ s t, p s t → n.read s = n.read t)
    (edit : ∀ s t, p s t → ∀ e, p (n.next s (.inl e)) (n.next t (.inl e)))
    (run : ∀ s t, p s t → ∀ r, p (n.next s (.inr r)) (n.next t (.inr r))) :
    ∀ s t, p s t → Eqv n s t := by
  apply largest n p read
  intro s t h a
  cases a with
  | inl e => exact edit s t h e
  | inr r => exact run s t h r
end Machine
#print axioms Swap.localToGlobal
#print axioms Machine.noOrigin
#print axioms Contract.eraseShape
#print axioms Compose.reuse
end Intervention

namespace Intervention.Compose
open ModuleBoundary ConstructionSpec
variable {W : Type}
-- An interpretation needs extra data. Preservation of composition is
-- exactly equality of all endpoint probes, including the chosen world.
structure Reading (W : Type) where
  carrier : Interface → Type
  run : ∀ {i j}, Component i j → Step W (carrier i) (carrier j)

def compatible (r : Reading W) :=
  ∀ {i j k} (a : Component i j) (b : Component j k),
    r.run (chain a b) = pipe (r.run a) (r.run b)

theorem bridge (r : Reading W) :
    compatible r ↔
    ∀ {i j k} (a : Component i j) (b : Component j k) w x z,
      r.run (chain a b) w x z ↔ ∃ y, r.run a w x y ∧ r.run b w y z := by
  constructor
  · intro h i j k a b w x z
    rw [h a b]
    exact Iff.rfl
  · intro h i j k a b
    funext w x z
    exact propext (h a b w x z)

-- The very same well-typed components admit an interpretation that
-- does not preserve composition. This is not a claim about YutaRun.
def bad : Reading Unit where
  carrier _ := Bool
  run _ := fun _ x y => y = !x

theorem notAutomatic : ¬ compatible bad := by
  intro h
  have e := (bridge bad).mp h (ident empty) (ident empty) () false false
  have t := e.mpr ⟨true,rfl,rfl⟩
  contradiction
end Intervention.Compose
