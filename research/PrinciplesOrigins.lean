import research.PrinciplesSemanticType

namespace Origins
variable {X Y Z I : Type}

-- One relation between configurations. No object-language typing judgement.
def Le (p q : X → Prop) := ∀ x, p x → q x
def image (r : X → Y → Prop) (p : X → Prop) (y : Y) := ∃ x, p x ∧ r x y
def must (r : X → Y → Prop) (q : Y → Prop) (x : X) := ∀ y, r x y → q y

theorem adj (r : X → Y → Prop) (p : X → Prop) (q : Y → Prop) :
    Le (image r p) q ↔ Le p (must r q) :=
  ⟨fun h x a y b => h y ⟨x,a,b⟩,fun h y ⟨x,a,b⟩ => h x a y b⟩

def seq (r : X → Y → Prop) (s : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, r x y ∧ s y z

theorem chain (r : X → Y → Prop) (s : Y → Z → Prop) (q : Z → Prop) :
    must (seq r s) q = must r (must s q) := by
  funext x
  exact propext ⟨fun h y a z b => h z ⟨y,a,b⟩,fun h z ⟨y,a,b⟩ => h y a z b⟩

-- Attach the argument to the result so that the guarantee can mention it.
def route (app : X → Y → Z → Prop) (A : Y → Prop) (x : X) (p : Y × Z) :=
  A p.1 ∧ app x p.1 p.2

def total (app : X → Y → Z → Prop) (A : Y → Prop) (x : X) :=
  ∀ y, A y → ∃ z, app x y z

def pi (app : X → Y → Z → Prop) (A : Y → Prop) (B : Y → Z → Prop) (x : X) :=
  total app A x ∧ must (route app A) (fun p => B p.1 p.2) x

theorem largestDomain (app : X → Y → Z → Prop) (A : Y → Prop) (B : Y → Z → Prop)
    (p : X → Prop) :
    Le p (pi app A B) ↔ Le p (total app A) ∧
      Le (image (route app A) p) (fun t => B t.1 t.2) := by
  rw [adj]
  exact ⟨fun h => ⟨fun x e => (h x e).1,fun x e => (h x e).2⟩,
    fun ⟨l,r⟩ x e => ⟨l x e,r x e⟩⟩

example : let stuck := fun (_ _ _ : Unit) => False
          let any := fun _ : Unit => True
          must (route stuck any) (fun _ => False) () ∧
            ¬ pi stuck any (fun _ _ => True) () := by
  simp [must,route,pi,total]

-- The two quantifiers along context projection; domains may vary with context.
def pull (f : X → I) (p : I → Prop) (x : X) := p (f x)
def someAt (f : X → I) (p : X → Prop) := image (fun x i => f x = i) p
def allAt (f : X → I) (p : X → Prop) := must (fun i x => f x = i) p
theorem dependent (f : X → I) (p : X → Prop) (q : I → Prop) :
    (Le (someAt f p) q ↔ Le p (pull f q)) ∧
    (Le (pull f q) p ↔ Le q (allAt f p)) := by
  exact ⟨⟨fun h x a => h _ ⟨x,a,rfl⟩,fun h i ⟨x,a,e⟩ => e ▸ h x a⟩,
    ⟨fun h i a x e => h x (show q (f x) from e.symm ▸ a),fun h x a => h _ a x rfl⟩⟩

theorem reindex (A : I → X → Prop) (B : I → X → Prop) (s : Y → I) (y : Y) :
    ((∀ x, A (s y) x → B (s y) x) ↔ (∀ x, pull s (fun i => A i x) y →
      pull s (fun i => B i x) y)) ∧
    ((∃ x, A (s y) x ∧ B (s y) x) ↔ (∃ x, pull s (fun i => A i x) y ∧
      pull s (fun i => B i x) y)) := ⟨Iff.rfl,Iff.rfl⟩

def both (a b : X → Prop) := fun x => a x ∧ b x
def either (a b : X → Prop) := fun x => a x ∨ b x
theorem lattice (a b p : X → Prop) :
    (Le p (both a b) ↔ Le p a ∧ Le p b) ∧
    (Le (either a b) p ↔ Le a p ∧ Le b p) :=
  ⟨⟨fun h => ⟨fun x e => (h x e).1,fun x e => (h x e).2⟩,
    fun ⟨l,r⟩ x e => ⟨l x e,r x e⟩⟩,
   ⟨fun h => ⟨fun x e => h x (.inl e),fun x e => h x (.inr e)⟩,
    fun ⟨l,r⟩ x e => e.elim (l x) (r x)⟩⟩

-- Resource composition may fail. Wand quantifies only over compatible extensions.
def star (join : X → X → X → Prop) (p q : X → Prop) :=
  image (route join q) p
def combine (join : X → X → X → Prop) (p q : X → Prop) :=
  someAt Prod.snd (star join p q)
def wand (join : X → X → X → Prop) (q r : X → Prop) :=
  must (route join q) (pull Prod.snd r)

theorem frameAdj (join : X → X → X → Prop) (p q r : X → Prop) :
    Le (combine join p q) r ↔ Le p (wand join q r) :=
  ((dependent Prod.snd (star join p q) r).1).trans (adj _ _ _)

-- Forgetting information preserves a predicate iff the two approximations agree
-- on represented inputs. Empty fibers are deliberately excluded.
theorem erase (e : X → Y) (p : X → Prop) :
    (∃ q : Y → Prop, ∀ x, p x ↔ q (e x)) ↔ ∀ x, someAt e p (e x) → allAt e p (e x) := by
  constructor
  · rintro ⟨q,h⟩ x ⟨z,t,u⟩ y v
    exact (h y).mpr ((v.trans u.symm).symm ▸ (h z).mp t)
  · intro h
    exact ⟨someAt e p,fun x => ⟨fun a => ⟨x,a,rfl⟩,fun a => h x a x rfl⟩⟩

-- Inductive membership is the least pre-fixed point, assuming monotonicity.
def mu (F : (X → Prop) → X → Prop) (x : X) := ∀ p, Le (F p) p → p x
def Mono (F : (X → Prop) → X → Prop) := ∀ p q, Le p q → Le (F p) (F q)
theorem inductionRule (F : (X → Prop) → X → Prop) (p : X → Prop) (step : Le (F p) p) :
    Le (mu F) p := fun _ h => h p step

theorem unfoldMu (F : (X → Prop) → X → Prop) (m : Mono F) :
    ∀ x, mu F x ↔ F (mu F) x := by
  have closed : Le (F (mu F)) (mu F) :=
    fun x h p s => s x (m _ _ (inductionRule F p s) x h)
  exact fun x => ⟨inductionRule F _ (m _ _ closed) x,closed x⟩

end Origins

namespace Origins
variable {I V A R : Type}

-- One output includes the operation, its use plan and the resulting world when needed.
def implement (view : I → V) (ok : I → A → Prop) :=
  ∃ f : V → A, ∀ i, ok i (f (view i))

theorem uniform (view : I → V) (ok : I → A → Prop) :
    implement view ok ↔ ∀ v, ∃ a, ∀ i, view i = v → ok i a := by
  constructor
  · rintro ⟨f,h⟩ v
    exact ⟨f v,fun i e => e ▸ h i⟩
  · intro h
    exact ⟨fun v => (h v).choose,fun i => (h _).choose_spec i rfl⟩

-- Joint feasibility is stronger than separate erasure checks for each requirement.
theorem joint (view : I → V) (dep use own : I → A → Prop) :
    implement view (fun i a => dep i a ∧ use i a ∧ own i a) ↔
    ∀ v, ∃ a, (∀ i, view i = v → dep i a) ∧
      (∀ i, view i = v → use i a) ∧ (∀ i, view i = v → own i a) := by
  rw [uniform]
  constructor
  · intro h v
    obtain ⟨a,t⟩ := h v
    exact ⟨a,fun i e => (t i e).1,fun i e => (t i e).2.1,fun i e => (t i e).2.2⟩
  · intro h v
    obtain ⟨a,x,y,z⟩ := h v
    exact ⟨a,fun i e => ⟨x i e,y i e,z i e⟩⟩

-- A common plan may have different hidden witnesses, selected after refinement.
theorem hidden (view : I → V) (ok : I → A → R → Prop) :
    (∃ f : V → A, ∀ i, ∃ r, ok i (f (view i)) r) ↔
    ∀ v, ∃ a, ∀ i, view i = v → ∃ r, ok i a r :=
  uniform view (fun i a => ∃ r, ok i a r)

-- Graphs: totality plus uniqueness gives a function in the metatheory.
theorem graph (rel : I → A → Prop) :
    (∀ i, (∃ a, rel i a) ∧ ∀ a b, rel i a → rel i b → a = b) ↔
    ∃ f : I → A, ∀ i a, rel i a ↔ f i = a := by
  constructor
  · intro h
    exact ⟨fun i => (h i).1.choose,fun i a =>
      ⟨fun t => (h i).2 _ _ (h i).1.choose_spec t,fun e => e ▸ (h i).1.choose_spec⟩⟩
  · rintro ⟨f,h⟩ i
    exact ⟨⟨f i,(h i _).mpr rfl⟩,fun a b x y => ((h i a).mp x).symm.trans ((h i b).mp y)⟩

-- The two universal mapping properties, assuming a carrier with constructors.
theorem pairMap {S : Type} (f : S → I) (g : S → A) :
    ∃ p : S → I × A, (∀ s, (p s).1 = f s ∧ (p s).2 = g s) ∧
      ∀ q : S → I × A, (∀ s, (q s).1 = f s ∧ (q s).2 = g s) → q = p :=
  ⟨fun s => (f s,g s),fun _ => ⟨rfl,rfl⟩,fun _ h => funext fun s =>
    Prod.ext (h s).1 (h s).2⟩
theorem sumMap {S : Type} (f : I → S) (g : A → S) :
    ∃ p : I ⊕ A → S, ((∀ i, p (.inl i) = f i) ∧ (∀ a, p (.inr a) = g a)) ∧
      ∀ q : I ⊕ A → S, (∀ i, q (.inl i) = f i) → (∀ a, q (.inr a) = g a) → q = p := by
  refine ⟨Sum.elim f g,⟨fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro q l r
  funext x
  cases x with
  | inl i => exact l i
  | inr a => exact r a
end Origins

namespace Origins
variable {X Y Z : Type}

-- Program and argument each supply a share. Bind index, allowance, and effect
-- before forgetting any coordinates. A legal input must have a legal outcome.
structure Interaction (X Y Z : Type) where
  compatible : X → Y → Prop
  run : X → Y → Z → Prop
  useOK : X → Y → Z → Prop
  preserve : Y → Z → Prop

def service (k : Interaction X Y Z) (A : Y → Prop) (B : Y → Z → Prop) (x : X) :=
  ∀ y, A y → k.compatible x y →
    (∃ z, k.run x y z) ∧ ∀ z, k.run x y z → B y z ∧ k.useOK x y z ∧ k.preserve y z

-- A precondition computed from violations plus blocked inputs.
def fail (k : Interaction X Y Z) (A : Y → Prop) (B : Y → Z → Prop) (x : X) :=
  ∃ y, A y ∧ k.compatible x y ∧
    ((¬ ∃ z, k.run x y z) ∨ ∃ z, k.run x y z ∧ ¬ (B y z ∧ k.useOK x y z ∧ k.preserve y z))

theorem deny (k : Interaction X Y Z) (A : Y → Prop) (B : Y → Z → Prop) (x : X) :
    service k A B x ↔ ¬ fail k A B x := by
  constructor
  · rintro h ⟨y,a,c,e⟩
    obtain ⟨t,s⟩ := h y a c
    rcases e with e|⟨z,r,b⟩
    · exact e t
    · exact b (s z r)
  · intro h y a c
    exact ⟨Classical.byContradiction fun t => h ⟨y,a,c,.inl t⟩,
      fun z r => Classical.byContradiction fun b => h ⟨y,a,c,.inr ⟨z,r,b⟩⟩⟩

-- When the argument is erased the chosen action must be common. Hidden outcomes
-- may depend on the full input, but every possible outcome must meet the law.
theorem erasedService {I V : Type} (view : I → V)
    (k : I → Interaction X Y Z) (A : I → Y → Prop) (B : I → Y → Z → Prop) :
    implement view (fun i => service (k i) (A i) (B i)) ↔
    ∀ v, ∃ x, ∀ i, view i = v → ¬ fail (k i) (A i) (B i) x := by
  simp only [uniform,deny]

theorem foldUnique (z : X) (s : X → X) (b : Y) (step : Y → Y) (f g : X → Y)
    (a : f z = b) (c : g z = b)
    (d : ∀ x, f (s x) = step (f x)) (e : ∀ x, g (s x) = step (g x)) :
    Le (mu (fun p x => x = z ∨ ∃ t, p t ∧ s t = x)) (fun x => f x = g x) := by
  apply inductionRule
  rintro x (rfl|⟨t,h,rfl⟩)
  · exact a.trans c.symm
  · exact (d t).trans ((congrArg step h).trans (e t).symm)
end Origins

namespace Origins
variable {I J X Z : Type}

-- Genuine value-level families as a predicate presentation over common carriers.
-- In contrast to exists, the argument is retained as part of the result.
def pairs (A : I → X → Prop) (B : I → X → Z → Prop) (i : I) (p : X × Z) :=
  A i p.1 ∧ B i p.1 p.2
def sections (A : I → X → Prop) (B : I → X → Z → Prop) (i : I) (f : X → Z) :=
  ∀ x, A i x → B i x (f x)

theorem eval (A : I → X → Prop) (B : I → X → Z → Prop) (i : I) (f : X → Z) :
    sections A B i f ↔ ∀ x, A i x → pairs A B i (x,f x) :=
  ⟨fun h x a => ⟨a,h x a⟩,fun h x a => (h x a).2⟩

-- Curry a family indexed by the extended context without losing its witnesses.
theorem curry (A : I → X → Prop) (B : I → X → Z → Prop) (p : I × X → Z) :
    (∀ u, A u.1 u.2 → B u.1 u.2 (p u)) ↔
    ∀ i, sections A B i (fun x => p (i,x)) :=
  ⟨fun h i x => h (i,x),fun h u => h u.1 u.2⟩

theorem dependentSub (A : I → X → Prop) (B : I → X → Z → Prop) (s : J → I) :
    (sections (A ∘ s) (B ∘ s) = sections A B ∘ s) ∧
    (pairs (A ∘ s) (B ∘ s) = pairs A B ∘ s) := ⟨rfl,rfl⟩

-- Forgetting the argument loses the distinction between correlated alternatives.
example : let diag := fun x z : Bool => x = z
          let anti := fun x z : Bool => x ≠ z
          (∀ z, (∃ x, diag x z) ↔ ∃ x, anti x z) ∧
            ¬ (∀ x z, diag x z ↔ anti x z) := by decide
end Origins
