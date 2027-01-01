import research.CompositionOrigin.Vector

/-! Primitive tests form a polarity. Allowing primitive transformations
to compose changes the question: a largest set preserving an existing
quotient exists, but arbitrary separately sufficient extensions need
not be jointly sufficient. The example uses one unit of input budget. -/
namespace CompositionOrigin.Future
open CompositionOrigin
variable {X : Type}
abbrev Tests (X : Type) := (X → Prop) → Prop
abbrev Ops (X : Type) := (X → X) → Prop
abbrev Rel (X : Type) := X → X → Prop
def need (T : Tests X) (x y : X) := ∀ q, T q → (q x ↔ q y)
def allow (E : Rel X) (q : X → Prop) := ∀ x y, E x y → (q x ↔ q y)
theorem galois (T : Tests X) (E : Rel X) :
    (∀ q, T q → allow E q) ↔ ∀ x y, E x y → need T x y :=
  ⟨fun h x y e q a => h q a x y e,fun h q a x y e => h x y e q a⟩
theorem closed (T : Tests X) : need (allow (need T)) = need T := by
  funext x y
  exact propext ⟨fun h q a => h q (fun _ _ e => e q a),fun h _ a => a x y h⟩
def respects (E : Rel X) (f : X → X) := ∀ x y, E x y → E (f x) (f y)
theorem pull (T : Tests X) (f : X → X) :
    respects (need T) f ↔ ∀ q, T q → allow (need T) (q ∘ f) :=
  ⟨fun h q a x y e => h x y e q a,fun h x y e q a => h q a x y e⟩

variable (obs : X → Prop)
def lang (G : Ops X) : Language Unit (fun _ => X) where
  Op _ _ := Subtype G
  act f x := f.val x
  Test _ := Unit
  read _ x := obs x
def eqv (G : Ops X) (x y : X) := (lang obs G).Same (i:=()) x y
theorem maxEq (G : Ops X) (E : Rel X) (base : allow E obs)
    (h : ∀ f, G f → respects E f) {x y} (e : E x y) : eqv obs G x y := by
  let L := lang obs G
  have sound : L.Preserves (fun _ => E) :=
    ⟨fun _ a b r _ => (base a b r).mp,fun _ _ f => h f.val f.property⟩
  have rev : L.Preserves (fun _ a b => E b a) :=
    ⟨fun _ a b r _ => (base b a r).mpr,fun _ _ f a b r => h f.val f.property b a r⟩
  exact ⟨L.greatest sound e,L.greatest rev e⟩
theorem current (G : Ops X) : allow (eqv obs G) obs :=
  fun _ _ e => ⟨e.1 .done (),e.2 .done ()⟩
theorem step (G : Ops X) (f : X → X) (a : G f) : respects (eqv obs G) f := by
  intro x y e
  let op : (lang obs G).Op () () := ⟨f,a⟩
  exact ⟨(lang obs G).stable.2 op _ _ e.1,(lang obs G).stable.2 op _ _ e.2⟩

theorem maximal (G D : Ops X) (inc : ∀ f, G f → D f) :
    eqv obs D = eqv obs G ↔ ∀ f, D f → respects (eqv obs G) f := by
  constructor
  · intro e f h; rw [← e]; exact step obs D f h
  · intro h
    funext x y
    exact propext ⟨maxEq obs G _ (current obs D) (fun f a => step obs D f (inc f a)),
      maxEq obs D _ (current obs G) h⟩
theorem saturated (G : Ops X) : eqv obs (respects (eqv obs G)) = eqv obs G :=
  (maximal obs G _ (step obs G)).mpr (fun _ e => e)
namespace Demo
open Yuta.ResourceClients Yuta.ResourceClients.Erasure Yuta.ResourceClients.Dependent
def extra (u : Term) := Term.cat .x u
def A : Ops Term := fun f => f = extra
def B : Ops Term := fun f => f = compile
def AB : Ops Term := fun f => A f ∨ B f
def logical (u y : Term) := cap 1 (cost u) = cap 1 (cost y)
def phase (u y : Term) := (passes u ↔ passes y) ∧ (passes (compile u) ↔ passes (compile y))

theorem aloneA (u y : Term) : eqv passes A u y ↔ logical u y := by
  constructor
  · intro h
    exact distinguish _ _ (current passes A u y h)
      (current passes A _ _ (step passes A extra rfl u y h))
  · apply maxEq passes A logical
    · intro a b e
      simp only [logical,Fin.ext_iff,cap] at e
      rw [passesIff,passesIff]; omega
    · rintro f rfl a b e
      simp only [logical,Fin.ext_iff,cap,extra,cost] at *
      omega

theorem aloneB (u y : Term) : eqv passes B u y ↔ phase u y := by
  constructor
  · intro e
    exact ⟨current passes B _ _ e,current passes B _ _ (step passes B compile rfl u y e)⟩
  · apply maxEq passes B phase (fun _ _ h => h.1)
    rintro f rfl a b h
    exact ⟨h.2,by rw [twice,twice]; exact h.2⟩

theorem together (u y : Term) : eqv passes AB u y ↔ Same u y := by
  constructor
  · intro e
    have log (a b : Term) (h : eqv passes AB a b) :=
      distinguish _ _ (current passes AB a b h)
        (current passes AB _ _ (step passes AB extra (.inl rfl) a b h))
    exact Prod.ext (log u y e) (log _ _ (step passes AB compile (.inr rfl) u y e))
  · apply maxEq passes AB Same stable.check
    rintro f (rfl | rfl) a b h
    · exact stable.append a b h .x
    · exact stable.lower a b h

def enough (G : Ops Term) := ∀ u y, logical u y ∧ phase u y → eqv passes G u y
theorem split : enough A ∧ enough B ∧ ¬ enough AB := by
  refine ⟨fun u y h => (aloneA u y).mpr h.1,fun u y h => (aloneB u y).mpr h.2,?_⟩
  intro h
  have e := (together .x (.ghost .x)).mp (h _ _ ⟨rfl,by simp [phase,passesIff,cost,compile]⟩)
  exact (by unfold Same; decide : ¬ Same .x (.ghost .x)) e

theorem noRight : ¬ ∃ M : Ops Term, ∀ G, enough G ↔ ∀ f, G f → M f := by
  rintro ⟨M,h⟩
  apply split.2.2
  apply (h AB).mpr
  intro f e
  exact e.elim ((h A).mp split.1 f) ((h B).mp split.2.1 f)

/-- These four experiments suffice even for arbitrarily long words. -/
def probe (u : Term) : Bool × Bool × Bool × Bool :=
  let ok := fun a => decide (cost a ≤ 1)
  (ok u,ok (extra u),ok (compile u),ok (extra (compile u)))

theorem four (u y : Term) : eqv passes AB u y ↔ probe u = probe y := by
  rw [together]
  simp only [Same, both, use, probe, Prod.mk.injEq, Fin.ext_iff, cap,extra,cost,
    decide_eq_decide]
  omega

theorem six (t : Triangle 1) :
    ∃ u : Term, both 1 1 (use u) = t.val := by
  refine ⟨witness (sample t),?_⟩
  rw [realize]
  exact congrArg Subtype.val (onto t)

theorem substitutionFree (s : Term) :
    respects (eqv passes AB) (fun t => replace s t) ∧
    respects (eqv passes AB) (fun u => replace u s) := by
  have k (u y : Term) : eqv passes AB u y ↔ Vector.EqAt true u y :=
    (together u y).trans (Vector.recheck u y).symm
  have e : Vector.EqAt true s s := (Vector.recheck _ _).mpr rfl
  constructor
  · exact fun u y h => (k _ _).mpr (Vector.substitute e ((k _ _).mp h))
  · exact fun u y h => (k _ _).mpr (Vector.substitute ((k _ _).mp h) e)
end Demo
end CompositionOrigin.Future
