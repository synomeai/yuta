import research.ResourceOrigin.CompositionBalance

/-! # When does spatial composition yield natural counts?

The abstract laws below do not mention numbers. Nat enters as a
representation of the generated stock, not as a primitive resource.
Conservation needs a hypothesis on primitive transitions. -/
namespace Yuta.ResourceAlgebra

structure Space (S : Type) where
  empty : S
  join : S → S → S
  unit : ∀ x, join empty x = x
  comm : ∀ x y, join x y = join y x
  assoc : ∀ x y z, join (join x y) z = join x (join y z)

variable {S : Type}
abbrev Step (S : Type) := S → S → Prop

def time (f g : Step S) : Step S := fun x z => ∃ y, f x y ∧ g y z
def space (A : Space S) (f g : Step S) : Step S := fun x y =>
  ∃ a b c d, x = A.join a b ∧ y = A.join c d ∧ f a c ∧ g b d

/-- All finite, nonempty compositions of a family of allowed steps. -/
inductive Built (A : Space S) (allowed : Step S → Prop) : Step S → Prop
  | atom {f} : allowed f → Built A allowed f
  | serial {f g} : Built A allowed f → Built A allowed g → Built A allowed (time f g)
  | split {f g} : Built A allowed f → Built A allowed g → Built A allowed (space A f g)

def Preserves {T : Type} (observe : S → T) (f : Step S) :=
  ∀ x y, f x y → observe x = observe y

/-- Under *all* maps conserving observed mass, copying requires an
idempotent and dropping requires the unit. -/
def Exact (x y : S) :=
  ∃ f : Step S, Preserves id f ∧ f x y

theorem exact_iff (x y : S) : Exact x y ↔ x = y := by
  exact ⟨fun ⟨_,h,p⟩ => h _ _ p,fun e => ⟨Eq,fun _ _ h => h,e⟩⟩

/-- Cancellation rules out a nonempty conservative diagonal. -/
theorem Space.diagonal (A : Space S) (can : ∀ x, Function.Injective (A.join x)) (x : S) :
    Exact x (A.join x x) ↔ x = A.empty := by
  rw [exact_iff]
  refine ⟨fun h => can x (h.symm.trans ((A.comm x _).trans (A.unit x)).symm),?_⟩
  rintro rfl
  exact (A.unit _).symm

/-- Any observation compatible with spatial composition is conserved by
all programs exactly when it is conserved by each generator. -/
theorem conservation {T : Type} (A : Space S) (obs : S → T)
    (congr : ∀ a b c d, obs a = obs c → obs b = obs d →
      obs (A.join a b) = obs (A.join c d)) (allowed : Step S → Prop) :
    (∀ f, Built A allowed f → Preserves obs f) ↔
    (∀ f, allowed f → Preserves obs f) := by
  constructor
  · exact fun h f p => h f (.atom p)
  · intro h f p
    induction p with
    | atom q => exact h _ q
    | serial _ _ l r =>
      rintro x z ⟨y,a,b⟩
      exact (l x y a).trans (r y z b)
    | split _ _ l r =>
      rintro _ _ ⟨a,b,c,d,rfl,rfl,i,j⟩
      exact congr a b c d (l a c i) (r b d j)

/-- One species of token. Generation is stated by induction over stocks.
Only adjoining one token must be cancellable. -/
structure Tokens (S : Type) extends Space S where
  token : S
  generated : ∀ P : S → Prop, P empty → (∀ x, P x → P (join token x)) → ∀ x, P x
  fresh : ∀ x, join token x ≠ empty
  cancel : Function.Injective (join token)

namespace Tokens
variable (A : Tokens S)

def stock : Nat → S
  | 0 => A.empty
  | n+1 => A.join A.token (stock n)

theorem add (m n : Nat) : A.stock (m+n) = A.join (A.stock m) (A.stock n) := by
  induction m with
  | zero => simp [stock,A.unit]
  | succ m ih => rw [Nat.succ_add,stock,ih,stock,A.assoc]

theorem onto : ∀ x, ∃ n, A.stock n = x := by
  apply A.generated
  · exact ⟨0,rfl⟩
  · rintro x ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩

theorem unique : Function.Injective A.stock := by
  intro m
  induction m with
  | zero =>
    rintro (_|n) h
    · rfl
    · exact (A.fresh _ h.symm).elim
  | succ m ih =>
    rintro (_|n) h
    · exact (A.fresh _ h).elim
    · exact congrArg Nat.succ (ih (A.cancel h))

/-- Cancellation by a single token extends to every stock. -/
theorem cancel_join (x : S) : Function.Injective (A.join x) := by
  obtain ⟨i,rfl⟩ := A.onto x
  intro y z
  obtain ⟨j,rfl⟩ := A.onto y
  obtain ⟨k,rfl⟩ := A.onto z
  simp [← A.add,A.unique.eq_iff]

/-- Every stock has a unique natural coordinate. No choice of inverse
or runtime representation is needed. -/
theorem coordinate (x : S) : ∃ n, A.stock n = x ∧ ∀ m, A.stock m = x → m = n := by
  obtain ⟨n,rfl⟩ := A.onto x
  exact ⟨n,rfl,fun _ e => A.unique e⟩

def readStep (f : Step S) : Step Nat := fun i j => f (A.stock i) (A.stock j)

theorem readTime (f g : Step S) : A.readStep (time f g) =
    time (A.readStep f) (A.readStep g) := by
  funext x y; apply propext
  constructor
  · rintro ⟨s,h,k⟩
    obtain ⟨n,rfl⟩ := A.onto s
    exact ⟨n,h,k⟩
  · rintro ⟨n,h,k⟩; exact ⟨A.stock n,h,k⟩

end Tokens

def natural : Space Nat := ⟨0,Nat.add,Nat.zero_add,Nat.add_comm,Nat.add_assoc⟩

theorem Tokens.readSpace (A : Tokens S) (f g : Step S) :
    A.readStep (space A.toSpace f g) = space natural (A.readStep f) (A.readStep g) := by
  funext x y; apply propext
  constructor
  · rintro ⟨a,b,c,d,h,k,i,j⟩
    obtain ⟨p,rfl⟩ := A.onto a
    obtain ⟨q,rfl⟩ := A.onto b
    obtain ⟨r,rfl⟩ := A.onto c
    obtain ⟨s,rfl⟩ := A.onto d
    exact ⟨p,q,r,s,A.unique (h.trans (A.add p q).symm),
      A.unique (k.trans (A.add r s).symm),i,j⟩
  · rintro ⟨p,q,r,s,rfl,rfl,i,j⟩
    exact ⟨_,_,_,_,A.add p q,A.add r s,i,j⟩

/-- A transaction exchanges its input for its output, leaving an
arbitrary external frame unchanged. -/
def exchange (A : Space S) (a b : S) : Step S := fun x y =>
  ∃ z, x = A.join a z ∧ y = A.join b z

open Yuta.ResourceBalance

theorem readExchange (A : Tokens S) (u : Flow) :
    A.readStep (exchange A.toSpace (A.stock u.need) (A.stock u.give)) = u.rel := by
  funext x y; apply propext
  rw [Flow.frame]
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨n,rfl⟩ := A.onto z
    exact ⟨n,A.unique (h.trans (A.add _ _).symm),A.unique (k.trans (A.add _ _).symm)⟩
  · rintro ⟨n,rfl,rfl⟩
    exact ⟨A.stock n,A.add _ _,A.add _ _⟩

theorem timeFlow (u v : Flow) : time u.rel v.rel = (u.seq v).rel := by
  funext x y; exact propext (Flow.compose u v x y).symm

theorem spaceFlow (u v : Flow) : space natural u.rel v.rel = (u.parallel v).rel := by
  funext x y; exact propext (Flow.split u v x y).symm

/-- Two owners hold stocks separately. Their total forgets location. -/
def owners (A : Space S) : Space (S × S) where
  empty := (A.empty,A.empty)
  join x y := (A.join x.1 y.1,A.join x.2 y.2)
  unit x := by simp [A.unit]
  comm x y := by simp [A.comm]
  assoc x y z := by simp [A.assoc]

def total (A : Space S) (x : S × S) := A.join x.1 x.2

theorem regroup (A : Space S) (x y : S × S) :
    total A ((owners A).join x y) = A.join (total A x) (total A y) := by
  simp only [total,owners,A.assoc]
  rw [← A.assoc y.1 x.2, A.comm y.1 x.2,A.assoc]

def transfer (A : Space S) (z : S) :=
  exchange (owners A) (z,A.empty) (A.empty,z)

/-- Arbitrary transfers conserve the total, even in a noncancellative
space. The proof does not need the representation by natural counts. -/
theorem transfers (A : Space S) :
    ∀ f, Built (owners A) (fun g => ∃ z, g = transfer A z) f → Preserves (total A) f := by
  apply (conservation (owners A) (total A) (by
    intro a b c d i j; rw [regroup,regroup,i,j]) _).mpr
  rintro f ⟨z,rfl⟩ _ _ ⟨w,rfl,rfl⟩
  rw [regroup,regroup]
  exact congrArg (fun x => A.join x (total A w)) (A.comm z A.empty)

/-- The same operations can also host a primitive that creates stock. -/
theorem mint (A : Tokens S) :
    ¬ Preserves id (exchange A.toSpace A.empty A.token) := by
  intro h
  have e := h _ _ ⟨A.empty,rfl,rfl⟩
  exact A.fresh A.empty (e.symm.trans (A.unit A.empty))

/-- A generated space with a fresh but noncancellable unit of stock.
It observes only presence, so no faithful additive count exists. -/
def presence : Space Bool :=
  ⟨false,Bool.or,by decide,by decide,by decide⟩

theorem collapse :
    (∀ P : Bool → Prop, P presence.empty →
      (∀ x, P x → P (presence.join true x)) → ∀ x, P x) ∧
    (∀ x, presence.join true x ≠ presence.empty) ∧
    ¬ ∃ count : Bool → Nat, count true = 1 ∧
      ∀ x y, count (presence.join x y) = count x + count y := by
  refine ⟨?_,by decide,?_⟩
  · intro P z step x
    cases x
    · exact z
    · exact step false z
  · rintro ⟨count,h,k⟩
    have e : count true = count true + count true := k true true
    omega

/-- Cancellation alone permits wraparound. -/
theorem wraparound :
    Function.Injective (Bool.xor true) ∧ Bool.xor true true = false ∧
    ¬ ∃ count : Bool → Nat, count false = 0 ∧ count true = 1 ∧
      ∀ x y, count (Bool.xor x y) = count x + count y := by
  refine ⟨?_,rfl,?_⟩
  · intro a b; cases a <;> cases b <;> decide
  · rintro ⟨count,z,o,h⟩
    have e : count false = count true + count true := h true true
    omega

/-- Fresh cancellable tokens may still miss a second independent stock. -/
theorem independentStock :
    let next := fun p : Nat × Nat => (p.1+1,p.2)
    Function.Injective next ∧ (∀ p, next p ≠ (0,0)) ∧
    ¬ (∀ P : Nat × Nat → Prop, P (0,0) → (∀ p, P p → P (next p)) → ∀ p, P p) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨a,b⟩; simp
  · intro p; simp
  · intro gen
    exact (by decide : (1:Nat) ≠ 0) (gen (fun p => p.2 = 0) rfl (fun _ h => h) (0,1))

#print axioms conservation
#print axioms Tokens.add
#print axioms Tokens.onto
#print axioms Tokens.unique
#print axioms Tokens.coordinate
#print axioms Tokens.readTime
#print axioms Tokens.readSpace
#print axioms readExchange
#print axioms timeFlow
#print axioms spaceFlow
#print axioms regroup
#print axioms transfers
#print axioms mint
#print axioms collapse
#print axioms wraparound
#print axioms independentStock
end Yuta.ResourceAlgebra
