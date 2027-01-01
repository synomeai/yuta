import Yuta.Kernel_ResourceOrigin_Flow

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

/-- A single generator. No spatial composition is required. -/
structure Tokens (S : Type) where
  empty : S
  next : S → S
  generated : ∀ P : S → Prop, P empty → (∀ x, P x → P (next x)) → ∀ x, P x
  fresh : ∀ x, next x ≠ empty
  cancel : Function.Injective next

namespace Tokens
variable (A : Tokens S)

def token := A.next A.empty

def stock : Nat → S
  | 0 => A.empty
  | n+1 => A.next (stock n)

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

/-- Every stock has a unique natural coordinate. No choice of inverse
or runtime representation is needed. -/
theorem coordinate (x : S) : ∃ n, A.stock n = x ∧ ∀ m, A.stock m = x → m = n := by
  obtain ⟨n,rfl⟩ := A.onto x
  exact ⟨n,rfl,fun _ e => A.unique e⟩

/-- Spatial composition is already total and single-valued as a relation.
No choice of a function from the coordinate witnesses is needed. -/
def Joined (x y z : S) :=
  ∃ m n, A.stock m = x ∧ A.stock n = y ∧ A.stock (m+n) = z

theorem joined_stock (m n : Nat) (z : S) :
    A.Joined (A.stock m) (A.stock n) z ↔ A.stock (m+n) = z := by
  constructor
  · rintro ⟨i,j,h,k,e⟩
    exact A.unique h ▸ A.unique k ▸ e
  · exact fun e => ⟨m,n,rfl,rfl,e⟩

theorem join_unique (x y : S) : ∃ z, A.Joined x y z ∧ ∀ t, A.Joined x y t → t = z := by
  obtain ⟨m,rfl⟩ := A.onto x
  obtain ⟨n,rfl⟩ := A.onto y
  exact ⟨_,⟨m,n,rfl,rfl,rfl⟩,fun _ h => ((A.joined_stock m n _).mp h).symm⟩

/-- An implementation may expose an executable join. Its two recursion
equations suffice to show that it computes the graph above. -/
structure Rules (op : S → S → S) : Prop where
  unit : ∀ x, op A.empty x = x
  shift : ∀ x y, op (A.next x) y = A.next (op x y)

section
variable {A} {op : S → S → S} (r : A.Rules op)
include r

theorem Rules.add (m n : Nat) : A.stock (m+n) = op (A.stock m) (A.stock n) := by
  induction m with
  | zero => simp [stock,r.unit]
  | succ m ih => rw [Nat.succ_add,stock,ih,stock,r.shift]

theorem Rules.joined (x y z : S) : A.Joined x y z ↔ op x y = z := by
  obtain ⟨m,rfl⟩ := A.onto x
  obtain ⟨n,rfl⟩ := A.onto y
  rw [A.joined_stock,r.add]

theorem Rules.unique {other : S → S → S} (q : A.Rules other) : other = op := by
  funext x y
  induction x using A.generated
  · rw [q.unit,r.unit]
  · intro x ih; rw [q.shift,r.shift,ih]

theorem Rules.token_join (x : S) : op A.token x = A.next x := by
  rw [token,r.shift,r.unit]

theorem Rules.comm (x y : S) : op x y = op y x := by
  obtain ⟨m,rfl⟩ := A.onto x
  obtain ⟨n,rfl⟩ := A.onto y
  rw [← r.add,← r.add,Nat.add_comm]

theorem Rules.assoc (x y z : S) : op (op x y) z = op x (op y z) := by
  induction x using A.generated
  · rw [r.unit,r.unit]
  · intro x ih; rw [r.shift,r.shift,r.shift,ih]

def Rules.toSpace (r : A.Rules op) : Space S := ⟨A.empty,op,r.unit,r.comm,r.assoc⟩

/-- Cancellation by a single token extends to every stock. -/
theorem Rules.cancel_join (x : S) : Function.Injective (op x) := by
  obtain ⟨i,rfl⟩ := A.onto x
  intro y z
  obtain ⟨j,rfl⟩ := A.onto y
  obtain ⟨k,rfl⟩ := A.onto z
  simp [← r.add,A.unique.eq_iff]

end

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

theorem Tokens.Rules.readSpace {A : Tokens S} {op : S → S → S} (rule : A.Rules op) (f g : Step S) :
    A.readStep (space rule.toSpace f g) = space natural (A.readStep f) (A.readStep g) := by
  funext x y; apply propext
  constructor
  · rintro ⟨a,b,c,d,h,k,i,j⟩
    obtain ⟨p,rfl⟩ := A.onto a
    obtain ⟨q,rfl⟩ := A.onto b
    obtain ⟨r,rfl⟩ := A.onto c
    obtain ⟨s,rfl⟩ := A.onto d
    exact ⟨p,q,r,s,A.unique (h.trans (rule.add p q).symm),
      A.unique (k.trans (rule.add r s).symm),i,j⟩
  · rintro ⟨p,q,r,s,rfl,rfl,i,j⟩
    exact ⟨_,_,_,_,rule.add p q,rule.add r s,i,j⟩

/-- A transaction exchanges its input for its output, leaving an
arbitrary external frame unchanged. -/
def exchange (A : Space S) (a b : S) : Step S := fun x y =>
  ∃ z, x = A.join a z ∧ y = A.join b z

def Tokens.trade (A : Tokens S) (a b : S) : Step S := fun x y =>
  ∃ z, A.Joined a z x ∧ A.Joined b z y

theorem Tokens.Rules.trade_eq {A : Tokens S} {op : S → S → S} (r : A.Rules op) (a b : S) :
    A.trade a b = exchange r.toSpace a b := by
  funext x y
  simp only [Tokens.trade,r.joined,exchange,Tokens.Rules.toSpace,eq_comm]

open Yuta.ResourceBalance

theorem readExchange (A : Tokens S) (u : Flow) :
    A.readStep (A.trade (A.stock u.need) (A.stock u.give)) = u.rel := by
  funext x y; apply propext
  rw [Flow.frame]
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨n,rfl⟩ := A.onto z
    rw [A.joined_stock,A.unique.eq_iff] at h k
    exact ⟨n,h.symm,k.symm⟩
  · rintro ⟨n,rfl,rfl⟩
    exact ⟨A.stock n,⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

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
    ¬ Preserves id (A.trade A.empty A.token) := by
  intro h
  exact A.fresh A.empty (h A.empty A.token
    ⟨A.empty,⟨0,0,rfl,rfl,rfl⟩,⟨1,0,rfl,rfl,rfl⟩⟩).symm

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
#print axioms Tokens.join_unique
#print axioms Tokens.Rules.unique
#print axioms Tokens.Rules.trade_eq
#print axioms Tokens.Rules.comm
#print axioms Tokens.Rules.assoc
#print axioms Tokens.Rules.add
#print axioms Tokens.onto
#print axioms Tokens.unique
#print axioms Tokens.coordinate
#print axioms Tokens.readTime
#print axioms Tokens.Rules.readSpace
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
