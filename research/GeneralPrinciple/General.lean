import Std
namespace General
variable {P X O K S : Type}

-- A problem's extension is a row of the satisfaction relation.
def Sol (R : P → X → Prop) (p : P) := {x // R p x}

theorem recover (R : P → X → Prop) (p : P) (x : X) :
    R p x ↔ ∃ y : Sol R p, y.val = x :=
  ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨y,e⟩ => e ▸ y.property⟩

theorem namesLost : ∃ R : Bool → Unit → Prop, R true = R false ∧ true ≠ false :=
  ⟨fun _ _ => True,rfl,by decide⟩

theorem existenceLost :
    ∃ R S : Bool → Prop, (∃ x, R x) ∧ (∃ x, S x) ∧ R ≠ S := by
  refine ⟨(· = true),(· = false),⟨true,rfl⟩,⟨false,rfl⟩,fun e => ?_⟩
  have h : true = false := Eq.mp (congrFun e true) rfl
  cases h

-- Observable labels can be replaced by the results of tests exactly
-- when the tests separate labels. No computable inverse is assumed.
theorem tests (T : K → O → Prop) :
    (∀ a b, (∀ k, T k a ↔ T k b) → a = b) ↔
    (∀ f g : Unit → O, (∀ k x, T k (f x) ↔ T k (g x)) → f = g) := by
  constructor
  · intro h f g e; exact funext fun x => h _ _ fun k => e k x
  · intro h a b e; exact congrFun (h (fun _ => a) (fun _ => b) (fun k _ => e k)) ()

theorem graph (obs : X → O) (x : X) :
    ∃ y, obs x = y ∧ ∀ z, obs x = z → z = y :=
  ⟨obs x,rfl,fun _ e => e.symm⟩

-- Acceptance and payload are independent when failure is not encoded in the payload.
theorem payloadLost :
    ∃ f g : Bool → Option Bool, (∀ x, (f x).isSome = (g x).isSome) ∧ f ≠ g :=
  ⟨some,fun x => some (!x),fun _ => rfl,fun h => by cases congrFun h true⟩

theorem verdictLost :
    ∃ R S : Bool → Prop, ∃ obs : Bool → Bool,
      (∀ x, R x → obs x = x) ∧ (∀ x, S x → obs x = x) ∧ R ≠ S := by
  obtain ⟨r,s,_,_,ne⟩ := existenceLost
  exact ⟨r,s,id,fun _ _ => rfl,fun _ _ => rfl,ne⟩

-- A complete future profile. No algebra is required for this part.
def Safe (F : X → K → O) (q : X → S) :=
  ∀ x y, q x = q y → F x = F y

def Image (q : X → S) := {s // ∃ x, q x = s}
def code (q : X → S) (x : X) : Image q := ⟨q x,x,rfl⟩

theorem minimal (F : X → K → O) (q : X → S) :
    Safe F q ↔ ∃ d : Image q → K → O, ∀ x, d (code q x) = F x := by
  constructor
  · intro h
    exact ⟨fun s => F (Classical.choose s.property),
      fun x => h _ x (Classical.choose_spec (code q x).property)⟩
  · rintro ⟨d,h⟩ x y e
    exact (h x).symm.trans ((congrArg d (Subtype.ext e)).trans (h y))

-- A summary that decodes all outcomes need not support its own updates.
theorem stable (q : X → S) (next : X → X) :
    (∀ x y, q x = q y → q (next x) = q (next y)) ↔
      ∃ update : Image q → Image q, ∀ x, update (code q x) = code q (next x) := by
  constructor
  · intro h
    exact ⟨fun s => code q (next (Classical.choose s.property)),
      fun x => Subtype.ext (h _ x (Classical.choose_spec (code q x).property))⟩
  · rintro ⟨u,h⟩ x y e
    exact congrArg Subtype.val ((h x).symm.trans ((congrArg u (Subtype.ext e)).trans (h y)))

theorem safeButUnstable :
    ∃ q : Nat → Bool, Safe (fun (_ : Nat) (_ : Nat) => true) q ∧
      ¬ ∃ u : Image q → Image q, ∀ x, u (code q x) = code q (x+1) := by
  refine ⟨fun n => n == 2,fun _ _ _ => rfl,fun h => ?_⟩
  have e := (stable _ (· + 1)).mpr h 0 1 rfl
  contradiction

-- Future experiments on typed fragments. Only matching boundaries compose.
structure Chain (I : Type) where
  Hom : I → I → Type
  join : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  assoc : ∀ {a b c d} (x : Hom a b) (y : Hom b c) (z : Hom c d),
    join (join x y) z = join x (join y z)

namespace Chain
variable {I : Type} (M : Chain I) {a b c d : I}
def future (o : M.Hom a d → O) (x : M.Hom a b) (z : M.Hom b d) := o (M.join x z)

theorem shift (o : M.Hom a d → O) (x : M.Hom a b) (y : M.Hom b c) :
    M.future o (M.join x y) = fun z => M.future o x (M.join y z) :=
  funext fun z => congrArg o (M.assoc x y z)

theorem right (o : M.Hom a d → O) (x x' : M.Hom a b)
    (e : M.future o x = M.future o x') (y : M.Hom b c) :
    M.future o (M.join x y) = M.future o (M.join x' y) := by
  rw [shift,shift,e]

-- Two-sided tests allow replacement in either position.
variable {s t : I}
def both (o : M.Hom s t → O) (x : M.Hom a b) (l : M.Hom s a) (r : M.Hom b t) :=
  o (M.join (M.join l x) r)

theorem congr (o : M.Hom s t → O) {x x' : M.Hom a b} {y y' : M.Hom b c}
    (hx : M.both o x = M.both o x') (hy : M.both o y = M.both o y') :
    M.both o (M.join x y) = M.both o (M.join x' y') := by
  funext l r
  have h := congrFun (congrFun hx l) (M.join y r)
  have k := congrFun (congrFun hy (M.join l x')) r
  simp only [both,M.assoc] at h k ⊢
  exact h.trans k
end Chain

-- Fixed observation f(false), composition left to right.
theorem notLeft :
    ∃ f g : Bool → Bool, (∀ h : Bool → Bool, h (f false) = h (g false)) ∧
      ∃ l : Bool → Bool, f (l false) ≠ g (l false) :=
  ⟨id, fun _ => false,fun _ => rfl,fun _ => true,by decide⟩

-- Composition is not fixed by the carrier, unit, validity and immediate observation.
def Law (m : Bool → Bool → Bool) :=
  (∀ x, m false x = x ∧ m x false = x) ∧ ∀ x y z, m (m x y) z = m x (m y z)

theorem missingJoin : ∃ m n, Law m ∧ Law n ∧ id (m true true) ≠ id (n true true) :=
  ⟨Bool.xor,Bool.or,by unfold Law; decide,by unfold Law; decide,by decide⟩

-- If the action on experiments is known, a separating profile fixes the operation.
theorem uniqueJoin (F : X → K → O) (sep : ∀ a b, F a = F b → a = b)
    (act : X → K → K) (m n : X → X → X)
    (hm : ∀ x y k, F (m x y) k = F x (act y k))
    (hn : ∀ x y k, F (n x y) k = F x (act y k)) : m = n := by
  funext x y
  exact sep _ _ (funext fun k => (hm x y k).trans (hn x y k).symm)

#print axioms minimal
#print axioms Chain.congr
#print axioms uniqueJoin
end General

namespace General
variable {X K O : Type}

-- Closure of the represented profiles is necessary and sufficient for
-- a realizing operation, up to choice. Uniqueness additionally needs separation.
theorem realizeJoin (F : X → K → O) (act : X → K → K) :
    (∀ x y, ∃ z, ∀ k, F z k = F x (act y k)) ↔
    ∃ m : X → X → X, ∀ x y k, F (m x y) k = F x (act y k) := by
  constructor
  · intro h
    exact ⟨fun x y => Classical.choose (h x y),fun x y => Classical.choose_spec (h x y)⟩
  · rintro ⟨m,h⟩ x y
    exact ⟨m x y,h x y⟩

theorem noSeparation :
    ∃ F : Bool → Unit → Bool, ∃ m n, Law m ∧ Law n ∧ m ≠ n ∧
      (∀ x y k, F (m x y) k = F x k) ∧ (∀ x y k, F (n x y) k = F x k) := by
  obtain ⟨m,n,a,b,e⟩ := missingJoin
  exact ⟨fun _ _ => true,m,n,a,b,fun h => e (by rw [h]),fun _ _ _ => rfl,fun _ _ _ => rfl⟩

-- Starting only with a verdict table over words, generate the residual states.
-- Composition of words is supplied by the chosen syntax.
def row (T : List X → O) (xs ys : List X) := T (xs ++ ys)
theorem residual (T : List X → O) (xs ys : List X) :
    row T (xs ++ ys) = row (row T xs) ys := by
  funext zs; simp [row]

theorem recoverTable (T : List X → O) (xs : List X) : row T xs [] = T xs := by
  simp [row]

-- A single test deciding success need not decide which solutions exist.
theorem allTests (R S : X → Prop) :
    (∀ p : X → Prop, (∃ x, p x ∧ R x) ↔ (∃ x, p x ∧ S x)) ↔
    (∀ x, R x ↔ S x) := by
  constructor
  · intro h x; simpa using h (fun y => y = x)
  · intro h p; simp only [h]

-- For actual solution witnesses, forgetting their proof-relevant data can
-- identify carriers that cannot even be put in bijection.
theorem witnessLoss : Nonempty Unit ∧ Nonempty Bool ∧
    ¬ ∃ f : Bool → Unit, ∀ a b, f a = f b → a = b := by
  refine ⟨⟨()⟩,⟨true⟩,?_⟩
  rintro ⟨f,h⟩
  cases h true false (Subsingleton.elim _ _)
end General

namespace General
variable {X K O : Type}

-- A single partial result table packages admission and the admitted payload.
-- This only works for observations made on success.
def pack (R : X → Prop) [DecidablePred R] (o : X → O) (x : X) : Option O :=
  if R x then some (o x) else none

theorem decode (R : X → Prop) [DecidablePred R] (o : X → O) (x : X) (y : O) :
    pack R o x = some y ↔ R x ∧ o x = y := by
  by_cases h : R x <;> simp [pack,h]

theorem packedEq (R S : X → Prop) [DecidablePred R] [DecidablePred S] (o u : X → O) :
    pack R o = pack S u ↔ (∀ x, R x ↔ S x) ∧ (∀ x, R x → o x = u x) := by
  constructor
  · intro e
    have h (x) (y) := (decode R o x y).symm.trans
      ((iff_of_eq (congrArg (fun f => f x = some y) e)).trans (decode S u x y))
    exact ⟨fun x => ⟨fun r => ((h x _).mp ⟨r,rfl⟩).1,fun s => ((h x _).mpr ⟨s,rfl⟩).1⟩,
      fun x r => ((h x _).mp ⟨r,rfl⟩).2.symm⟩
  · rintro ⟨h,e⟩
    funext x
    by_cases r : R x
    · simp [pack,r,(h x).mp r,e x r]
    · simp [pack,r,mt (h x).mpr r]

-- Canonical future profiles always update by precomposition if the test
-- family is closed. Truncating the family can break this property.
theorem closed (F : X → K → O) (step : X → X)
    (lift : K → K) (law : ∀ x k, F (step x) k = F x (lift k))
    {x y} (h : F x = F y) : F (step x) = F (step y) := by
  funext k
  rw [law,h,law]

theorem finiteHorizon (n : Nat) :
    ∃ f : Nat → Bool, (∀ k ≤ n, f (0+k) = f (1+k)) ∧
      f (1+n) ≠ f (2+n) := by
  refine ⟨fun i => decide (i = n+2),?_,?_⟩
  · intro k hk
    simp [show k ≠ n+2 by omega, show 1+k ≠ n+2 by omega]
  · simp [show 1+n ≠ n+2 by omega, show 2+n = n+2 by omega]

-- The two possible judgements agree if we forget the ordering of the two
-- answers, but disagree when a particular answer is requested.
theorem unlabelled :
    ∃ r s : Bool → Bool → Prop, (∀ p, (∃ x, r p x) ↔ (∃ x, s p x)) ∧
      (∀ x, (∃ p, r p x) ↔ (∃ p, s p x)) ∧ r ≠ s := by
  refine ⟨Eq, fun p x => (!p) = x, ?_, ?_, ?_⟩
  · intro p; exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
  · intro x; exact ⟨fun _ => ⟨!x,by simp⟩,fun _ => ⟨_,rfl⟩⟩
  · intro h
    have bad : (!true) = true := Eq.mp (congrFun (congrFun h true) true) rfl
    contradiction
end General
