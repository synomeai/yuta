import research.StructuralOrigin.CopyDrop
import research.ResourceOrigin.ResourceSemantics

/-! Which facts about a type argument must survive substitution?

The kernel section concerns the actual structural rules. The rest
is an alternative model of callable interfaces, not new kernel syntax.
An abstract input can be wired to n handles. Each handle has a schedule
of calls. Fuel is supplied externally and is shared by the whole schedule;
copying a handle never copies that fuel. Idle handles are returned to the
caller; an empty list requests disposal. No observation of return values. -/
namespace Yuta.ParameterSafety
open CopyDrop ResourceBalance

section Kernel
open Yuta.Typing Yuta.Term Yuta.Structural Yuta.Admission Yuta.ResourceSemantics

/-- In the current structural test, preserving a positive mark is
equivalent to supporting *all* output arities, including zero. -/
theorem kernelReplacement (d : Sig) (m : Mask) (x : Expr) :
    Stable d (fun i => match i with | 0 => true | n+1 => m n) m (insert x) ↔
    ∀ n, Supports d m x n := by
  refine (stableCopy d m x).trans ?_
  obtain ⟨z,t,all⟩ := current d m x
  exact ⟨fun h n => (all n).mpr (.inr ⟨z.mpr h,t.mpr h⟩),fun h => t.mp (h 2)⟩

/-- For function types the present language ties all structural
arities to the declared call mode. This says nothing about the
behavior of an arbitrary external implementation. -/
theorem kernelFunction (d : Sig) (m : Mask) (k : YutaUsage.Calls)
    (b : YutaUsage.Grant) (a t : Expr) :
    Stable d (fun i => match i with | 0 => true | n+1 => m n) m
      (insert (.pi k b a t)) ↔ k = .many := by
  refine (stableCopy d m _).trans ?_
  constructor
  · rintro ⟨v,h,p⟩
    obtain ⟨_,_,rfl,_,_⟩ := h.pi
    cases k <;> simp_all [Yuta.Admission.copies]
  · rintro rfl
    exact ⟨_,.refl,by simp [Yuta.Admission.copies]⟩

open Yuta.Metatheory Yuta.ClosureBalance in
/-- Only the call annotation may change. For an already admitted
single-call lambda, all output counts other than one have exactly
the same criterion: the captured demand fits twice. -/
theorem available {D : Fams} {S : Scope} {b : YutaUsage.Grant} {a e t : Expr} {u : Uses}
    (one : TermOK D S (.lam .once b a e) (.pi .once b a t) u) (n : Nat) :
    (∃ k, TermOK D S (.lam k b a e) (.pi k b a t) u ∧
      Supports D.sig (marks S.ctx) (S.at_ (.pi k b a t)) n) ↔
    n = 1 ∨ Budget S.frame (plus u u) := by
  rw [← Composition.twice one.2.2, unlimited, ← copyableChoice one]
  simp only [supports_iff]
  constructor
  · rintro ⟨k,h,rfl|c⟩
    · exact .inl rfl
    · exact .inr ⟨k,h,c⟩
  · rintro (rfl|⟨k,h,c⟩)
    · exact ⟨.once,one,.inl rfl⟩
    · exact ⟨k,h,.inr c⟩
end Kernel

/-! Natural stock experiments. -/
def Atomic (n : Nat) := 0 < n ∧ ∀ a b : Nat, a + b = n → a = 0 ∨ b = 0

theorem atom (n : Nat) : Atomic n ↔ n = 1 := by
  constructor
  · rintro ⟨p,h⟩
    have := h 1 (n-1) (by omega)
    omega
  · rintro rfl
    exact ⟨by decide,fun a b e => by omega⟩

theorem independent (n : Nat) (p q : Nat → Prop)
    (h : ∀ x y, x+y ≤ n ↔ p x ∧ q y) : n = 0 := by
  have a := ((h n 0).mp (by omega)).1
  have b := ((h 0 n).mp (by omega)).2
  have := (h n n).mpr ⟨a,b⟩
  omega

theorem distribute (n x y : Nat) :
    x+y ≤ n ↔ ∃ a b, a+b=n ∧ x≤a ∧ y≤b :=
  ⟨fun h => ⟨x,n-x,by omega⟩,by rintro ⟨a,b,r,s,t⟩; omega⟩

theorem noPositiveCopy {V : Type} (mass : V → Nat) (v : V)
    (ok : mass v + mass v ≤ mass v) : mass v = 0 := by omega

/-- No positive stock is required for the handles themselves.
Only the separate fuel component is consumed by a call. -/
structure Interface where
  dup : Prop
  discard : Prop
  fuel : Nat
  ready : 0 < fuel
  refund : Nat
  bounded : refund ≤ 1

def Can (a : Interface) (n : Nat) := ∃ left, (uses a.refund n).rel a.fuel left

theorem calls (a : Interface) (n : Nat) :
    Can a n ↔ a.refund = 1 ∨ n ≤ a.fuel := by
  have h (k j : Nat) : (∃ left, (uses a.refund j).rel k left) ↔
      j = 0 ∨ (0 < k ∧ (a.refund = 1 ∨ j ≤ k)) := by
    induction j generalizing k with
    | zero => exact iff_of_true ⟨k,by simp [uses,Flow.rel]⟩ (.inl rfl)
    | succ j ih =>
      have := a.bounded
      simp only [uses,Flow.compose]
      constructor
      · rintro ⟨z,m,p,q⟩
        have := (ih m).mp ⟨z,q⟩
        simp only [Flow.rel] at p
        omega
      · intro e
        obtain ⟨z,q⟩ := (ih (k+a.refund-1)).mpr (by omega)
        exact ⟨z,k+a.refund-1,by simp only [Flow.rel]; omega,q⟩
  unfold Can
  rw [h]
  have := a.ready
  omega

def Safe (a : Interface) (w : List Nat) :=
  Generated a.dup a.discard 1 w.length ∧ Can a w.sum

def Copies (a : Interface) := Safe a [0,0]
def Drops (a : Interface) := Safe a []
def Repeats (a : Interface) := ∀ n, Safe a [n]

theorem copyTest (a : Interface) : Copies a ↔ a.dup := by
  simp [Copies,Safe,exactGenerated,calls]

theorem dropTest (a : Interface) : Drops a ↔ a.discard := by
  simp [Drops,Safe,exactGenerated,calls]

theorem oneHandle (a : Interface) (n : Nat) :
    Safe a [n] ↔ a.refund = 1 ∨ n ≤ a.fuel := by
  simp [Safe,exactGenerated,calls]

theorem repeatTest (a : Interface) : Repeats a ↔ a.refund = 1 := by
  constructor
  · intro h
    have := (oneHandle ..).mp (h (a.fuel+1))
    omega
  · exact fun e n => (oneHandle ..).mpr (.inl e)

/-- The exact requirements of a concrete client. -/
theorem principal (a : Interface) (w : List Nat) :
    Safe a w ↔ (w.length = 0 → Drops a) ∧ (2 ≤ w.length → Copies a) ∧
      (a.fuel < w.sum → Repeats a) := by
  rw [Safe,exactGenerated,calls,dropTest,copyTest,repeatTest]
  grind

/-- All possible programs over a finite or infinite family of parameters.
Repeated demands on a single argument must be combined into one schedule
before checking. Distinct parameters have separate fuel accounts. -/
def Refines (a b : Interface) := ∀ w, Safe a w → Safe b w

theorem replacementCriterion (a b : Interface) :
    Refines a b ↔ (Copies a → Copies b) ∧ (Drops a → Drops b) ∧
      (Repeats b ∨ (¬ Repeats a ∧ a.fuel ≤ b.fuel)) := by
  constructor
  · intro h
    refine ⟨h _,h _,?_⟩
    by_cases r : Repeats b
    · exact .inl r
    · have q := (oneHandle b a.fuel).mp (h _ ((oneHandle ..).mpr (.inr (Nat.le_refl _))))
      exact .inr ⟨fun p => r (fun n => h _ (p n)),q.resolve_left (mt (repeatTest b).mpr r)⟩
  · rintro ⟨c,d,k⟩ w p
    obtain ⟨x,y,z⟩ := (principal ..).mp p
    apply (principal ..).mpr
    refine ⟨fun e => d (x e),fun e => c (y e),fun e => ?_⟩
    rcases k with r|⟨u,v⟩
    · exact r
    · exact False.elim (u (z (by omega)))

def Program {I : Type} (env : I → Interface) (w : I → List Nat) :=
  ∀ i, Safe (env i) (w i)

theorem substitution {I J : Type} (src : I → Interface) (dst : J → Interface)
    (σ : I → J) :
    (∀ w, Program src w → Program (dst ∘ σ) w) ↔
    ∀ i, Refines (src i) (dst (σ i)) := by
  classical
  constructor
  · intro h i w ok
    let p := fun j => if j = i then w else [0]
    have legal : Program src p := by
      intro j
      unfold p
      split
      · rename_i e; exact e.symm ▸ ok
      · exact (oneHandle ..).mpr (.inr (Nat.zero_le _))
    simpa [p] using h p legal i
  · exact fun k w h i => k i _ (h i)

/-- A restricted policy is sufficient precisely if it rules out
every missing structural action and excess call demanded by its clients. -/
theorem admissible (P : List Nat → Prop) (a : Interface) :
    (∀ w, P w → Safe a w) ↔
      (P [] → Drops a) ∧
      ((∃ w, P w ∧ 2 ≤ w.length) → Copies a) ∧
      ((∃ w, P w ∧ a.fuel < w.sum) → Repeats a) := by
  constructor
  · intro h
    exact ⟨h [], fun ⟨w,p,k⟩ => ((principal ..).mp (h w p)).2.1 k,
      fun ⟨w,p,k⟩ => ((principal ..).mp (h w p)).2.2 k⟩
  · rintro ⟨d,c,r⟩ w p
    exact (principal ..).mpr ⟨fun e => d (List.length_eq_zero_iff.mp e ▸ p),
      fun k => c ⟨w,p,k⟩,fun k => r ⟨w,p,k⟩⟩

/-- On a single-token account every strict schedule either consumes
the resource on the first call or restores it on every call. -/
theorem unitCriterion {a b : Interface} (ha : Atomic a.fuel) (hb : Atomic b.fuel) :
    Refines a b ↔ (Copies a → Copies b) ∧ (Drops a → Drops b) ∧
      (Repeats a → Repeats b) := by
  rw [replacementCriterion,(atom _).mp ha,(atom _).mp hb]
  grind

abbrev Bits := Bool × Bool × Bool

def instanceOf (p : Bits) : Interface :=
  ⟨p.1 = true,p.2.1 = true,1,by decide,p.2.2.toNat,by cases p.2.2 <;> decide⟩

theorem eight (c d r : Bool) :
    (Copies (instanceOf (c,d,r)) ↔ c = true) ∧
    (Drops (instanceOf (c,d,r)) ↔ d = true) ∧
    (Repeats (instanceOf (c,d,r)) ↔ r = true) := by
  cases r <;> simp [copyTest,dropTest,repeatTest,instanceOf]

/-- Three probes characterize every safe schedule in the unit fragment. -/
theorem probes {a b : Interface} (ha : Atomic a.fuel) (hb : Atomic b.fuel) :
    Refines a b ↔ (Safe a [0,0] → Safe b [0,0]) ∧ (Safe a [] → Safe b []) ∧
      (Safe a [2] → Safe b [2]) := by
  rw [unitCriterion ha hb,oneHandle,oneHandle,repeatTest,repeatTest,
      (atom _).mp ha,(atom _).mp hb]
  simp [Copies,Drops]

theorem minimal {B : Type} (code : Interface → B)
    (exactly : ∀ a b, code a = code b → Refines a b)
    (p q : Bits) (e : code (instanceOf p) = code (instanceOf q)) : p = q := by
  have h (i j : Bits) (g : Refines (instanceOf i) (instanceOf j)) :
      (i.1 = true → j.1 = true) ∧ (i.2.1 = true → j.2.1 = true) ∧
      (i.2.2 = true → j.2.2 = true) := by
    obtain ⟨a,b,c⟩ := (unitCriterion (a := instanceOf i) (b := instanceOf j)
      ((atom _).mpr rfl) ((atom _).mpr rfl)).mp g
    simp only [copyTest,dropTest,repeatTest,instanceOf] at a b c
    exact ⟨a,b,by simpa using c⟩
  have m := h p q (exactly _ _ e)
  have n := h q p (exactly _ _ e.symm)
  have equal (x y : Bool) (a : x = true → y = true) (b : y = true → x = true) : x = y := by
    cases x <;> cases y <;> simp_all
  exact Prod.ext (equal _ _ m.1 n.1)
    (Prod.ext (equal _ _ m.2.1 n.2.1) (equal _ _ m.2.2 n.2.2))

/-- Using the second handle is not free. Two independent schedules
on the same account cannot be checked separately. -/
theorem sharedFuel :
    let a := instanceOf (true,true,false)
    Copies a ∧ Drops a ∧ Safe a [1] ∧ ¬ Safe a [1,1] ∧ ¬ Repeats a := by
  simp [copyTest,dropTest,Safe,exactGenerated,calls,repeatTest,instanceOf]

theorem reusableOnly :
    let a := instanceOf (false,false,true)
    Repeats a ∧ ¬ Copies a ∧ ¬ Drops a := by
  simp [copyTest,dropTest,repeatTest,instanceOf]

def limitedFuel (n : Nat) : Interface := ⟨False,False,n+1,by omega,0,by decide⟩

theorem arbitraryLimits (m n : Nat) :
    Refines (limitedFuel m) (limitedFuel n) ↔ m ≤ n := by
  simp [replacementCriterion,copyTest,dropTest,repeatTest,limitedFuel]

theorem noFixedProfile {B : Type} (code : Interface → B)
    (exactly : ∀ a b, code a = code b → Refines a b) :
    Function.Injective (fun n => code (limitedFuel n)) := by
  intro i j h
  exact Nat.le_antisymm ((arbitraryLimits i j).mp (exactly _ _ h))
    ((arbitraryLimits j i).mp (exactly _ _ h.symm))

/-- A single copy bit suffices for directed replacement on a family
exactly when the other requirements follow monotonically from it. -/
theorem copyAlone (F : Interface → Prop) (unit : ∀ a, F a → Atomic a.fuel) :
    (∀ a b, F a → F b → (Copies a → Copies b) → Refines a b) ↔
    ∀ a b, F a → F b → (Copies a → Copies b) →
      (Drops a → Drops b) ∧ (Repeats a → Repeats b) := by
  constructor
  · exact fun h a b x y e => ((unitCriterion (unit a x) (unit b y)).mp (h a b x y e)).2
  · exact fun h a b x y e => (unitCriterion (unit a x) (unit b y)).mpr ⟨e,h a b x y e⟩

/-- If a client may use fresh handles instead of repeating on the
same one, and each call's external fuel is supplied separately, only
positive fanout is at issue. No claim of stateful result equality. -/
def FreshCalls (a : Interface) (n : Nat) :=
  Generated a.dup a.discard 1 n ∧ ∀ _ : Fin n, Can a 1

theorem fresh (a : Interface) :
    (∀ n, FreshCalls a (n+1)) ↔ Copies a := by
  have once : Can a 1 := (calls ..).mpr (.inr a.ready)
  rw [copyTest]
  constructor
  · intro h
    simpa [exactGenerated] using (h 1).1
  · refine fun c n => ⟨(exactGenerated ..).mpr ?_,fun _ => once⟩
    rcases n with _|n
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨by omega,c⟩)

theorem freshAll (a : Interface) :
    (∀ n, FreshCalls a n) ↔ Copies a ∧ Drops a := by
  constructor
  · intro h
    exact ⟨(fresh a).mp (fun n => h _), (dropTest a).mpr
      (by simpa [exactGenerated] using (h 0).1)⟩
  · rintro ⟨c,d⟩ (_|n)
    · exact ⟨.drop ((dropTest a).mp d),fun i => Fin.elim0 i⟩
    · exact (fresh a).mpr c n

end Yuta.ParameterSafety
