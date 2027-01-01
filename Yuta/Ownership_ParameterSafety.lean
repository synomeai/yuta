import Yuta.Ownership_StructuralOrigin_CopyDrop
import Yuta.Ownership_ResourceOrigin_ResourceSemantics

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
    Stable d (fun i => match i with | 0 => true | n+1 => m n) m (Yuta.Metatheory.Sub.put Expr.var x) ↔
    ∀ n, Supports d m x n := by
  refine (stableCopy d m x).trans ?_
  simp only [supports_iff]
  exact ⟨fun h _ => .inr h,fun h => (h 0).resolve_left (by decide)⟩

/-- For function types the present language ties all structural
arities to the declared call mode. This says nothing about the
behavior of an arbitrary external implementation. -/
theorem kernelFunction (d : Sig) (m : Mask) (k : YutaUsage.Calls)
    (b : YutaUsage.Grant) (a t : Expr) :
    Stable d (fun i => match i with | 0 => true | n+1 => m n) m
      (Yuta.Metatheory.Sub.put Expr.var (.pi k b a t)) ↔ k = .many := by
  exact (stableCopy d m _).trans Copyable.pi_iff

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
  simp only [supports_iff,and_or_left,exists_or,exists_and_right]
  simp [show ∃ k, TermOK D S (.lam k b a e) (.pi k b a t) u from ⟨.once,one⟩]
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
A call needs one unit up front. Readiness and repeatability
are observable even when the initial balance is zero or a call
returns more than it takes. -/
structure Interface where
  dup : Prop
  discard : Prop
  fuel : Nat
  refund : Nat

def Can (a : Interface) (n : Nat) := ∃ left, (uses a.refund n).rel a.fuel left

theorem calls (a : Interface) (n : Nat) :
    Can a n ↔ (0 < a.fuel ∧ 0 < a.refund) ∨ n ≤ a.fuel := by
  rw [Can,Flow.feasible,uses]
  cases n with
  | zero => simp [Flow.iter,Flow.empty]
  | succ n =>
    rw [Flow.iter_cost]
    cases a.refund <;> simp <;> omega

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
    Safe a [n] ↔ (0 < a.fuel ∧ 0 < a.refund) ∨ n ≤ a.fuel := by
  simp [Safe,exactGenerated,calls]

theorem repeatTest (a : Interface) : Repeats a ↔ 0 < a.fuel ∧ 0 < a.refund := by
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

theorem substitution {I J : Type} (src : I → Interface) (dst : J → Interface)
    (σ : I → J) :
    (∀ w : I → List Nat, (∀ i, Safe (src i) (w i)) → ∀ i, Safe (dst (σ i)) (w i)) ↔
    ∀ i, Refines (src i) (dst (σ i)) := by
  classical
  constructor
  · intro h i w ok
    let p := fun j => if j = i then w else [0]
    have legal : ∀ j, Safe (src j) (p j) := by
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
  ⟨p.1 = true,p.2.1 = true,1,p.2.2.toNat⟩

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
  have h (i j : Bits) (g : code (instanceOf i) = code (instanceOf j)) :
      (i.1 = true → j.1 = true) ∧ (i.2.1 = true → j.2.1 = true) ∧
      (i.2.2 = true → j.2.2 = true) := by
    have pos (b : Bool) : 0 < b.toNat ↔ b = true := by cases b <;> decide
    simpa [copyTest,dropTest,repeatTest,instanceOf,pos] using
      (unitCriterion (a := instanceOf i) (b := instanceOf j)
        ((atom _).mpr rfl) ((atom _).mpr rfl)).mp (exactly _ _ g)
  have m := h p q e
  have n := h q p e.symm
  exact Prod.ext (Bool.eq_iff_iff.mpr ⟨m.1,n.1⟩)
    (Prod.ext (Bool.eq_iff_iff.mpr ⟨m.2.1,n.2.1⟩) (Bool.eq_iff_iff.mpr ⟨m.2.2,n.2.2⟩))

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

def limitedFuel (n : Nat) : Interface := ⟨False,False,n+1,0⟩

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
same one, and each call receives its own fuel, positive fanout
and enough fuel for the first call are both necessary and sufficient. -/
def FreshCalls (a : Interface) (n : Nat) :=
  Generated a.dup a.discard 1 n ∧ ∀ _ : Fin n, Can a 1

theorem fresh (a : Interface) :
    (∀ n, FreshCalls a (n+1)) ↔ Copies a ∧ 0 < a.fuel := by
  rw [copyTest]
  constructor
  · intro h
    have once := (calls ..).mp ((h 0).2 0)
    exact ⟨by simpa [exactGenerated] using (h 1).1,by omega⟩
  · rintro ⟨c,ready⟩ n
    refine ⟨(exactGenerated ..).mpr ?_,fun _ => (calls ..).mpr (.inr ready)⟩
    rcases n with _|n
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨by omega,c⟩)

theorem freshAll (a : Interface) :
    (∀ n, FreshCalls a n) ↔ Copies a ∧ Drops a ∧ 0 < a.fuel := by
  constructor
  · intro h
    obtain ⟨c,r⟩ := (fresh a).mp (fun n => h _)
    exact ⟨c,(dropTest a).mpr (by simpa [exactGenerated] using (h 0).1),r⟩
  · rintro ⟨c,d,r⟩ (_|n)
    · exact ⟨.drop ((dropTest a).mp d),fun i => Fin.elim0 i⟩
    · exact (fresh a).mpr ⟨c,r⟩ n

end Yuta.ParameterSafety
