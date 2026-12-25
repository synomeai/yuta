import research.ElimPrinciples
import YutaCore.Conversion

/-! B5.0. Reuse the actual scoped substitution, conversion and Direct shapes.
The semantic comparison below lives in Lean, not in YutaCore.Typing. -/
namespace B50
open YutaCore YutaUsage InductiveReview YutaRun.Direct

section Positions
variable {n m : Nat}

-- An answer in the surrounding scope must also work under a motive and
-- under the two binders of a step. One invocation, including both callers.
structure Task (n : Nat) where
  input : Term n
  motive : Term (n+1)
  zero : Term n
  step : Term (n+2)

def change (s : Sub n m) (t : Task n) : Task m :=
  ⟨sub s t.input, sub (under s) t.motive, sub s t.zero, sub (under (under s)) t.step⟩

theorem staged {p : Nat} (s : Sub n m) (r : Sub m p) (t : Task n) :
    change r (change s t) = change (sub r ∘ s) t := by
  simp [change, sub_sub, under_comp]

theorem requested (s : Sub n m) (t : Task n) :
    sub s (inst t.motive t.input) = inst (change s t).motive (change s t).input :=
  sub_inst _ _ _

-- Calling a supplied helper under the step, then feeding it both arguments.
theorem useHelper (s : Sub n m) (f : Fin n) (x y : Term n) :
    unpack (change s ⟨x,wk x,y,.app (.app (.var f.succ.succ) (.var 1)) (.var 0)⟩).step
      (sub s x) (sub s y) = .app (.app (s f) (sub s x)) (sub s y) := by
  change unpack (sub (under (under s)) _) _ _ = _
  rw [← sub_unpack]
  rfl

-- Current Path cannot compute an opaque recursor on a known constructor.
inductive Head (i : Fin n) : Term n → Prop where
  | var : Head i (.var i)
  | app : Head i f → Head i (.app f x)

theorem stable {a b : Term n} (h : Path a b) : ∀ i, Head i a → Head i b := by
  induction h with
  | refl => exact fun _ x => x
  | trans _ _ u v => exact fun i x => v i (u i x)
  | app _ _ u _ => intro i e; cases e with | app x => exact .app (u i x)
  | beta => intro i e; cases e with | app x => cases x
  | _ => intro i e; cases e

theorem distinct {i j : Fin n} {a b : Term n} (x : Head i a) (y : Head j b)
    (ne : i ≠ j) : ¬ Join a b := by
  rintro ⟨z,l,r⟩
  have u := stable l i x
  have v := stable r j y
  clear l r x y
  apply ne
  induction u with
  | var => cases v; rfl
  | app _ ih => cases v with | app q => exact ih q

-- rec M z step Zero does not reduce to z if rec is just a parameter.
example (M step zero : Term 2) :
    ¬ Join (.app (.app (.app (.app (.var 0) M) (.var 1)) step) zero) (.var 1) :=
  distinct (i := 0) (j := 1) (.app (.app (.app (.app .var)))) .var (by decide)
end Positions

section Dependent
variable {d : Decl} {A : Type}
abbrev Method (M : Tree d A → Type) :=
  ∀ j a k, (∀ i, M (k i)) → M (.roll j a k)

-- A competing design: nondependent fold into the total space.
def alg {M : Tree d A → Type} (s : Method M) : Algebra d A (Sigma M) :=
  fun j a xs => ⟨.roll j a (fun i => (xs i).1), s j a _ (fun i => (xs i).2)⟩

theorem rebuild {M : Tree d A → Type} (s : Method M) (t : Tree d A) :
    (fold (alg s) t).1 = t := by
  induction t with
  | roll j a k ih => simp only [fold, alg, funext ih]

def derived {M : Tree d A → Type} (s : Method M) (t : Tree d A) : M t :=
  (rebuild s t) ▸ (fold (alg s) t).2

theorem totalSpace {M : Tree d A → Type} (s : Method M) (t : Tree d A) :
    fold (alg s) t = ⟨t, elim M s t⟩ := by
  induction t with
  | roll j a k ih => rw [fold, funext ih]; rfl

theorem coincide {M : Tree d A → Type} (s : Method M) (t : Tree d A) :
    derived s t = elim M s t := by
  suffices ∀ v : Sigma M, v = ⟨t, elim M s t⟩ → ∀ h : v.1 = t,
      h ▸ v.2 = elim M s t from this _ (totalSpace s t) (rebuild s t)
  rintro _ rfl _
  rfl

-- A propositional rule costs a transport. Test the definitional gap with open fields.
example {M : Tree d A → Type} (s : Method M) (j : Tag d) (a : Data d j → A)
    (k : Kid d j → Tree d A) :
    elim M s (.roll j a k) = s j a k (fun i => elim M s (k i)) := rfl

theorem derivedRule {M : Tree d A → Type} (s : Method M) (j : Tag d) (a : Data d j → A)
    (k : Kid d j → Tree d A) :
    derived s (.roll j a k) = s j a k (fun i => derived s (k i)) := by
  fail_if_success rfl
  simp only [coincide, elim]
end Dependent
end B50

namespace B50
open YutaCore YutaUsage InductiveReview YutaRun.Direct GradeContracts

-- A possible delta to conversion on a sealed recursor head. Not a rewrite
-- on arbitrary user calls. The head and constructor slots here are fixed
-- by the outer judgement; recursion is explicit in the target of iota.
section Iota
variable {n m : Nat}
structure Symbols (n : Nat) where
  recursor : Term n
  successor : Term n
  nat : Term n
def move (s : Sub n m) (h : Symbols n) : Symbols m :=
  ⟨sub s h.recursor, sub s h.successor, sub s h.nat⟩

-- This is raw syntax. The annotation of the result binder is M(k).
def invoke (h : Symbols n) (t : Task n) (x : Term n) : Term n :=
  .app (.app (.app (.app h.recursor (.lam .many .index h.nat t.motive)) t.zero)
    (.lam .many .index h.nat (.lam .once (.pass .linear) t.motive t.step))) x

def rhs (h : Symbols n) (t : Task n) : Term n :=
  unpack t.step t.input (invoke h t t.input)

theorem commute (h : Symbols n) (t : Task n) (s : Sub n m) :
    sub s (invoke h t (.app h.successor t.input)) =
      invoke (move s h) (change s t) (.app (move s h).successor (change s t).input) ∧
    sub s (rhs h t) = rhs (move s h) (change s t) := by
  constructor
  · rfl
  · unfold rhs; rw [sub_unpack]; rfl

-- The danger of giving an ordinary replaceable variable the reduction
-- rec M z step Zero → z. Even a well-scoped replacement can instead use
-- the fourth argument. This is a raw confluence test, not a typed attack.
def fourth : Term 2 :=
  .lam .many .index (.univ 0) (.lam .many .index (.univ 0)
    (.lam .many .index (.univ 0) (.lam .many .index (.univ 0) (.var 0))))

def rawCall : Term 3 :=
  .app (.app (.app (.app (.var 0) (.univ 0)) (.var 1)) (.univ 0)) (.var 2)

theorem unsealed :
    Path (sub (single fourth) rawCall) (.var 1) ∧
    ¬ Join (sub (single fourth) (.var 1)) (.var 1) := by
  constructor
  · exact .trans (.app (.app (.app .beta .refl) .refl) .refl)
      (.trans (.app (.app .beta .refl) .refl) (.trans (.app .beta .refl) .beta))
  · exact distinct (i := 0) (j := 1) .var .var (by decide)
end Iota

section Erasure
variable {d : Decl} {A B : Type} {M : Tree d A → Type}

-- No original subtree or proof argument at runtime. A local square per tag
-- suffices. No termination, VM resource or erasure premise is smuggled into B.
theorem project (s : Method M) (erase : ∀ t, M t → B) (run : Algebra d A B)
    (localLaw : ∀ j a k ih, erase (.roll j a k) (s j a k ih) =
      run j a (fun i => erase (k i) (ih i))) (t : Tree d A) :
    erase t (elim M s t) = fold run t := by
  induction t with
  | roll j a k ih => rw [elim,localLaw,fold,funext ih]

theorem replace (s : Method M) (erase : ∀ t, M t → B) (r q : Algebra d A B)
    (law : ∀ j a k ih, erase (.roll j a k) (s j a k ih) =
      r j a (fun i => erase (k i) (ih i)))
    (same : ∀ j a xs, q j a xs = r j a xs) (t : Tree d A) :
    erase t (derived s t) = fold q t := by
  rw [coincide,project s erase r law,show q = r from funext fun j =>
    funext fun a => funext fun xs => same j a xs]

-- Using a live payload to rebuild the witness AND to compute the result.
-- Erasing the witness only at runtime still leaves a logical double use.
example : ¬ Accept 1 (1 + 1) ∧ ¬ Accept 1 (erased + 1) ∧
    Accept 1 (0 + 1) ∧ ¬ Accept erased (erased + erased) := by decide

-- A single visit is not enough to license repeated access to a capture.
theorem repeatSafe (q x : D) (one : Accept q x) :
    Accept q (x + x) ↔ ∀ n : Nat, 0 < n → Accept q (Nat.rec 0 (fun _ a => a + x) n) := by
  constructor
  · intro two n hn
    have sat : x + x + x = x + x := by
      apply Grade.ext; intro i
      change (x.get i + x.get i) + x.get i = x.get i + x.get i
      cases x.get i <;> rfl
    have h : ∀ k : Nat, Nat.rec (motive := fun _ => D) 0 (fun _ a => a + x) (k+2) = x+x := by
      intro k; induction k with
      | zero => exact congrArg (· + x) (Rig.za x)
      | succ k ih => exact (congrArg (· + x) ih).trans sat
    match n with
    | 0 => contradiction
    | 1 => change Accept q (0 + x); rwa [Rig.za]
    | k+2 => rw [h]; exact two
  · intro all
    have h := all 2 (by decide)
    change Accept q (0 + x + x) at h
    rwa [Rig.za] at h
end Erasure

-- A change of partition can preserve exactly the same public guarantee.
namespace Exchange
inductive T where
  | empty
  | node (l : T) (x : Bool) (r : T)
abbrev Joiner := T → Bool → T → T
def law (f : Joiner) := ∀ l x r, f l x r = .node r x l
def casesLaw (f : Joiner) := (∀ l r, f l false r = .node r false l) ∧
  (∀ l r, f l true r = .node r true l)
theorem split (f : Joiner) : law f ↔ casesLaw f := by
  constructor
  · intro h; exact ⟨fun l r => h l false r, fun l r => h l true r⟩
  · intro h l x r; cases x; exact h.1 l r; exact h.2 l r

def mirror (f : Joiner) : T → T
  | .empty => .empty
  | .node l x r => f (mirror f l) x (mirror f r)

-- Two separately chosen providers, possibly with different branch partitions.
theorem client (f g : Joiner) (p : law f) (q : casesLaw g) (t : T) :
    mirror g (mirror f t) = t := by
  induction t with
  | empty => rfl
  | node l x r il ir => rw [mirror,p,mirror,(split g).mpr q,il,ir]

-- A good certificate for f cannot justify a client linked to arbitrary g.
example : ∃ f g : Joiner, law f ∧ ∃ t, mirror g (mirror f t) ≠ t := by
  exact ⟨fun l x r => .node r x l, T.node, fun _ _ _ => rfl,
    .node .empty true (.node .empty false .empty), by intro e; cases e⟩
end Exchange
end B50

namespace B50
open YutaCore YutaUsage InductiveReview YutaRun.Direct

-- Position-specific contexts, one outer answer. Admissibility is deliberately
-- an obligation at EACH occurrence; the outer substitution alone cannot pay
-- the budgets of simultaneously executed siblings.
structure Site (n : Nat) where
  extra : Nat
  ctx : Ctx (n + extra)
  term : Term (n + extra)
  goal : Term (n + extra)
  plan : Plan (n + extra)
  checked : Accepted ctx term goal plan

def liftBy {n m : Nat} (σ : Sub n m) : (k : Nat) → Sub (n+k) (m+k)
  | 0 => σ
  | k+1 => under (liftBy σ k)

theorem localAnswer {n m : Nat} (a : Site n) (σ : Sub n m)
    (g : Ctx (m+a.extra)) (r : Plan.Images (n+a.extra) (m+a.extra))
    (h : Admissible a.ctx g (liftBy σ a.extra) r a.plan) :
    Accepted g (sub (liftBy σ a.extra) a.term) (sub (liftBy σ a.extra) a.goal)
      (a.plan.replace r) ∧
    (a.plan.replace r).demand = act (Plan.columns r) a.plan.demand :=
  ⟨a.checked.substitute h, Plan.replaceDemand _ _⟩

-- Exactly which observations of an erased step suffice? This theorem is
-- about functions on a local branch, not about synthesizing executable code.
theorem factors {X V B : Type} (view : X → V) (out : X → B) (fallback : B) :
    (∃ f : V → B, ∀ x, f (view x) = out x) ↔
    (∀ x y, view x = view y → out x = out y) := by
  constructor
  · rintro ⟨f,h⟩ x y e; rw [← h x, ← h y,e]
  · intro h
    classical
    refine ⟨fun v => if hv : ∃ x, view x = v then out (Classical.choose hv) else fallback, ?_⟩
    intro x
    have hx : ∃ y, view y = view x := ⟨x,rfl⟩
    simp only [dite_eq_left hx]
    exact h _ _ (Classical.choose_spec hx)

example : ¬ ∃ f : Unit → Bool, ∀ x : Bool, f () = x := by
  rintro ⟨f,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

-- A one-step rule sufficient for recursive erasure is also necessary on
-- reachable tuples. Requiring it on all tuples is strictly more demanding.
theorem reachable {d : Decl} {A B : Type} (M : Tree d A → Type)
    (s : Method M) (e : ∀ t, M t → B) (r : Algebra d A B) :
    (∀ t, e t (elim M s t) = fold r t) ↔
    (∀ j a k, e (.roll j a k) (s j a k (fun i => elim M s (k i))) =
      r j a (fun i => e (k i) (elim M s (k i)))) := by
  constructor
  · intro h j a k
    have u := h (.roll j a k)
    rw [elim, fold] at u
    simp only [h]
    exact u
  · intro h t
    induction t with
    | roll j a k ih => rw [elim,h,fold,funext ih]

-- Only false is produced at any reachable depth. On an arbitrary true
-- induction input, the two successor methods disagree.
example : (∀ n : Nat, Nat.rec (motive := fun _ => Bool) false (fun _ x => x) n =
    Nat.rec (motive := fun _ => Bool) false (fun _ _ => false) n) ∧ ¬ ∀ b : Bool, b = false := by
  constructor
  · intro n
    have same : ∀ k : Nat, Nat.rec (motive := fun _ => Bool) false (fun _ x => x) k = false := by
      intro k; induction k with
      | zero => rfl
      | succ _ ih => exact ih
    cases n with
    | zero => rfl
    | succ k => exact same k
  · intro h; cases h true
end B50
