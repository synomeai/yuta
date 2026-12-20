import Yuta.Kernel.Scope
import Yuta.Kernel.Call
import Yuta.Kernel.View

/-! Declarative M0.35d fragment. No inference code or error handling.
    A demand records how many times each linear assumption is used.
    It does not specify an order of visits or an implementation data structure. -/
namespace Yuta

inductive Check.Position where
  | run | proof | index
  deriving DecidableEq, Repr

namespace Typing
open Check Expr

abbrev Context := List (Binder × Expr)
abbrev Demand := Nat → Nat
def zero : Demand := fun _ => 0
def add (u v : Demand) : Demand := fun i => u i + v i
def charge (b : Binder) (i : Nat) : Demand :=
  fun j => if b.usage = .linear ∧ i = j then 1 else 0

def Family : Expr → Prop
  | .sort _ => True
  | .pi _ _ _ t => Family t
  | _ => False

inductive Reusable : Expr → Prop where
  | nat : Reusable (.const "Nat")
  | sort : Reusable (.sort u)
  | both {b d : Binder} (h : b.usage = Usage.unrestricted) (i : d.usage = Usage.unrestricted) :
      Reusable (.sigma b d a t)
  | fn : Reusable (.pi .unrestricted b a t)

theorem reusable_source (h : Call.Fits e a t) (r : Reusable t) : Reusable a := by
  cases h with
  | same => exact r
  | limit => cases r
  | under hc _ =>
    cases r
    rw [hc rfl]
    exact .fn

/-- Read the final sort of a telescope when visible. -/
def resultSort : Expr → Option Universe
  | .sort u => some u
  | .pi _ _ _ t => resultSort t
  | _ => none

/-- Applied families have the same guarantees at every index. -/
def headEntry (c : Context) : Expr → Option (Binder × Expr)
  | .var i => c[i]?
  | .app f _ => headEntry c f
  | _ => none

def assumed (c : Context) (v : Expr) : Requirement :=
  ((headEntry c v).map fun e => e.1.requires).getD {}

def headShape (c : Context) (v : Expr) : Bool :=
  ((headEntry c v).map fun e => e.1.requires.value || resultSort e.2 == some .prop).getD false

/-- Can the observed type be guaranteed to stay outside the index
    position? Runtime use additionally requires a non-Prop sort. -/
def valueShape (c : Context) : Expr → Bool
  | .const n => n == "Nat"
  | .sigma .. => true
  | .pi _ b a t => valueShape ((b,a)::c) t
  | v => headShape c v

def provider (v : Expr) : Bool :=
  match resultSort v with
  | some (.type _) => true
  | _ => false

def Allows (c : Context) (a : Expr) (need : Requirement) : Prop :=
  (need.value = true → valueShape c a = true) ∧
  (need.share = true → Reusable a ∨ (assumed c a).share = true)

def Admits (c : Context) (b : Binder) (a : Expr) (u : Universe) : Prop :=
  (b.phase = .exist → u ≠ .prop) ∧
  (b.requires ≠ {} → provider a = true) ∧
  (u = .prop ∨ Allows c a ⟨b.phase == .exist, b.usage == .unrestricted⟩)

/-- A fact may be bound freely, but never used at runtime. This does
    not authorize any particular proof expression to enter the binder. -/
theorem fact_admits (c : Context) (a : Expr) (usage : Usage) :
    Admits c ⟨.erase, usage, {}⟩ a .prop := by
  simp [Admits]

/-- A lambda family must meet its promise under an arbitrary index.
    A forwarded abstract family can use only the enclosing promise. -/
inductive Supplies : Context → Expr → Requirement → Prop where
  | trivial : Supplies c x {}
  | direct (seen : TypeView.Observes x v) (ok : Allows c v n) : Supplies c x n
  | family (seen : TypeView.Observes x (.lam b a t))
      (body : Supplies ((b,a)::c) t n) : Supplies c x n

/-- Only the requested properties may be used through an abstract
    parameter. Forgetting a guarantee never requires reopening the term. -/
theorem Supplies.weaken {n m : Requirement} (h : Supplies c x n)
    (v : m.value = true → n.value = true) (s : m.share = true → n.share = true) :
    Supplies c x m := by
  induction h with
  | trivial =>
    have : m = {} := by cases m; simp_all
    subst m
    exact .trivial
  | direct seen ok =>
    exact .direct seen ⟨fun hv => ok.1 (v hv), fun hs => ok.2 (s hs)⟩
  | family seen _ ih => exact .family seen (ih v s)

/-- Inversion at a type (not a lambda family). This uses the uniqueness
    of the observed view, so a second observation cannot grant extra rights. -/
theorem Supplies.atType (h : Supplies c x n) (seen : TypeView.Observes x a)
    (ty : ∀ b d t, a ≠ lam b d t) : Allows c a n := by
  cases h with
  | trivial => simp [Allows]
  | direct other ok => rwa [seen.unique other]
  | family other _ => exact (ty _ _ _ (seen.unique other)).elim

def Access (p : Position) (b : Binder) : Prop :=
  (p = .run → b.phase ≠ .erase) ∧
  (b.usage = .linear → p ≠ .index ∧ (p = .proof → b.phase ≠ .exist))

def Argument (p : Position) (b : Binder) (a : Expr) (q : Position) : Prop :=
  ((p = .index ∨ Family a) ∧ q = .index) ∨
  (p ≠ .index ∧ ¬ Family a ∧
    ((b.phase = .erase ∧ q = .proof) ∨ (b.phase = .exist ∧ q = p)))

def OnView (a : Expr) (policy : Expr → Prop) : Prop :=
  ∃ v, TypeView.Observes a v ∧ policy v

theorem OnView.beta_iff (policy : Expr → Prop) :
    OnView (app (lam b d t) x) policy ↔ OnView (instantiate t x) policy := by
  simp only [OnView, TypeView.Observes.beta_iff]

def Admitted (c : Context) (b : Binder) (a : Expr) (u : Universe) :=
  OnView a (fun v => Admits c b v u)

/-- The use promised by a type supplier suffices for an ordinary
    binder at that type. Formation and the observed non-lambda shape
    are explicit premises. This is local, not a substitution theorem. -/
theorem Supplies.admitted {b : Binder} (plain : b.requires = {})
    (sup : Supplies c x ⟨b.phase == .exist, b.usage == .unrestricted⟩)
    (seen : TypeView.Observes x a) (ty : ∀ k d t, a ≠ lam k d t) :
    Admitted c b x (.type i) :=
  ⟨a, seen, by simp, by simp [plain], .inr (sup.atType seen ty)⟩

def Positioned (c : Context) (p : Position) (b : Binder) (a : Expr) (q : Position) :=
  OnView a (fun v => Argument p b v q ∧
    (q = .proof → valueShape c v = true))

theorem Positioned.index (h : Positioned c p b a q) (hp : p = .index) : q = .index := by
  obtain ⟨_, _, arg, _⟩ := h
  exact (arg.resolve_right (fun h => h.1 hp)).2

def next : Universe → Universe
  | .prop => .type 0
  | .type n => .type (n+1)

def product : Universe → Universe → Universe
  | _, .prop => .prop
  | .prop, .type j => .type j
  | .type i, .type j => .type (max i j)

def rank : Universe → Nat
  | .prop => 0
  | .type i => i

/-- One rule for application and both fields of a pair, including
    erased proofs. The demand belongs to the entire supplied expression. -/
def Transfer (c : Context) (b : Binder) (x : Expr) (d : Demand) : Prop :=
  (b.usage = .unrestricted → d = zero) ∧ Supplies c x b.requires

theorem Transfer.linear_only {b : Binder} (h : Transfer c b x d)
    (used : d i ≠ 0) : b.usage = .linear := by
  cases u : b.usage with
  | linear => rfl
  | unrestricted => exact (used (congrFun (h.1 u) i)).elim

/-- Context, position, expression, type, local linear demand. -/
inductive HasType : Context → Position → Expr → Expr → Demand → Prop where
  | sort : HasType c .index (.sort u) (.sort (next u)) zero
  | nat : HasType c .index (.const "Nat") (.sort (.type 0)) zero
  | var (entry : c[i]? = some (b,a)) (allowed : Access p b) :
      HasType c p (.var i) (rename (fun j => j + i + 1) a) (charge b i)
  | pi (domain : HasType c .index a (.sort u) zero)
      (binder : Admitted c b a u)
      (range : HasType ((b,a)::c) .index t (.sort v) zero)
      (proof : v = .prop → b.phase ≠ .exist ∧ k ≠ .linear) :
      HasType c .index (.pi k b a t) (.sort (product u v)) zero
  | sigma (domain : HasType c .index a (.sort u) zero)
      (first : Admitted c b a u)
      (family : HasType ((b,a)::c) .index t (.sort v) zero)
      (second : Admitted ((b,a)::c) s t v) :
      HasType c .index (.sigma b s a t) (.sort (.type (max (rank u) (rank v)))) zero
  | pair (formed : HasType c .index (.sigma b s a t) (.sort u) zero)
      (px : Positioned c p b a q) (xok : HasType c q x a d)
      (sx : Transfer c b x d)
      (py : Positioned c p s (instantiate t x) r) (yok : HasType c r y (instantiate t x) e)
      (sy : Transfer c s y e) :
      HasType c p (.pair (.sigma b s a t) x y) (.sigma b s a t) (add d e)
  | unpack (pkg : HasType c p x (.sigma b s a t) d)
      (body : HasType ((s,t)::(b,a)::c) p y (rename (· + 2) result) e)
      (first : b.usage = .linear → e 1 = 1)
      (second : s.usage = .linear → e 0 = 1) :
      HasType c p (.unpack x y) result (add d (fun i => e (i+2)))
  | lam (domain : HasType c .index a (.sort u) zero)
      (binder : Admitted c b a u)
      (term : HasType ((b,a)::c) p body t d)
      (formed : HasType c .index (.pi k b a t) (.sort v) zero)
      (paid : b.usage = .linear → d 0 = 1)
      (calls : k = Usage.unrestricted ↔ (fun i => d (i+1)) = zero) :
      HasType c p (.lam b a body) (.pi k b a t) (fun i => d (i+1))
  | app (fn : HasType c p f (.pi k b a t) d)
      (position : Positioned c p b a q) (arg : HasType c q x a e)
      (safe : Transfer c b x e) :
      HasType c p (.app f x) (instantiate t x) (add d e)

  /-- Narrowing changes neither the term nor its linear demand. -/
  | restrict (term : HasType c .run e a d) (fits : Call.Fits e a t)
      (formed : HasType c .index t (.sort u) zero) : HasType c .run e t d

/-- Only closed judgments with an independently formed expected type are exported. -/
def Closed (p : Position) (e a : Expr) : Prop :=
  ∃ u, HasType [] .index a (.sort u) zero ∧
    OnView a (fun v => p = .run → u ≠ .prop ∧ valueShape [] v = true) ∧ HasType [] p e a zero


/-- Type-level references never consume linear assumptions. -/
theorem HasType.index_zero {c p e a d} (h : HasType c p e a d)
    (hp : p = .index) : d = zero := by
  induction h with
  | restrict => contradiction
  | sort | nat | pi | sigma => rfl
  | var _ allowed =>
    funext j
    simp [charge, zero]
    exact fun h => ((allowed.2 h).1 hp).elim
  | lam _ _ _ _ _ _ _ ih _ =>
    rw [ih hp]
    rfl
  | pair _ px _ _ py _ _ _ ix iy =>
    rw [ix (px.index hp),
        iy (py.index hp)]
    rfl
  | unpack _ _ _ _ ix iy =>
    rw [ix hp, iy hp]
    rfl
  | app _ pos _ _ ihf ihx =>
    rw [ihf hp, ihx (pos.index hp)]
    rfl

private theorem add_support {d e : Demand} {i} (h : add d e i ≠ 0) :
    d i ≠ 0 ∨ e i ≠ 0 := by
  unfold add at h
  omega

/-- A positive demand points to a real linear binding, not merely to
    another assumption with the same type. -/
theorem HasType.support {c p e a d} (h : HasType c p e a d) :
    ∀ i, d i ≠ 0 → ∃ b t, c[i]? = some (b,t) ∧ b.usage = .linear := by
  induction h with
  | restrict _ _ _ ih _ => exact ih
  | sort | nat | pi | sigma => simp [zero]
  | var entry _ =>
    intro j hj
    unfold charge at hj
    split at hj
    · rename_i he
      rw [← he.2]
      exact ⟨_, _, entry, he.1⟩
    · contradiction
  | lam _ _ _ _ _ _ _ ih _ =>
    intro i hi
    exact ih (i+1) hi
  | unpack _ _ _ _ ix iy =>
    intro i hi
    exact (add_support hi).elim (ix i) (iy (i+2))
  | pair _ _ _ _ _ _ _ _ ihf ihx | app _ _ _ _ ihf ihx =>
    intro i hi
    exact (add_support hi).elim (ihf i) (ihx i)

theorem HasType.in_scope {c p e a d} (h : HasType c p e a d) :
    inScope c.length e = true := by
  induction h with
  | restrict _ _ _ ih _ => exact ih
  | sort | nat => rfl
  | var entry _ =>
    exact decide_eq_true (List.getElem?_eq_some_iff.mp entry).choose
  | pair _ _ _ _ _ _ _ ha hx hy =>
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha,hx⟩,hy⟩
  | unpack _ _ _ _ hx hy => exact Bool.and_eq_true_iff.mpr ⟨hx,hy⟩
  | sigma _ _ _ _ ha ht | pi _ _ _ _ ha ht | lam _ _ _ _ _ _ ha ht _ =>
    exact Bool.and_eq_true_iff.mpr ⟨ha, ht⟩
  | app _ _ _ _ hf hx => exact Bool.and_eq_true_iff.mpr ⟨hf, hx⟩

end Typing
end Yuta
