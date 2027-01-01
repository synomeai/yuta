import Yuta.Kernel_LeastSystem
import Yuta.Kernel_ContextStrengthening
import Yuta.Kernel_AdmissionPreconditions
import Yuta.Kernel_Dependencies
import Yuta.Surface_Minimal

namespace Yuta.Origin.Reference
open YutaUsage
-- A right may be absent, used exactly once or need contraction.
-- Weakening (unused input) is separate from contraction.
structure Need where
  discard : Bool
  logical : Bool
  runtime : Bool
  deriving DecidableEq, Repr

def need (u : D) : Need :=
  ⟨u.get 0 == .none, u.get 0 == .many, u.get 1 == .many⟩

/-- Weakening and the two kinds of contraction can be queried independently. -/
inductive Permission where
  | discard | repeatLogical | repeatRuntime

def grants (p : Need) : Permission → Prop
  | .discard => p.discard
  | .repeatLogical => p.logical
  | .repeatRuntime => p.runtime

open scoped Yuta.Minimality.Facts in
def Covers (p : Need) (ok : D → Prop) := ∀ u, ok u → grants (need u) ≤ grants p

end Yuta.Origin.Reference

namespace Yuta.Minimality
open Yuta.Term Yuta.Metatheory Yuta.Admission Foundation.AdmissionWP

/-- Compare encodings by the pairs they distinguish. Every admissible
encoding must preserve the observation. An admissible encoding that
distinguishes no more than the observation itself is therefore least.
The message type may depend on the candidate, as it does for quotients. -/
theorem distinctions {X C Y : Type} {M : C → Type}
    (ok : C → Prop) (code : (c : C) → X → M c) (see : X → Y)
    (best : C) (good : ok best)
    (preserve : ∀ c, ok c → Information.Keeps (code c) see)
    (noExtra : Information.Keeps see (code best)) :
    let apart := fun c (p : X × X) => code c p.1 ≠ code c p.2
    Least ok apart best ∧ ∀ p, required ok apart p ↔ see p.1 ≠ see p.2 := by
  intro apart
  have least : Least ok apart best :=
    exclusions ok (fun c (p : X × X) => code c p.1 = code c p.2) good
      (fun c h p => Information.trans (preserve c h) noExtra p.1 p.2)
  exact ⟨least, fun p => (least.iff_required p).symm.trans
    (not_congr ⟨preserve best good p.1 p.2, noExtra p.1 p.2⟩)⟩

/-- Among quotients that recover the observation, its equality classes
identify every pair that can be identified. No default answer is needed. -/
theorem observationQuotient {X Y : Type} (see : X → Y) :
    let ok := fun e : Setoid X => Information.Factors see (Quotient.mk e)
    let apart := fun (e : Setoid X) (p : X × X) => Quotient.mk e p.1 ≠ Quotient.mk e p.2
    Least ok apart (Information.indist see) ∧
      ∀ p, required ok apart p ↔ see p.1 ≠ see p.2 :=
  distinctions _ (fun e => Quotient.mk e) see (Information.indist see)
    ((Information.quotient_iff see see).mpr fun _ _ => id)
    (fun _ h => h.keeps)
    (fun x y => (Information.minimal_iff see x y).mpr)

/-- The coarsest stable relation distinguishes exactly those pairs that
remain unequal in the quotient, including after labelled steps. -/
theorem observation {X A O : Type} (s : Foundation.System X A O) :
    let apart := fun (R : X → X → Prop) (p : X × X) => ¬ R p.1 p.2
    Least (Foundation.Stable s) apart (Foundation.Same s) ∧
    ∀ p, required (Foundation.Stable s) apart p ↔
      Foundation.save s p.1 ≠ Foundation.save s p.2 := by
  intro apart
  have l : Least (Foundation.Stable s) apart (Foundation.Same s) :=
    exclusions _ (fun R (p : X × X) => R p.1 p.2) (Foundation.stable s)
      (fun R h _ e => ⟨R,h,e⟩)
  exact ⟨l,fun p => (l.iff_required p).symm.trans (not_congr (Foundation.saved s).symm)⟩

/-- Restricting the competitors to exact quotients forces exactly the
same distinctions as ranging over all stable relations. -/
theorem exactQuotients {X A O : Type} (s : Foundation.System X A O) :
    let ok := fun e : Setoid X => ∃ r, Foundation.Exact s (Quotient.mk e) r
    let apart := fun (e : Setoid X) (p : X × X) => Quotient.mk e p.1 ≠ Quotient.mk e p.2
    Least ok apart (Foundation.classes s) ∧
    ∀ p, required ok apart p ↔
      required (Foundation.Stable s) (fun R p => ¬ R p.1 p.2) p := by
  intro ok apart
  obtain ⟨least,forced⟩ := distinctions ok (fun e => Quotient.mk e)
    (Foundation.save s) (Foundation.classes s) ⟨_,Foundation.enough s⟩
    (fun _ ⟨_,h⟩ _ _ => Foundation.lower s h) (fun _ _ => id)
  exact ⟨least, fun p => (forced p).trans ((observation s).2 p).symm⟩

/-- A precondition is weaker when it excludes fewer initial states.
This counts failure as a violation, even for a trivial postcondition. -/
theorem weakest {X Y : Type} (f : X → Option Y) (Q : Y → Prop) :
    Least (fun P : X → Prop => ∀ x, P x →
      (f x).isSome = true ∧ ∀ y, f x = some y → Q y)
      (fun P x => ¬ P x) (Foundation.OutcomeWP.pre f Q) := by
  exact exclusions _ id ((Foundation.OutcomeWP.weakest ..).mpr fun _ => id)
    (fun P => (Foundation.OutcomeWP.weakest f Q P).mp)

/-- Compare reports by the pairs of inputs they distinguish. The canonical
profile is proof-only. No table of all types or usages is built. -/
theorem information {D : Fams} {S : Scope} (ok : Yuta.Typing.Ready D.sig) (ctx : Known D S) :
    let profile := fun x A v => AtType D S x A v
    let answers := fun see : Expr → Expr → Uses → Prop =>
      ∀ A v, ∃ answer : (Expr → Uses → Prop) → Prop, ∀ x, answer (see x) ↔ AtType D S x A v
    let distinguishes := fun (see : Expr → Expr → Uses → Prop) (p : Expr × Expr) =>
      see p.1 ≠ see p.2
    Least answers distinguishes profile ∧ ∀ p, required answers distinguishes p ↔
      ¬ Same (scan ok ctx p.1) (scan ok ctx p.2) := by
  intro profile answers distinguishes
  -- Correct answers alone force equality of the logical profiles.
  have preserve : ∀ see, answers see → Information.Keeps see profile := by
    intro see h
    have keep := (Information.answers_iff see
      (fun (q : Expr × Uses) x => AtType D S x q.1 q.2)).mp (fun q => h q.1 q.2)
    simpa only [Information.Keeps, funext_iff, Prod.forall, profile] using keep
  have direct : answers profile := fun A v => ⟨fun report => report A v, fun _ => Iff.rfl⟩
  obtain ⟨least,forced⟩ := distinctions answers (M := fun _ => Expr → Uses → Prop)
    id profile profile direct preserve (fun _ _ => id)
  -- Only the identification with the executable scan needs readiness.
  refine ⟨least, fun p => (forced p).trans (not_congr ?_)⟩
  rw [scan_same_iff]
  simp only [funext_iff, eq_iff_iff, profile]

section
open Origin Origin.Reference YutaUsage

/-- Repeated alternatives require the same rights. Sequential uses add their
costs before we ask for rights. -/
def permissions (us : List D) : Need :=
  ⟨us.any (need · |>.discard),us.any (need · |>.logical),us.any (need · |>.runtime)⟩

theorem resources (us : List D) :
    let valid := fun p => Covers p (· ∈ us)
    Least valid grants (permissions us) ∧ ∀ i, required valid grants i ↔
      ∃ u ∈ us, grants (need u) i := by
  intro valid
  apply realize
  · intro p
    exact ⟨fun h i ⟨u,m,k⟩ => h u m i k,
      fun h u m i k => h i ⟨u,m,k⟩⟩
  · intro i
    cases i <;> simp [grants,permissions,List.any_eq_true]

example : permissions [] = ⟨false,false,false⟩ := rfl
example : permissions [1,1] = ⟨false,false,false⟩ := rfl
example : permissions [1+1] = ⟨false,true,true⟩ := rfl
example : permissions [0,Grant.erased.weight+1] = ⟨true,true,false⟩ := rfl
end

/-- Alternate root masks must be compared *after* following type dependencies. -/
theorem contextChoices (g : Ctx) (masks : List Nat) :
    (∃ p, Least (fun q => ∃ m ∈ masks, Yuta.Typing.Covers g m q) id p) ↔
    ∃ m ∈ masks, ∀ n ∈ masks, Yuta.Typing.dependencies g m ⊆ Yuta.Typing.dependencies g n := by
  exact alternatives id (· ∈ masks) (Yuta.Typing.Covers g)
    (fun m i => i ∈ Yuta.Typing.dependencies g m) (fun m _ => context g m)

/-- Compute each closure once. No powerset search or enumeration of predicates. -/
def leastContext? (g : Ctx) (masks : List Nat) :=
  let sets := masks.map (Yuta.Typing.dependencies g)
  sets.find? fun xs => sets.all fun ys => decide (xs ⊆ ys)

theorem leastContext_exists (g : Ctx) (masks : List Nat) :
    (leastContext? g masks).isSome = true ↔
    ∃ p, Least (fun q => ∃ m ∈ masks, Yuta.Typing.Covers g m q) id p := by
  rw [contextChoices]
  simp [leastContext?,List.find?_isSome,List.all_eq_true]

theorem leastContext_sound {g : Ctx} {masks xs : List Nat}
    (h : leastContext? g masks = some xs) :
    Least (fun q => ∃ m ∈ masks, Yuta.Typing.Covers g m q) id (fun i => i ∈ xs) := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  have lower := List.find?_some h
  simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq] at lower
  exact least_of_choice id (· ∈ masks) (Yuta.Typing.Covers g)
    (fun n i => i ∈ Yuta.Typing.dependencies g n) (fun n _ => context g n)
    hm (fun n hn _ hi => lower _ ⟨n,hn,rfl⟩ hi)

-- The first binder refers to the second. Disjoint masks 1 and 2 give
-- comparable closures [0,1] and [1]. Intersecting masks first loses 1.
private def dependent : Ctx := [⟨.index,.var 0⟩,⟨.index,.univ 0⟩]
example : Yuta.Typing.dependencies dependent 1 = [0,1] ∧
    Yuta.Typing.dependencies dependent 2 = [1] ∧
    Yuta.Typing.dependencies dependent (1 &&& 2) = [] := by decide
#guard leastContext? dependent [1,2] == some [1]
#guard leastContext? dependent [2,1,2] == some [1]
#guard leastContext? dependent [] == none
#guard leastContext? dependent [0] == some []
#guard leastContext? [⟨.index,.univ 0⟩,⟨.index,.univ 0⟩] [1,2] == none

open Surface.Recheck.Minimal in
/-- The finite search can return a forced set that does not suffice.
Exactly when it passes, it realizes the intersection. -/
theorem premises {α β : Type} [DecidableEq α] (worlds : List β) (pool : List α)
    (test : β → α → Bool) (goal : β → Bool) :
    let ok := Sufficient (· ∈ worlds) (fun w x => test w x = true) (fun w => goal w = true)
    let xs := forced worlds pool test goal
    Least (fun ys => ys ⊆ pool ∧ ok ys) (fun ys x => x ∈ ys) xs ↔ ok xs := by
  intro ok xs
  exact ⟨fun h => h.1.2,fun h => ⟨⟨List.filter_sublist.subset,h⟩,
    fun ys k x hx => ((forced_iff ..).mp hx).2 ys k.1 k.2⟩⟩

end Yuta.Minimality
