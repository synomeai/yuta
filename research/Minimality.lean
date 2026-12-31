import research.LeastSystem
import Yuta.Kernel.ContextStrengthening
import research.AdmissionPreconditions
import research.ResourceOrigin.Reference
import Yuta.Kernel.Dependencies
import Yuta.Surface.Minimal

namespace Yuta.Minimality
open Yuta.Term Yuta.Metatheory Yuta.Admission Foundation.AdmissionWP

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
  have l : Least ok apart (Foundation.classes s) := by
    refine ⟨⟨_, Foundation.enough s⟩, ?_⟩
    rintro e ⟨_,h⟩ p ne eq
    exact ne (Foundation.lower s h eq)
  exact ⟨l, fun p => (l.iff_required p).symm.trans ((observation s).2 p).symm⟩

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
  have same (x y) : profile x = profile y ↔ Same (scan ok ctx x) (scan ok ctx y) := by
    rw [separates]
    simp only [funext_iff, eq_iff_iff, profile, scan, observe]
  have l : Least answers distinguishes profile :=
    exclusions answers (fun see (p : Expr × Expr) => see p.1 = see p.2)
      (fun A v => ⟨fun report => report A v,fun _ => Iff.rfl⟩)
      (fun see h p e => (same ..).mpr ((minimal ok ctx see).mp h p.1 p.2 e))
  exact ⟨l,fun p => (l.iff_required p).symm.trans (not_congr (same ..))⟩

section
open Origin Origin.Reference YutaUsage

/-- The three fields of the existing permission record, in declaration order. -/
def grants (p : Need) : Fin 3 → Prop
  | 0 => p.discard
  | 1 => p.logical
  | 2 => p.runtime

theorem permits_iff (p : Need) (u : D) : Permits p u ↔ ∀ i, grants (need u) i → grants p i := by
  rw [Reference.least]
  refine ⟨fun h i => ?_,fun h => ⟨h 0,h 1,h 2⟩⟩
  match i with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2

/-- Alternatives, not sequential uses. Repeated alternatives do not add costs. -/
def permissions (us : List D) : Need :=
  ⟨us.any (need · |>.discard),us.any (need · |>.logical),us.any (need · |>.runtime)⟩

theorem resources (us : List D) :
    let valid := fun p => Covers p (· ∈ us)
    Least valid grants (permissions us) ∧ ∀ i, required valid grants i ↔
      ∃ u ∈ us, grants (need u) i := by
  intro valid
  apply realize
  · intro p
    exact ⟨fun h i ⟨u,m,k⟩ => (permits_iff p u).mp (h u m) i k,
      fun h u m => (permits_iff p u).mpr fun i k => h i ⟨u,m,k⟩⟩
  · intro i
    match i with
    | 0 | 1 | 2 => simp [grants,permissions,List.any_eq_true]

example : permissions [] = ⟨false,false,false⟩ := rfl
example : permissions [cost [.live],cost [.live]] = ⟨false,false,false⟩ := rfl
example : permissions [cost [.live,.live]] = ⟨false,true,true⟩ := rfl
example : permissions [cost [],cost [.hidden,.live]] = ⟨true,true,false⟩ := rfl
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
