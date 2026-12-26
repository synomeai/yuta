import Yuta.Surface.World

/-! Residual requirements in source order. Finding a proposed answer and
validating it are separate: a known type argument still has to typecheck. -/
namespace Surface.Requirements
variable {I A : Type}

def remaining (met : I → Bool) (xs : List I) := xs.filter fun x => !(met x)

theorem complete (met : I → Bool) (xs : List I) :
    remaining met xs = [] ↔ ∀ x ∈ xs, met x = true := by
  simp [remaining,List.filter_eq_nil_iff]

theorem compose (met : I → Bool) (xs ys : List I) :
    remaining met (xs ++ ys) = remaining met xs ++ remaining met ys := List.filter_append xs ys

/-- A partial assignment is projected onto the parameters of this call. -/
def gather (ask : I → Option A) (xs : List I) : Except (List I) (List A) :=
  match xs.mapM ask with
  | some ys => .ok ys
  | none => .error (remaining (fun i => (ask i).isSome) xs)

theorem gathered (ask : I → Option A) (xs : List I) (ys : List A) :
    gather ask xs = .ok ys ↔ xs.map ask = ys.map some := by
  have eq : gather ask xs = .ok ys ↔ xs.mapM ask = some ys := by
    unfold gather
    cases xs.mapM ask <;> simp
  rw [eq]
  clear eq
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases a : ask x <;> cases ys <;> simp [a,← ih]
    all_goals cases xs.mapM ask <;> simp

theorem missing (ask : I → Option A) (xs : List I) :
    (∃ ys, gather ask xs = .ok ys) ↔ remaining (fun i => (ask i).isSome) xs = [] := by
  rw [complete]
  have eq : (∃ ys, gather ask xs = .ok ys) ↔ (xs.mapM ask).isSome = true := by
    unfold gather
    cases xs.mapM ask <;> simp
  rw [eq]
  clear eq
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases a : ask x <;> simp [a,← ih]
    all_goals cases xs.mapM ask <;> simp

/-- Reordering requirements preserves solvability for a *fixed* assignment.
The returned arguments themselves are in the requested order. -/
theorem permuted (ask : I → Option A) {xs ys : List I} (p : xs.Perm ys) :
    (∃ vs, gather ask xs = .ok vs) ↔ ∃ vs, gather ask ys = .ok vs := by
  rw [missing,missing,complete,complete]
  exact ⟨fun h i hi => h i (p.mem_iff.mpr hi),fun h i hi => h i (p.mem_iff.mp hi)⟩

/-- An assumption may be delegated. A written hole, a refused part or a deferred constraint
always remains the responsibility of its author. -/
def delegated (allowed : String → Bool) (h : Hole) : Bool :=
  match h.kind with
  | .assumed => allowed h.key
  | .wanted | .waiting _ | .wrong _ => false

theorem discharged (allowed : String → Bool) (hs : List Hole) :
    remaining (delegated allowed) hs = [] ↔
      ∀ h ∈ hs, h.kind = .assumed ∧ allowed h.key = true := by
  rw [complete]
  apply forall_congr'
  intro h
  apply forall_congr'
  intro _
  cases k : h.kind <;> simp [delegated,k]

end Surface.Requirements

namespace Surface.Requirements
variable {A : Type}

/-- A proposal can be selected first exactly when it occurs in the evidence. -/
theorem selectable (facts : List (String × A)) (x : String) (a : A) :
    (∃ ys, facts.Perm ys ∧ ys.lookup x = some a) ↔ (x,a) ∈ facts := by
  constructor
  · rintro ⟨ys,p,e⟩
    obtain ⟨l,r,h,_⟩ := List.lookup_eq_some_iff.mp e
    exact p.mem_iff.mpr (List.mem_iff_append.mpr ⟨l,r,h⟩)
  · intro h
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
    exact ⟨(x,a)::(l ++ r),(List.perm_cons_append_cons _ (.refl _)).symm,List.lookup_cons_self⟩

/-- Necessary and sufficient, allowing missing parameters and repeated
observations of the same answer. The facts must be fixed before selection. -/
theorem order_independent (facts : List (String × A)) (x : String) :
    (∀ ys, facts.Perm ys → ys.lookup x = facts.lookup x) ↔
    ∀ a b, (x,a) ∈ facts → (x,b) ∈ facts → a = b := by
  constructor
  · intro h a b ha hb
    obtain ⟨ys,p,e⟩ := (selectable ..).mpr ha
    obtain ⟨zs,q,f⟩ := (selectable ..).mpr hb
    exact Option.some.inj (e.symm.trans ((h ys p).trans ((h zs q).symm.trans f)))
  · intro uniq ys p
    cases e : ys.lookup x with
    | none =>
      symm
      exact List.lookup_eq_none_iff.mpr fun z hz =>
        List.lookup_eq_none_iff.mp e z (p.mem_iff.mp hz)
    | some a =>
      have ha := (selectable facts x a).mp ⟨ys,p,e⟩
      cases f : facts.lookup x with
      | none => simpa using List.lookup_eq_none_iff.mp f (x,a) ha
      | some b => exact congrArg some (uniq a b ha ((selectable facts x b).mp ⟨_,.refl _,f⟩))

end Surface.Requirements
