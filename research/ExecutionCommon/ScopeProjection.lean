import UnifiedRelease

/-! A projection of names acts on the endpoints of a route. Its source
is an ownership obligation, which may survive even when its name goes away. -/
namespace UnifiedRelease
open Yuta.Memory Arena ReadSub

/-- The partial renaming of retained positions as an ordinary substitution. -/
def endpoints (keep : Mask) (to : Nat → Nat) : ReadSub.Sub :=
  fun i => if keep i then [(to i,false)] else []

variable {keep : Mask} {to : Nat → Nat}

/-- Keeping the same slots transports coverage by the substitution theorem. -/
theorem projectCover {a r r' i xs}
    (slots : ∀ (k : Nat) y, r'[k]? = some (some y) →
      ∃ j : Nat, keep j = true ∧ to j = k ∧ r[j]? = some (some y))
    (lt : i < List.length a) (cov : Covers a r i xs) :
    Covers a r' i (subst (endpoints keep to) xs) := by
  refine substitute ?_ lt cov
  intro k y e _ _ path
  obtain ⟨j,h,rfl,get⟩ := slots k y e
  exact ⟨j,y,false,get,path,by simp [endpoints,h],fun _ => rfl⟩

/-- The two kinds of observation must agree on retained positions and be
absent elsewhere. A zero usage bill alone does not supply this premise. -/
theorem projectQuery {n small : Need}
    (use : ∀ j, n.use j = (keep j && small.use (to j)))
    (ask : ∀ j, n.ask true j = (keep j && small.ask true (to j))) (xs : Route) :
    keeps small (subst (endpoints keep to) xs) = keeps n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    change query true small _ = query true n _ at ih
    simp only [keeps,subst,List.flatMap_cons,List.any_append,query,List.any_cons] at ih ⊢
    rw [ih]
    cases b <;> cases h : keep i <;> simp [endpoints,use,ask,h]

/-- Keep all issued owners, even those missing from the projected context.
The actual exit plan has exactly the same IDs in the same order. -/
theorem projectExit (q : Output) (small : Need)
    (use : ∀ j, q.rights.use j = (keep j && small.use (to j)))
    (ask : ∀ j, q.rights.ask true j = (keep j && small.ask true (to j)))
    (xs : BindingRelease.ScopeCode) (r bs rest) :
    drops small (compose (endpoints keep to) (StockRoute.routes (BindingRelease.rights xs)))
      (BindingRelease.issued xs) = (generate q xs r bs rest).ids := by
  simp only [generate,drops,compose,projectQuery use ask]

#print axioms projectCover
#print axioms projectExit
end UnifiedRelease
