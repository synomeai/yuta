import research.Four.Link
namespace Yuta.Four
open Yuta.Term Yuta.Metatheory
open Yuta.Admission (Fams Linked TermOK scope)
variable {D : Fams} {is : List Yuta.Admission.Item} {t A : Expr} {u : Uses}

/-- Exactly the judgment obtained by transporting a given usage account. -/
def Transported (l : Linked D is) (t A : Expr) (u : Uses) :=
  TermOK D (scope l.out.items) (run l.ren.sub t) (run l.ren.sub A) (l.ren.pull u)

theorem free_iff (ok : Yuta.Typing.Ready D.sig) (l : Linked D is)
    (client : TermOK D (scope is) t A u) :
    Free l ↔ Transported l t A u := by
  refine ⟨l.term ok client,?_⟩
  intro j i m extra present
  have budget := j.budget
  rw [← l.out.eq] at budget
  have h := budget i ⟨m,.univ 0⟩ (by simp only [Yuta.Admission.Scope.frame,List.getElem?_map,present,Option.map_some])
  rw [l.ren.pullNo extra] at h
  exact h

/-- An executable decision on new entries alone. -/
def scan (l : Linked D is) :=
  l.out.scope.names.zipIdx.all fun z =>
    (l.ren.back z.2).isSome || decide (YutaUsage.Fits z.1 0)

theorem scan_iff (l : Linked D is) : scan l = true ↔ Free l := by
  unfold scan
  rw [List.all_eq_true]
  constructor
  · intro h i m extra present
    have ok := h (m,i) (List.mem_zipIdx_iff_getElem?.mpr present)
    simpa [extra] using ok
  · rintro h ⟨m,i⟩ mem
    have present := List.mem_zipIdx_iff_getElem?.mp mem
    cases e : l.ren.back i with
    | some j => simp
    | none => simp [h i m e present]

def transportDecision (ok : Yuta.Typing.Ready D.sig) (l : Linked D is)
    (client : TermOK D (scope is) t A u) : Decidable (Transported l t A u) :=
  if yes : scan l = true then .isTrue ((free_iff ok l client).mp ((scan_iff l).mp yes))
  else .isFalse fun h => yes ((scan_iff l).mpr ((free_iff ok l client).mpr h))

/-- One test per link suffices for all prior clients. The reverse needs
at least one client to prevent a vacuous universal quantifier. -/
theorem batch (ok : Yuta.Typing.Ready D.sig) (l : Linked D is)
    (client : TermOK D (scope is) t A u) :
    scan l = true ↔ ∀ x B v, TermOK D (scope is) x B v → Transported l x B v := by
  rw [scan_iff]
  exact ⟨fun free _ _ _ j => l.term ok j free,fun all => (free_iff ok l client).mpr (all _ _ _ client)⟩
end Yuta.Four
