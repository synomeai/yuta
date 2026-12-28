import research.ResourcesSubstitutionExact

/-! A single reduct suffices for every environment of marks, even in
the absence of a normalization hypothesis. This is an existence theorem. -/
namespace Yuta.Structural
open UK2 UK3 Param OneContext
variable {d : Sig} {m : Mask} {t u v : Expr}

theorem advance (h : Clear m (edges d u)) (s : Star u v) : Clear m (edges d v) :=
  (exactEdges _ _ _).mpr (copiesStar ((exactEdges _ _ _).mp h) s)

def need (xs : List Atom) (i : Nat) : Bool := decide (some i ∈ xs)

theorem contained (h : Clear m (edges d u)) (s : Star u v) :
    ∀ a ∈ edges d v, a ∈ edges d u := by
  have base : Clear (need (edges d u)) (edges d u) := by
    rintro (_|i) e
    · cases h none e
    · exact decide_eq_true e
  rintro (_|i) e
  · cases advance h s none e
  · exact of_decide_eq_true (advance base s _ e)

private theorem prune (ht : Star t u) (clear : Clear m (edges d u)) (l : List Atom) :
    ∃ v, Star u v ∧ ∀ i, some i ∈ l → some i ∈ edges d v →
      ∀ a, Copyable d a t → a i = true := by
  induction l with
  | nil => exact ⟨_,.refl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,uy,ok⟩ := ih
    by_cases k : ∀ i, some i = x → ∀ a, Copyable d a t → a i = true
    · refine ⟨y,uy,?_⟩
      intro i mem e
      rcases List.mem_cons.mp mem with h|h
      · exact k i h
      · exact ok i h e
    · simp only [Classical.not_forall] at k
      obtain ⟨j,rfl,a,⟨z,tz,p⟩,bad⟩ := k
      obtain ⟨w,yw,zw⟩ := confluence (ht.trans uy) tz
      refine ⟨w,uy.trans yw,?_⟩
      intro i mem e
      rcases List.mem_cons.mp mem with h|h
      · cases h
        exact (bad (advance ((exactEdges _ _ _).mpr p) zw _ e)).elim
      · exact ok i h (contained (advance clear uy) yw _ e)

theorem principal (d : Sig) (t : Expr) :
    ∃ v, Star t v ∧ ∀ a, Diagonal d a t ↔ Clear a (edges d v) := by
  simp only [exactCopy]
  by_cases good : ∃ a, Copyable d a t
  · obtain ⟨a,u,tu,s⟩ := good
    have h := (exactEdges _ _ _).mpr s
    obtain ⟨v,uv,keep⟩ := prune tu h (edges d u)
    refine ⟨v,tu.trans uv,fun b => ⟨?_,fun p => ⟨v,tu.trans uv,(exactEdges _ _ _).mp p⟩⟩⟩
    rintro q (_|i) mem
    · cases advance h uv _ mem
    · exact keep i (contained h uv _ mem) mem b q
  · exact ⟨t,.refl,fun b => ⟨fun p => (good ⟨b,p⟩).elim,
      fun h => ⟨_,.refl,(exactEdges _ _ _).mp h⟩⟩⟩

theorem normal (r : Star t u) (s : Compute.settled u = true) :
    Diagonal d m t ↔ Clear m (edges d u) := by
  rw [exactCopy]
  constructor
  · rintro ⟨v,tv,h⟩
    obtain ⟨w,uw,vw⟩ := confluence r tv
    cases Compute.starSettled uw s
    exact advance ((exactEdges _ _ _).mpr h) vw
  · exact fun h => ⟨_,r,(exactEdges _ _ _).mp h⟩

/-- A mark matters exactly when releasing every *other* slot still fails,
provided there is at least one successful assignment. -/
def except (i : Nat) : Mask := fun j => decide (j ≠ i)
theorem necessary {l : List Atom} (ok : Clear m l) (i : Nat) :
    some i ∈ l ↔ ¬ Clear (except i) l := by
  constructor
  · intro h c
    simpa [released,except] using c _ h
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h
    rintro (_|j) e
    · cases ok _ e
    · exact decide_eq_true (by intro p; cases p; exact bad e)

end Yuta.Structural
