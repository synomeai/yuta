import YutaR1
namespace Yuta.R2
namespace History
variable {I O S T : Type}
abbrev H (I : Type) := List I
def future (f : H I → O) (h k : H I) := f (h ++ k)
def State (f : H I → O) := {r : H I → O // ∃ h, future f h = r}
def atH (f : H I → O) (h : H I) : State f := ⟨future f h,h,rfl⟩
def step {f : H I → O} (s : State f) (i : I) : State f :=
  ⟨fun k => s.val (i::k),by
    obtain ⟨h,e⟩ := s.property
    exact ⟨h++[i],by rw [← e]; funext k; simp [future]⟩⟩
theorem nextH (f : H I → O) (h : H I) (i : I) :
    step (atH f h) i = atH f (h++[i]) := by
  apply Subtype.ext
  funext k
  simp [step,atH,future]
theorem output (f : H I → O) (h : H I) : (atH f h).val [] = f h := by
  simp [atH,future]
def tracks (c : H I → S) :=
  ∀ h k, c h = c k → ∀ i, c (h++[i]) = c (k++[i])
theorem extend (c : H I → S) (t : tracks c) (h k : H I) (e : c h = c k)
    (w : H I) : c (h++w) = c (k++w) := by
  induction w generalizing h k with
  | nil => simpa
  | cons i w ih => simpa using ih _ _ (t _ _ e i)
theorem minimal (f : H I → O) (c : H I → S) (t : tracks c)
    (r : ∀ h k, c h = c k → f h = f k) :
    ∃ d : {s : S // ∃ h, c h = s} → State f, Function.Surjective d ∧
      ∀ h, d ⟨c h,h,rfl⟩ = atH f h := by
  let d := fun s : {s : S // ∃ h, c h = s} => atH f s.property.choose
  have eq (h) : d ⟨c h,h,rfl⟩ = atH f h := by
    apply Subtype.ext
    funext w
    exact r _ _ (extend c t _ h (Exists.choose_spec (show ∃ u, c u = c h from ⟨h,rfl⟩)) w)
  refine ⟨d,?_,eq⟩
  intro s
  obtain ⟨h,e⟩ := s.property
  exact ⟨_,(eq h).trans (Subtype.ext e)⟩

-- A finite deterministic implementation of a relation on histories.
def fits (R : H I → O → Prop) (S : Type) :=
  ∃ (init : S) (next : S → I → S) (read : S → O),
    ∀ h : H I, R h (read (h.foldl next init))
theorem memory [Inhabited O] (R : H I → O → Prop) (S : Type) :
    fits R S ↔ ∃ c : H I → S, tracks c ∧ ∀ s, ∃ o, ∀ h, c h = s → R h o := by
  constructor
  · rintro ⟨init,n,r,g⟩
    refine ⟨fun h => h.foldl n init,?_,fun s => ⟨r s,fun h e => e ▸ g h⟩⟩
    intro h k e i
    simp only [List.foldl_append,e]
  · rintro ⟨c,t,out⟩
    letI : Inhabited S := ⟨c []⟩
    obtain ⟨n,d⟩ := (B8.Contract.factor c (fun h i => c (h++[i]))).mpr
      (fun h k e => funext (t h k e))
    refine ⟨c [],n,fun s => (out s).choose,fun h => ?_⟩
    apply (out _).choose_spec h
    have gen (w a : H I) : c (a++w) = w.foldl n (c a) := by
      induction w generalizing a with
      | nil => simp
      | cons i w ih =>
        have e := ih (a++[i])
        rw [congrFun (d a) i] at e
        simpa using e
    simpa using gen h []
end History
end Yuta.R2
