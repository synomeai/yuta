import Yuta.Ownership_Binding_Execution

namespace Binding.Code
variable {D G : Type} {A : Ty G} {B : Ty (Ext G A)}

/-- The argument may compute. Bind once, retain the witness, then
run the open body under the lifted simultaneous value substitution. -/
def cut (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B) :
    Code D (SumT A B ∘ s) :=
  .bind (B := B ∘ lift s A) u (sub (lift s A) b)

abbrev extend (s : D → G) (u : Code D (A ∘ s)) (d : D) : Ext G A :=
  ⟨s d,(plan u d).value⟩

def total (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B) (d : D) :=
  seq (account u d) (account b (extend (A := A) s u d))

/-- A test can depend on both components of the dependent pair and
the final resource state. None fails every such test. -/
def observes {X H : Type} (o : Option (X × H)) (Q : X → H → Prop) :=
  ∃ v k, o = some (v,k) ∧ Q v k

theorem planCut (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B) (d : D) :
    plan (cut s u b) d =
    ⟨⟨(plan u d).value,(plan b (extend (A := A) s u d)).value⟩,
      (plan u d).events ++ (plan b (extend (A := A) s u d)).events⟩ := by
  simp only [cut,plan,natural]

theorem charges (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B) (d : D) :
    account (cut s u b) d = total s u b d := by
  simp only [account,planCut,append,total]

/-- One law for arbitrary dependent bodies, terms under a binder,
shared resource addresses, and all successful outcome tests.
On the left evaluation runs actual code. On the right only summaries
of the two components in the original contexts are inspected. -/
theorem fundamental (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (d : D) (h : Heap) (Q : SumT A B (s d) → Heap → Prop) :
    observes (eval (cut s u b) d h) Q ↔
    ∃ j k, Pays (account u d) h j ∧
      Pays (account b (extend (A := A) s u d)) j k ∧
      Q ⟨(plan u d).value,(plan b (extend (A := A) s u d)).value⟩ k := by
  constructor
  · rintro ⟨v,k,e,q⟩
    rw [exactRun,charges,planCut,total,compose] at e
    obtain ⟨rfl,j,a,c⟩ := e
    exact ⟨j,k,a,c,q⟩
  · rintro ⟨j,k,a,c,q⟩
    refine ⟨_,k,?_,q⟩
    rw [exactRun,charges,planCut,total,compose]
    exact ⟨rfl,j,a,c⟩

/-- Factoring the computation by value substitution requires carrying
the argument's demand even if the bound variable is not used. -/
theorem factor (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (d : D) (h : Heap) :
    eval (cut s u b) d h =
    (play (plan u d).events h).bind fun j =>
      (eval (sub (extend (A := A) s u) b) d j).map fun y =>
        (⟨(plan u d).value,y.1⟩,y.2) := by
  rw [execute,planCut]
  simp only [force,play_append,execute,natural]
  cases play (plan u d).events h with
  | none => rfl
  | some j =>
    simp only [Option.bind_some]
    cases play (plan b (extend (A := A) s u d)).events j <;> rfl

/-- An externally supplied frame is preserved without rechecking the
open body on the enlarged state. -/
theorem framed (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (d : D) (h f : Heap) (ok : Enough (total s u b d) h) :
    eval (cut s u b) d (add h f) =
      some (⟨(plan u d).value,(plan b (extend (A := A) s u d)).value⟩,
        add (rest (total s u b d) h) f) := by
  apply locality
  rw [exactRun,charges,planCut]
  exact ⟨rfl,pays_iff.mpr ⟨ok,rfl⟩⟩

/-- Substitute the value but skip evaluation entirely. This is only
correct when the downstream contract absorbs the initial charge. -/
def skip (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B) :
    Code D (SumT A B ∘ s) :=
  .map (fun d y => ⟨(plan u d).value,y⟩) (sub (extend (A := A) s u) b)

theorem skip_iff (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B) (d : D) :
    (∀ h, eval (cut s u b) d h = eval (skip s u b) d h) ↔
    total s u b d = account b (extend (A := A) s u d) := by
  rw [indist,charges,planCut]
  simp only [skip,account,plan]
  rw [natural b (extend (A := A) s u) d, and_iff_right rfl]

/-- Reindex the whole cut, or first reindex its argument and then
plug it into the unchanged body. This equality holds on syntax. -/
theorem cut_sub {E : Type} (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (r : E → D) :
    sub r (cut s u b) = cut (s ∘ r) (sub r u) b := by
  simp only [cut,sub,sub_comp]
  rfl

end Binding.Code
