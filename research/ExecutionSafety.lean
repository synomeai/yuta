import research.DynamicEvaluation
import research.ProgramTermination
import research.EnvironmentNormalization
import research.ResourceReduction

open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory.Execution
open Yuta.Term
variable {d : Env} {a t u : Expr} {n k m : Nat} {v : Yuta.Observation.View}

private theorem fieldsMore {i j}
    (ih : ∀ {x y}, Yuta.Observation.payload d i x = .ok y → Yuta.Observation.payload d j x = .ok y)
    {xs ys} (h : List.mapM (Yuta.Observation.payload d i) xs = .ok ys) :
    List.mapM (Yuta.Observation.payload d j) xs = .ok ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h ⊢
    obtain ⟨_,p,_,q,rfl⟩ := h
    exact ⟨_,ih p,_,rec q,rfl⟩

theorem payloadMore (h : Yuta.Observation.payload d k t = .ok v) (le : k ≤ n) :
    Yuta.Observation.payload d n t = .ok v := by
  induction k generalizing t v n with
  | zero => contradiction
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have go : ∀ {x y}, Yuta.Observation.payload d k x = .ok y → Yuta.Observation.payload d n x = .ok y :=
        fun e => ih e (by omega)
      cases t <;> try contradiction
      case pack s x y =>
        cases s <;> try contradiction
        simp only [Yuta.Observation.payload,bindOK,pureOK] at h ⊢
        obtain ⟨_,p,rfl⟩ := h
        exact ⟨_,fieldsMore go p,rfl⟩
      case intro key tag xs =>
        rw [Yuta.Observation.payload,bindOK] at h ⊢
        obtain ⟨f,e,p⟩ := h
        refine ⟨f,e,?_⟩
        split at p
        · simp only
          split at p
          · rename_i len
            simp only [len,ite_true,bindOK,pureOK] at p ⊢
            obtain ⟨_,b,rfl⟩ := p
            exact ⟨_,fieldsMore go b,rfl⟩
          · contradiction
        · contradiction

-- VM termination follows from successful compilation alone. Rel is
-- quantified over all evaluation and projection budgets independently.
theorem runs {b : Dynamic.Block} (gen : Dynamic.gen d m [] t = .ok b)
    {fuel} (le : b.depth ≤ fuel) :
    ∃ x, YutaRun.eval fuel [] b.code = .ok x ∧ Dynamic.Rel d t x := by
  have base : Dynamic.Frame d [] (plug []) [] := by intro i e; simp at e
  obtain ⟨x,u,_,r⟩ := Dynamic.safe base m gen fuel le
  rw [runPlug,runEmpty,id_eq] at r
  exact ⟨x,u,r⟩

theorem dynamicResult {b : Dynamic.Block} (gen : Dynamic.gen d m [] t = .ok b)
    (sn : SN t) (ev : Star t u) (nf : normal u = true) (data : Yuta.Observation.payload d k u = .ok v)
    {fuel} (le : b.depth ≤ fuel) :
    ∃ x, YutaRun.eval fuel [] b.code = .ok x ∧ ∀ j ≥ k, Machine.read j x = some v := by
  obtain ⟨x,l,r⟩ := runs gen le
  obtain ⟨b,h⟩ := Observation.earlyEq sn ev nf d
  exact ⟨x,l,fun _ ge => r ((h b (Nat.le_refl _) _).trans (payloadMore data ge))⟩

-- No replay or post-normalization type check is assumed.
theorem hybridResult (ok : Request.check ⟨[],a⟩ d t = .ok ())
    (budget : Nat) (ev : computeAt budget (expanded d t) = .ok u) (data : Yuta.Observation.payload d k u = .ok v)
    (hk : k ≤ budget) (compiler : Nat)
    (ready : Dynamic.Ready d a t compiler) :
    Dynamic.hybrid d a t compiler budget = .ok v := by
  unfold Dynamic.hybrid
  rcases ready with ⟨b,gen⟩ | fallback
  · rw [gen]
    unfold Dynamic.compile at gen
    rw [bindOK] at gen
    obtain ⟨_,_,p⟩ := gen
    obtain ⟨_,l,r⟩ := dynamicResult p (checkedStrong ok).2 (Compute.star ev) (checkedNormal ok ev) data (Nat.le_refl _)
    exact bindOK.mpr ⟨_,l,by rw [r _ hk]; rfl⟩
  · simp only [fallback,ite_true]
    obtain ⟨p,l,r⟩ := Machine.residualSim d budget (payloadMore data hk)
    have c : Machine.compile d a t budget = .ok p :=
      bindOK.mpr ⟨_,ok,bindOK.mpr ⟨_,ev,l⟩⟩
    exact bindOK.mpr ⟨p,c,bindOK.mpr ⟨_,p.execute [] (Nat.le_refl _),by rw [r]; rfl⟩⟩

theorem totalExecution (ok : Request.check ⟨[],a⟩ d t = .ok ())
    (total : Termination.Total (expanded d t))
    (data : ∀ w, Star (expanded d t) w → normal w = true → ∃ j y, Yuta.Observation.payload d j w = .ok y) :
    ∃ w y bound, Yuta.Typing.Types (asSig {d with globals := []}) [] w (expanded d a) ∧ normal w = true ∧
      ∀ i ≥ bound, computeAt i (expanded d t) = .ok w ∧ Yuta.Observation.payload d i w = .ok y ∧
        ∀ compiler, Dynamic.Ready d a t compiler → Dynamic.hybrid d a t compiler i = .ok y := by
  obtain ⟨w,i,nf,h⟩ := total.expandedComputes ok
  have e := h i (Nat.le_refl _)
  obtain ⟨j,y,p⟩ := data w (Compute.star e) nf
  exact ⟨w,y,max i j,Delta.expandedNorm ok e,nf,fun _ le =>
    ⟨h _ (by omega),payloadMore p (by omega),hybridResult ok _ (h _ (by omega)) p (by omega)⟩⟩

theorem totalSafety {q : Request} (ok : q.check d t = .ok ()) (total : Termination.Total t) :
    ∃ w i before after, normal w = true ∧ (∀ j ≥ i, computeAt j t = .ok w) ∧
      Yuta.Typing.Types (asSig d) q.ctx w q.expected ∧ q.measure d t true = .ok before ∧
      Spends d q.ctx w after ∧ Within after before ∧ InBudget (resources d q.ctx) after := by
  obtain ⟨w,i,nf,h⟩ := total.computes ok
  obtain ⟨ty,b,c,l,r⟩ := normSafety ok (h i (Nat.le_refl _))
  exact ⟨w,i,b,c,nf,h,ty,l,r⟩

#print axioms runs
#print axioms dynamicResult
#print axioms totalExecution
#print axioms totalSafety
end Yuta.Metatheory.Execution
