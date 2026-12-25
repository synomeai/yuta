import research.UK3.Dynamic
import research.UK3.NormalForm
import research.UK3.Termination
import research.UK3.ResourceSteps

namespace UK3.Execution
open UK2
variable {d : Env} {a t u : Expr} {n k m : Nat} {v : UK25.View}

private theorem fieldsMore {i j}
    (ih : ∀ {x y}, UK25.payload d i x = .ok y → UK25.payload d j x = .ok y)
    {xs ys} (h : List.mapM (UK25.payload d i) xs = .ok ys) :
    List.mapM (UK25.payload d j) xs = .ok ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h ⊢
    obtain ⟨_,p,_,q,rfl⟩ := h
    exact ⟨_,ih p,_,rec q,rfl⟩

theorem payloadMore (h : UK25.payload d k t = .ok v) (le : k ≤ n) :
    UK25.payload d n t = .ok v := by
  induction k generalizing t v n with
  | zero => contradiction
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have go : ∀ {x y}, UK25.payload d k x = .ok y → UK25.payload d n x = .ok y :=
        fun e => ih e (by omega)
      cases t <;> try contradiction
      case pack s x y =>
        cases s <;> try contradiction
        simp only [UK25.payload,bindOK,pureOK] at h ⊢
        obtain ⟨_,p,rfl⟩ := h
        exact ⟨_,fieldsMore go p,rfl⟩
      case intro key tag xs =>
        rw [UK25.payload,bindOK] at h ⊢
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
    (ev : norm n t = .ok u) (data : UK25.payload d k u = .ok v)
    {fuel} (le : b.depth ≤ fuel) :
    ∃ x, YutaRun.eval fuel [] b.code = .ok x ∧ ∀ j ≥ k, Machine.read j x = some v := by
  obtain ⟨x,l,r⟩ := runs gen le
  exact ⟨x,l,fun _ ge => r ((Observation.earlyEq ev d _).trans (payloadMore data ge))⟩

-- No replay or post-normalization type check is assumed.
theorem hybridResult (ok : Request.check ⟨[],a⟩ d t = .ok ())
    (ev : norm n (expanded d t) = .ok u) (data : UK25.payload d k u = .ok v)
    (budget : Nat) (hn : n ≤ budget) (hk : k ≤ budget) (compiler : Nat)
    (ready : Dynamic.Ready d a t compiler) :
    Dynamic.hybrid d a t compiler budget = .ok v := by
  unfold Dynamic.hybrid
  rcases ready with ⟨b,gen⟩ | fallback
  · rw [gen]
    unfold Dynamic.compile at gen
    rw [bindOK] at gen
    obtain ⟨_,_,p⟩ := gen
    obtain ⟨_,l,r⟩ := dynamicResult p ev data (Nat.le_refl _)
    exact bindOK.mpr ⟨_,l,by rw [r _ hk]; rfl⟩
  · simp only [fallback,ite_true]
    have early := (Observation.earlyEq (normMonotone ev hn) d budget).trans (payloadMore data hk)
    obtain ⟨p,l,r⟩ := Machine.lowerSim d budget budget early
    have c : Machine.compile d a t budget = .ok p := bindOK.mpr ⟨_,ok,l⟩
    exact bindOK.mpr ⟨p,c,bindOK.mpr ⟨_,p.execute [] (Nat.le_refl _),by rw [r]; rfl⟩⟩

theorem totalExecution (ok : Request.check ⟨[],a⟩ d t = .ok ())
    (total : Termination.Total (expanded d t))
    (data : ∀ w, Star (expanded d t) w → normal w = true → ∃ j y, UK25.payload d j w = .ok y) :
    ∃ w y bound, Judges {d with globals := []} [] w (expanded d a) ∧ normal w = true ∧
      ∀ i ≥ bound, norm i (expanded d t) = .ok w ∧ UK25.payload d i w = .ok y ∧
        ∀ compiler, Dynamic.Ready d a t compiler → Dynamic.hybrid d a t compiler i = .ok y := by
  obtain ⟨w,i,nf,h⟩ := total
  have e := h i (Nat.le_refl _)
  obtain ⟨j,y,p⟩ := data w (normStar e) nf
  exact ⟨w,y,max i j,Delta.expandedNorm ok e,nf,fun _ le =>
    ⟨h _ (by omega),payloadMore p (by omega),hybridResult ok e p _ (by omega) (by omega)⟩⟩

theorem totalSafety {q : Request} (ok : q.check d t = .ok ()) (total : Termination.Total t) :
    ∃ w i before after, normal w = true ∧ (∀ j ≥ i, norm j t = .ok w) ∧
      Judges d q.ctx w q.expected ∧ q.measure d t true = .ok before ∧
      Spends d q.ctx w after ∧ Within after before ∧ InBudget (resources d q.ctx) after := by
  obtain ⟨w,i,nf,h⟩ := total
  obtain ⟨ty,b,c,l,r⟩ := normSafety ok (h i (Nat.le_refl _))
  exact ⟨w,i,b,c,nf,h,ty,l,r⟩

#print axioms runs
#print axioms dynamicResult
#print axioms totalExecution
#print axioms totalSafety
end UK3.Execution
