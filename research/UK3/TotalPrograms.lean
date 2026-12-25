import research.UK3.Termination
import research.UK3.TotalArms
import research.UK3.Dynamic

namespace UK3.Termination
open UK2

-- A terminating syntactic test, independent of compiler success. Its fuel
-- bounds traversal depth, not execution. Unlike gen, this traverses every
-- argument, including indices and erased fields, and retained annotations.
-- The normalizer immediately contracts direct calls and pair elimination,
-- so annotations discarded at those steps impose no condition.
def direct : Nat → Expr → Bool
  | 0,_ => false
  | _+1,.var _ | _+1,.univ _ => true
  | n+1,.pi _ _ a b | n+1,.sigma _ _ a b | n+1,.lam _ _ a b =>
      direct n a && direct n b
  | n+1,.pack a x y => direct n a && direct n x && direct n y
  | n+1,.fam _ xs | n+1,.intro _ _ xs => xs.all (direct n)
  | n+1,.app (.lam _ _ _ b) x => direct n x && direct n b
  | n+1,.split (.pack _ x y) _ t => direct n x && direct n y && direct n t
  | _,_ => false

private theorem pushed {s : Sub} {x} (h : ∀ i, Total (s i)) (p : Total x) :
    ∀ i, Total (Dynamic.push s x i) := by
  intro i
  cases i with
  | zero => exact p
  | succ i => exact h i

private theorem underBinder {s : Sub} (h : ∀ i, Total (s i)) : ∀ i, Total (up s i) := by
  intro i
  cases i with
  | zero => exact Total.var _
  | succ i => exact (h i).shift 1

theorem directRun {n t} (ok : direct n t = true) {s : Sub} (h : ∀ i, Total (s i)) :
    Total (run s t) := by
  induction n generalizing t s with
  | zero => contradiction
  | succ n ih =>
    have fields : ∀ xs : List Expr, xs.all (direct n) = true → AllTotal (xs.map (run s)) := by
      intro xs all x mem
      obtain ⟨_,e,rfl⟩ := List.mem_map.mp mem
      exact ih (List.all_eq_true.mp all _ e) h
    cases t with
    | var => rw [runVar]; exact h _
    | univ => rw [runUniv]; exact .univ _
    | global | elim => contradiction
    | pi =>
      rw [runPi]
      simp only [direct,Bool.and_eq_true] at ok
      exact .pi (ih ok.1 h) (ih ok.2 (underBinder h))
    | sigma =>
      rw [runSigma]
      simp only [direct,Bool.and_eq_true] at ok
      exact .sigma (ih ok.1 h) (ih ok.2 (underBinder h))
    | lam =>
      rw [runLam]
      simp only [direct,Bool.and_eq_true] at ok
      exact .lam (ih ok.1 h) (ih ok.2 (underBinder h))
    | pack =>
      rw [runPack]
      simp only [direct,Bool.and_eq_true] at ok
      exact .pack (ih ok.1.1 h) (ih ok.1.2 h) (ih ok.2 h)
    | intro =>
      rw [runIntro]
      exact .intro (fields _ (by simpa only [direct] using ok))
    | fam =>
      rw [runFam]
      exact .fam (fields _ (by simpa only [direct] using ok))
    | app f x =>
      cases f <;> try contradiction
      case lam =>
        simp only [direct,Bool.and_eq_true] at ok
        rw [runApp,runLam]
        apply Total.beta
        rw [Dynamic.beta]
        exact ih ok.2 (pushed h (ih ok.1 h))
    | split a _ _ =>
      cases a <;> try contradiction
      case pack =>
        simp only [direct,Bool.and_eq_true] at ok
        rw [runSplit,runPack]
        apply Total.unpack
        rw [Dynamic.two]
        exact ih ok.2 (pushed (pushed h (ih ok.1.1 h)) (ih ok.1.2 h))

theorem directTotal {n t} (ok : direct n t = true) : Total t := by
  simpa only [idRun,id_eq] using directRun ok (s := Expr.var) Total.var

-- No assumption about the successful completion of observe, norm, or
-- replay. The source check inside compile pays all erased obligations.
theorem dynamicTotal {d a t m b n} (ok : Dynamic.compile d a t m = .ok b)
    (source : direct n (expanded d t) = true) :
    ∃ u bound, normal u = true ∧
      Judges {d with globals := []} [] u (expanded d a) ∧
      (∀ k ≥ bound, norm k (expanded d t) = .ok u) ∧
      (∀ k v, UK25.payload d k u = .ok v → Dynamic.execute b k = .ok v) := by
  obtain ⟨u,bound,stable,done⟩ := directTotal source
  have eq := done bound (Nat.le_refl _)
  refine ⟨u,bound,stable,Delta.expandedNorm (Dynamic.checked ok) eq,done,?_⟩
  intro k v view
  unfold Dynamic.compile at ok
  rw [bindOK] at ok
  obtain ⟨_,_,gen⟩ := ok
  have base : Dynamic.Frame d [] (plug []) [] := by intro i e; simp at e
  obtain ⟨x,e,_,r⟩ := Dynamic.safe base m gen b.depth (Nat.le_refl _)
  rw [runPlug,runEmpty,id_eq] at r
  have l := r ((Observation.earlyEq eq d k).trans view)
  exact bindOK.mpr ⟨_,e,by rw [l]; rfl⟩

#print axioms directRun
#print axioms dynamicTotal
end UK3.Termination

namespace UK3.Termination
open UK2 Expr

-- This is a counterexample about gen alone. It uses a raw, unchecked
-- source. The forged family in Negative is rejected by audit.
private def omitted : Expr :=
  .pack (.sigma .index .index (.univ 0) (.univ 0)) Negative.loop (.univ 0)

#guard (Dynamic.gen {} 2 [] omitted).isOk
#guard !direct 12 omitted

theorem genInsufficient : ¬ (∀ {d m t}, (Dynamic.gen d m [] t).isOk = true → Total t) := by
  intro h
  obtain ⟨u,b,_,e⟩ := h (d := {}) (m := 2) (t := omitted) (by rfl)
  have ok := e (b+1) (by omega)
  rw [norm.eq_def] at ok
  simp only [omitted,step,bindOK] at ok
  obtain ⟨_,_,_,x,_⟩ := ok
  rw [Negative.timesOut] at x
  contradiction

-- An open annotation under the second component, a call, and a split.
#guard direct 8 (.app (.lam .once lin (.univ 1)
  (.split (.pack (.sigma .index lin (.univ 1) (.var 0)) (.var 0) (.var 0))
    (.univ 1) (.intro "Data" 0 [.var 1,.var 0]))) (.univ 0))

#print axioms genInsufficient
end UK3.Termination
