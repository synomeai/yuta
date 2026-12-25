import research.M1.Audit
import research.UK3.Runs

namespace M1.Direct
open UK2

private theorem planMore {α n m} (p : Plan α) (v : α)
    (more : ∀ q x, old n q = .ok x → old m q = .ok x)
    (h : test n p = .ok v) : test m p = .ok v := by
  induction p with
  | done => exact h
  | ask q k ih =>
    rw [test,UK3.bindOK] at h ⊢
    obtain ⟨x,e,r⟩ := h
    exact ⟨x,more q x e,ih x r⟩

private theorem queryMore {n m} (le : n ≤ m) (q : Query) (x : Out q)
    (h : old n q = .ok x) : old m q = .ok x := by
  induction n generalizing m q with
  | zero => cases q <;> contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [unfoldOld] at h ⊢
      exact planMore _ _ (ih (Nat.le_of_succ_le_succ le)) h

-- Even for raw terms, a successful evaluation remains successful.
theorem computeMore {n m t u} (h : computeAt n t = .ok u) (le : n ≤ m) :
    computeAt m t = .ok u :=
  queryMore (Nat.succ_le_succ le) (.normalize t) u h

#print axioms computeMore
end M1.Direct

namespace M1.Total
open UK2 UK3

/-- A checked, expanded request can produce the very same certificate
    directly, without running a bounded interpreter or replaying a trace. -/
def normalCertificate {d q t} (ok : Request.check q d t = .ok ()) :
    UK3.NormalForm (expanded d t) :=
  let sn := (checkedStrong ok).2
  ⟨nf _ sn,(reaches sn).1,by
    obtain ⟨p,f⟩ := reaches sn
    exact resolvedNormal f (Delta.noGlobals (Delta.expandedMulti ok p) rfl)⟩

theorem certificateAgrees {d q t} (r : Result d q t) :
    (normalCertificate r.input).term = r.term :=
  (normalCertificate r.input).unique r.toNormalForm

#print axioms certificateAgrees

theorem replacementPreserves {α : Sort _} (client : Normalizer → α) (a b : Normalizer) :
    client a = client b := congrArg client (interchangeable a b)

/-- Changing the certified implementation cannot change the conversion test. -/
theorem replaceComparison (alg : Normalizer) {t u} (x : SN t) (y : SN u) :
    ((alg t x).val == (alg u y).val) = true ↔ Converts t u := by
  rw [interchangeable alg certified,← exactConversion x y,same,Bool.or_eq_true]
  refine ⟨.inr,?_⟩
  rintro (e | e)
  · cases eq_of_beq e; exact beq_self_eq_true _
  · exact e

-- The machine always answers, and what it shows is the runtime projection.
theorem machineProjection {d : Env} {q : UK2.Request} {t} (closed : q.ctx = []) (h : q.check d t = .ok ())
    (sn : SN (expanded d t)) :
    ∃ c v, (∃ n, ∀ m ≥ n, Surface.Machine.genAt d m [] (expanded d t) = .ok c) ∧
      (∃ n, ∀ m ≥ n, Surface.Machine.evalAt m [] c = .ok v) ∧
      ∀ l b, Surface.Machine.viewAt d l v = .ok b ↔ UK25.payload d l (nf (expanded d t) sn) = .ok b := by
  obtain ⟨c,v,gen,ev,sh⟩ := Surface.Machine.runs closed h
  obtain ⟨_,e⟩ := computed sn
  exact ⟨c,v,gen,ev,fun _ _ => sh _ _ _ _ e⟩

-- Even a closed accepted universe is absent at runtime.
theorem cannotShowAll :
    accepts {} ⟨[],.univ 1⟩ (.univ 0) = true ∧
    ¬ ∃ x a, Surface.Machine.load {} (.univ 0) = .ok x ∧
      Surface.Machine.view {} x = .ok a := by
  constructor
  · apply (accepts_iff ..).mpr
    exact ⟨builtEmpty,.nil,⟨_,.univ⟩,.univ,trivial,⟨UK3.zero,by rw [Allow]; rfl⟩,
      UK3.zero,by rw [Allow]; rfl,fun i => Fin.elim0 i⟩
  · rintro ⟨x,a,h,k⟩
    have e : Surface.Machine.load {} (.univ 0) = .ok .absent := rfl
    cases Except.ok.inj (h.symm.trans e)
    contradiction

namespace Raw
open UK3.Discarded

theorem dupNormal : Irreducible dup := by
  intro u r
  cases r with
  | lamL a => cases a
  | lamR b => cases b with
    | appL a => cases a
    | appR a => cases a

theorem onlyLoop {u} (r : Red omega u) : u = omega := by
  cases r with
  | beta => simp [omega,dup,UK2.subst,mapVars,lift]
  | appL a | appR a => exact (dupNormal _ a).elim

theorem stuck {u} (s : Star omega u) : u = omega := by
  suffices ∀ t v, Reds t v → t = omega → v = omega from this _ _ s.reds rfl
  intro t v r
  induction r with
  | refl => exact id
  | cons a _ ih => rintro rfl; exact ih (onlyLoop a)

-- No *total* function producing a genuine normal form on every raw Expr.
theorem noRaw : ¬ ∃ f : Expr → Expr, ∀ t, Normalizes t (f t) := by
  rintro ⟨f,h⟩
  obtain ⟨s,n⟩ := h omega
  rw [stuck s] at n
  exact n _ (headRed spin)

-- Reachability with no distinct reduct alone is insufficient outside SN.
theorem stableLoop : StableForm omega ∧ ¬ Irreducible omega :=
  ⟨fun r => (stuck r).symm,fun h => h _ (headRed spin)⟩
end Raw

#print axioms uniqueNF
#print axioms normalizeIn_iff
#print axioms interchangeable
#print axioms replaceComparison
#print axioms machineProjection
#print axioms cannotShowAll
#print axioms Raw.noRaw
end M1.Total
