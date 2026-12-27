import research.C3.Boundary

namespace Yuta.Computation.Original
open Surface Reread UK3 Contracts
open UK2 hiding Val cost
open Meaning (Val evalAt applyAt)
open OneContext.Moves (Ev)

variable {a : List Module} {ws : List Val} {f : Val} {R : Spec}

/-- The exact demand made by a finite spine of applications. -/
def demand (a : List Module) : List Val → Spec → Spec
  | [],R => R
  | x::xs,R => Arrow a (AtValue x) (fun _ => demand a xs R)

theorem demanded : Client a (demand a ws R) ws R := by
  induction ws with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

theorem demand_iff : demand a ws R f ↔
    ∃ o, Meaning.Comp.gives (applyAt a · f ws) o ∧ R o := by
  refine ⟨demanded.progress,?_⟩
  induction ws generalizing f with
  | nil =>
    rintro ⟨o,⟨n,ap⟩,post⟩
    dsimp only at ap
    rw [applyNil] at ap
    cases ap
    exact post
  | cons x xs ih =>
    rintro ⟨o,⟨n,ap⟩,post⟩ z hz
    cases (show z = x from hz)
    dsimp only at ap
    cases f with
    | fn =>
      obtain ⟨i,v,_,h,k⟩ := applySplit ap
      exact ⟨v,⟨_,h⟩,ih ⟨o,⟨i,k⟩,post⟩⟩
    | proof =>
      rw [applyProof] at ap
      cases ap
      exact ⟨.proof,⟨0,applyProof⟩,ih ⟨_,⟨0,applyProof⟩,post⟩⟩
    | pair | con => cases n <;> cases ap

theorem weakest {P} (client : Client a P ws R) (valid : P f) :
    demand a ws R f := demand_iff.mpr (client.progress valid)

/-- Once comparison holds, the weakest *source* obligation is also
necessary and sufficient for the combined observation. -/
theorem Covered.exactDemand {w r} (c : Covered w a) (member : r ∈ entries w a)
    {xs : List Expr} {A p} (sig : signature w r = some A)
    (args : Suits w.env.kernel.fams.sig (marksOf (pieces w a)) a ws
      (xs.map (placed w.env.kernel)) A)
    (start : Meaning.Runs a r.home [] (.name p r.name []) f) :
    let d := w.env.kernel
    let t := xs.foldl Expr.app (.global r.target)
    demand a ws R f ↔ ∃ B o, source a r.home r.name p ws o ∧ R o ∧
      (∀ K, At d.fams.sig (marksOf (pieces w a)) a K o (placed d t) B) ∧
      ∀ ty, Ev (placed d ty) B → d.accepts t ty = true →
        Machine.Runs (fun i => Machine.loadAt d.families i d.module.items (d.entry t))
          (Realizes d (marksOf (pieces w a)) a (placed d ty) o (placed d t)) := by
  constructor
  · intro live
    exact c.totalCalls member start live A sig ws xs R demanded args
  · rintro ⟨_,o,⟨g,n,l,ev,ap⟩,post,_⟩
    cases Meaning.Runs.unique start ⟨n,ev⟩
    exact demand_iff.mpr ⟨o,⟨l,ap⟩,post⟩
end Yuta.Computation.Original
