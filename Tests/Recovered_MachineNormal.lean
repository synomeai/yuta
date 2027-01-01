import Yuta.Surface_Witness

/-! The old NoLimit fragment required a separate coverage condition on
    parameters. Here strong normalization follows from admission alone.
    The bound can depend on the term. -/
namespace Surface.Kernel
open Yuta.Term Yuta.Metatheory

theorem eventualAnswer (d : Kernel) {t ty} (ok : d.accepts t ty = true) :
    ∃ n r, (∀ m ≥ n, computeAt m (d.module.scope.at_ (d.entry t)) = .ok r) ∧
      (∀ v, d.answer t = .ok v → v = r) ∧
      _root_.Yuta.Typing.Types d.fams.sig d.module.scope.ctx r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Yuta.Typing.Spends (_root_.Yuta.Typing.flat d.fams.sig) d.module.scope.ctx r u ∧
        _root_.Yuta.Typing.Budget (_root_.Yuta.Typing.frame d.fams.sig d.module.scope.ctx) u := by
  obtain ⟨_, q⟩ := d.acceptedTerm ok
  have sn := _root_.Yuta.Typing.rawSN d.log.tabled.table.2.ready d.module.known.formed q.typed
  obtain ⟨n,r,stable⟩ := Compute.ends sn
  have e := stable n (Nat.le_refl _)
  refine ⟨n,r,stable,fun _ h => Compute.agrees h e,?_⟩
  have path := (Compute.correct e).1
  rw [d.module.eq] at q path ⊢
  obtain ⟨j,_,budget⟩ := d.module.built.safe d.log.tabled.table.2 q path
  exact ⟨j,budget⟩

#print axioms eventualAnswer
end Surface.Kernel
