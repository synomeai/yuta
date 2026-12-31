import research.Closure.Order
import research.TypeProjection

open Yuta.Closure in
run_cmd do
  Yuta.Foundation.audit [``Holds]
    [``Layer.ty_forward, ``Layer.use_redex, ``Layer.step_fire, ``Connect.family, ``Layer.ok_term]
    [``Yuta.Metatheory.Red, ``Yuta.Metatheory.Star, ``Yuta.Metatheory.Par, ``Yuta.Metatheory.Join,
     ``Yuta.Typing.Derivation, ``Yuta.Typing.Types, ``Yuta.Typing.Insts, ``Yuta.Typing.Arms,
     ``Yuta.Admission.Admit, ``Yuta.Admission.Branches, ``Yuta.Admission.Hands, ``Yuta.Admission.Copyable,
     ``Yuta.Admission.TermOK, ``Yuta.Admission.Built, ``Yuta.Admission.ItemOK,`Yuta.Term.infer,`Yuta.Term.compute]
    [``Yuta.Admission.TermOK.typed]

namespace Yuta.Closure

theorem finiteExact (f : Fact) : original f ↔ ∃ n, stage n f :=
  exactAll ▸ (show Holds f ↔ ∃ n, stage n f from founded)

theorem kernelStep (x y : Yuta.Term.Expr) : Holds (.step x y) ↔ Yuta.Metatheory.Red x y := by
  rw [exactAll]
  change Foundation.Step x y ↔ _
  rw [Foundation.step_eq]

#print axioms positive
#print axioms unfoldLaw
#print axioms exactAll
#print axioms minimalModel
#print axioms finiteExact
#print axioms acceptance
#print axioms kernelStep
#print axioms transport
#print axioms convert
#print axioms redundant
#print axioms twoModels
#print axioms badTerm
#print axioms arbitrary
#print axioms armSplice
#print axioms natural
#print axioms Cut.extension
#print axioms Cut.forced
#print axioms Cut.enters
#print axioms Cut.visible
#print axioms Separation.formed
#print axioms Separation.sameStep
#print axioms Separation.difference
#print axioms Separation.noBill
#print axioms Order.legal
#print axioms Order.commutes
#print axioms Order.orderMatters
end Yuta.Closure
