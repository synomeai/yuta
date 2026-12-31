import research.TypeProjection

open Yuta.Foundation in
-- Types itself is forbidden, so audit rejects it before projecting it.
run_cmd do
  audit [``Accepts,``Entries]
    [``Schema.Ty.conv,``Schema.Use.redex,``Compute.iota,``Slot.pos18]
    [``Yuta.Metatheory.Red,``Yuta.Metatheory.Star,``Yuta.Metatheory.Par,``Yuta.Metatheory.Join,
     ``Yuta.Typing.Derivation,``Yuta.Typing.Claim,``Yuta.Typing.Types,``Yuta.Typing.Insts,``Yuta.Typing.Arms,
     ``Yuta.Admission.Admit,``Yuta.Admission.Branches,``Yuta.Admission.Hands,``Yuta.Admission.Copyable,
     ``Yuta.Admission.TermOK,``Yuta.Admission.Built,``Yuta.Admission.ItemOK,``Yuta.Term.infer,``Yuta.Term.compute]
    [``Yuta.Typing.Maps]
