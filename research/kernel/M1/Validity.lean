import Yuta.Kernel.M1.Validity
import research.kernel.UK3.Normalization

namespace M1.Total
open UK2 UK3

inductive Definitions (base : Env) : List Entry → Prop where
  | empty : Definitions base []
  | define {es : List Entry} {e : Entry} {body : Expr} :
      Definitions base es → Delta.Fresh es e.name → e.source = .definition body →
      TypeOf {base with globals := es} [] e.binding.ty →
      Judges {base with globals := es} [] body e.binding.ty →
      SharingEvidence base.data e.binding →
      (∃ u, Spends {base with globals := es} [] body u ∧ CapturesOnlyReusable es u) →
      Definitions base (e::es)

structure ValidEnv (d : Env) : Prop where
  scope : LocalDeclarations d
  families : Registered d.families
  registry : Registry d.families d.data
  globals : Definitions {d with globals := []} d.globals

theorem emptyValid : ValidEnv {} := ⟨by simp [LocalDeclarations],trivial,.empty,.empty⟩

end M1.Total
