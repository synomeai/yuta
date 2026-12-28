import Yuta.Kernel.M1.Conversion
import Yuta.Kernel.M1.Normalize
import research.CheckerRuleNormalization

namespace M1.Total
open UK2 UK3 UK3.Compute

theorem typedSN {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) : SN (expanded d t) :=
  strongNormalization ok (w.expand ok) (Delta.auditedExpansion ok j)

def expandedNF {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) := nf (expanded d t) (typedSN ok w j)

theorem expandedNormal {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) : normal false (expandedNF ok w j) = true := by
  obtain ⟨red,p⟩ := reaches (typedSN ok w j)
  have sc : Env.scoped {d with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  exact resolvedNormal p (Delta.noGlobals (multiType sc (Delta.auditedExpansion ok j) red) rfl)

#print axioms expandedNormal
end M1.Total
