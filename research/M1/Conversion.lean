import research.M1.Normalize

namespace M1.Total
open UK2 UK3 UK3.Compute

theorem reaches {t} (s : SN t) : Star t (nf t s) ∧ settled (nf t s) = true := by
  obtain ⟨_,p⟩ := computed s
  exact correct p

def same (a b : Expr) (x : SN a) (y : SN b) : Bool := nf a x == nf b y

theorem exactJoin {a b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Join a b := by
  obtain ⟨p,u⟩ := reaches x
  obtain ⟨q,v⟩ := reaches y
  rw [same,beq_iff_eq]
  constructor
  · intro e
    exact ⟨_,p,e.symm ▸ q⟩
  · intro j
    exact unique (p.join.symm.trans (j.trans q.join)) u v

theorem exactConversion {a b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Converts a b :=
  ⟨fun e => .joined ((exactJoin x y).mp e),fun h => (exactJoin x y).mpr h.meaning⟩

theorem typedSN {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) : SN (expanded d t) :=
  strongNormalization ok (w.expand ok) (Delta.auditedExpansion ok j)

def expandedNF {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) := nf (expanded d t) (typedSN ok w j)

theorem expandedNormal {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) : normal (expandedNF ok w j) = true := by
  obtain ⟨_,_,p⟩ := (typedSN ok w j).halts
  rw [expandedNF,agrees _ p]
  have sc : Env.scoped {d with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  exact completeForm p (Delta.noGlobals (multiType sc (Delta.auditedExpansion ok j) (normStar p)) rfl)

#print axioms exactConversion
#print axioms expandedNormal
end M1.Total
