import Yuta.Kernel.Parameters.Canonical
import research.kernel.Parameters.Unfold

/-! The normal form of a closed term. It is a value of its type, or it waits
for a constant without a body. Without such constants every closed term reaches
a value, and a family without constructors has no closed term. -/
namespace Param
open UK2 UK3 Expr
open UK3.Compute (settled headSettled)
open M1.Total (reaches)

variable {d : Sig} {g : Ctx} {t a : Expr}

/-- The same for what the checker accepts, with bodies in the column. -/
theorem Built.consistent {c : Column} (h : Built c) (full : ∀ s ∈ c.slots, s.body.isSome = true) {key f xs t}
    (found : c.sig.find key = some f) (none : f.shape.rows = []) : ¬ RequestOK c ⟨[],.fam key xs⟩ t := by
  have holes : c.sig.holes = [] := by
    clear found
    induction h with
    | nil => rfl
    | @push c i h ok ih =>
      cases i with
      | data a => exact ih full
      | const s =>
        have rest := ih fun a m => full a (List.mem_cons_of_mem _ m)
        have here := full _ (List.mem_cons_self ..)
        simp only [Column.push,here,ite_true]; exact rest
  rintro ⟨_,_,j,_⟩
  exact h.declared.1.consistent holes found none (by rw [SigMap.act] at j; exact j)

#print axioms Built.consistent
end Param
