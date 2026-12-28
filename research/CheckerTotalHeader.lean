import Yuta.Kernel.M1.Header
import research.CheckerTotalFoundation
namespace M1.Total
open UK2 UK3

variable {d : Env} {g : Ctx} {k : String} {f : Family}

theorem familyStep (v : Foundation d) (no : d.globals = [])
    (fresh : d.families.lookup k = none) (b : Bool)
    (sc : familyScoped k f = true) (i : IndexTyped d [] f.indices)
    (rs : ∀ r ∈ f.rows, RowTyped d k f r.result [] r.fields) :
    Foundation (pushFamily d k b f) := by
  apply ofRegistry (d := pushFamily d k b f) no
  · exact ⟨v.reg,fresh,d,rfl,no,i,rs⟩
  · simpa [Env.scoped,pushFamily,sc] using v.scopeOK

theorem headerSafe (v : Foundation d) (no : d.globals = [])
    (fresh : d.families.lookup k = none)
    (sc : familyScoped k f = true) (i : IndexTyped d [] f.indices) :
    Foundation (header d k f) := by
  apply familyStep (f := ⟨f.indices,[]⟩) v no fresh false _ i (by simp)
  simp only [familyScoped,Bool.and_eq_true] at sc ⊢
  exact ⟨sc.1,rfl⟩

end M1.Total

namespace M1.Total
open UK2 UK3
variable {d : Env} {g : Ctx} {k : String} {f : Family}

theorem headerIncludes (fresh : d.families.lookup k = none) : Includes d (header d k f) := by
  refine ⟨?_,fun _ h => h⟩
  intro l a h
  have ne := beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp (distinctKey fresh h)))
  simpa [family,header,pushFamily,List.lookup_cons,ne] using h

end M1.Total
