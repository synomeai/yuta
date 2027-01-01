import Yuta.Kernel_Header
import Yuta.Kernel_EnvironmentValidityPreservation
namespace Yuta.Decision.Total
open Yuta.Typing (MayShare TypesWith Listed Normal)
open Yuta.Typing.Ordered (asSig)
open Yuta.Term Yuta.Metatheory

variable {d : Env} {g : Ctx} {k : String} {f : Family}

-- Stored fields must justify sharing in the old data registry. Only a
-- direct child of a transparent family gets the recursive permission.
-- State permissions separately so the equivalence with Yuta.Metatheory.RowTyped
-- does not assume the temporary signature or the syntactic freshness test
-- for any of the typing premises.
def Permission (d : Env) (k : String) (b : Bool) (g : Ctx) : Field → Prop
  | .stored a => MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g a ∧
      (b = true → a.mode ≠ .index → ∃ n, Normal (TypesWith Listed (asSig d)) g a.ty n ∧ Shareable d.data n)
  | .child m ix => b = true ∨ MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g ⟨m,.fam k ix⟩

def FieldOK (d : Env) (k : String) (b : Bool) (g : Ctx) (a : Field) :=
  (match a with
   | .stored x => avoids k x.ty = true
   | .child _ ix => earlier k ix = true) ∧ Permission d k b g a

theorem familyStep (v : Foundation d) (no : d.globals = [])
    (fresh : d.families.lookup k = none) (b : Bool)
    (sc : familyScoped k f = true) (i : IndexTyped d [] f.indices)
    (rs : ∀ r ∈ f.rows, RowTyped d k f r.result [] r.fields) :
    Foundation (pushFamily d k b f) := by
  apply ofRegistry (d := pushFamily d k b f) no
  · cases d
    cases no
    exact ⟨v.reg,fresh,i,rs⟩
  · simpa [Env.scoped,pushFamily,sc] using v.scopeOK

theorem headerSafe (v : Foundation d) (no : d.globals = [])
    (fresh : d.families.lookup k = none)
    (sc : familyScoped k f = true) (i : IndexTyped d [] f.indices) :
    Foundation (header d k f) := by
  apply familyStep (f := ⟨f.indices,[]⟩) v no fresh false _ i (by simp)
  simp only [familyScoped,Bool.and_eq_true] at sc ⊢
  exact ⟨sc.1,rfl⟩

end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
variable {d : Env} {g : Ctx} {k : String} {f : Family}

theorem headerIncludes (fresh : d.families.lookup k = none) : Includes d (header d k f) := by
  refine ⟨?_,fun _ h => h⟩
  intro l a h
  have ne := beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp (distinctKey fresh h)))
  simpa [family,header,pushFamily,List.lookup_cons,ne] using h

end Yuta.Decision.Total
