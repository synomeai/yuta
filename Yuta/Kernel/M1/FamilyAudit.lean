import Yuta.Kernel.M1.Header

namespace M1.Total
open UK2 UK3
open Real

variable {d : Env} {k : String} {f : Family} {g : Ctx}

-- Stored fields must justify sharing in the old data registry. Only a
-- direct child of a transparent family gets the recursive permission.
-- State permissions separately so the equivalence with UK3.RowTyped
-- does not assume the temporary signature or the syntactic freshness test
-- for any of the typing premises.
def Permission (d : Env) (k : String) (b : Bool) (g : Ctx) : Field → Prop
  | .stored a => MayShare d g a ∧
      (b = true → a.mode ≠ .index → ∃ n, Normal d g a.ty n ∧ Shareable d.data n)
  | .child m ix => b = true ∨ MayShare d g ⟨m,.fam k ix⟩

def FieldOK (d : Env) (k : String) (b : Bool) (g : Ctx) (a : Field) :=
  (match a with
   | .stored x => avoids k x.ty = true
   | .child _ ix => earlier k ix = true) ∧ Permission d k b g a

def allR {α : Type} {P : α → Prop} (test : ∀ a, Decidable (P a)) :
    (xs : List α) → Decidable (∀ a ∈ xs, P a)
  | [] => .isTrue (by simp)
  | a::xs => by
    rw [List.forall_mem_cons]
    exact both (test a) fun _ => allR test xs

end M1.Total

namespace M1.Total
open UK2 UK3
variable {d : Env} {k : String} {f : Family} {g : Ctx}

end M1.Total
