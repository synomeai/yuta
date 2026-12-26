import Yuta.Kernel.UK3.Spine
import Yuta.Kernel.UK3.Meaning
namespace UK3
open UK2 Expr
variable {d : Env} {g : Ctx} {key : String} {p : Routes} {m : Expr} {bs : List Expr}

def RowScopes (d : Env) := ∀ key f, family d key = .ok f →
  ∀ row ∈ f.rows, LocalFields key 0 row.fields ∧ rowClosed row = true

theorem selected {cs : Cases} (ok : Methods d g key m cs) {row j bits arm}
    (mem : ((row,j),bits,arm) ∈ cs) :
    ∃ s, branchScope key row bits m = .ok s ∧ Judges d g arm (s.expected key j row m) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    cases ok with
    | branch scope term rest =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact ⟨_,scope,term⟩
      · exact ih rest tail

theorem zipAt {α β : Type} {xs : List α} {ys : List β} {x y} {i : Nat}
    (a : xs[i]? = some x) (b : ys[i]? = some y) : (xs.zip ys)[i]? = some (x,y) := by
  induction xs generalizing i ys with
  | nil => simp at a
  | cons _ _ ih =>
    cases ys with
    | nil => simp at b
    | cons _ _ =>
      cases i with
      | zero => simp_all
      | succ i => exact ih (by simpa using a) (by simpa using b)

end UK3
