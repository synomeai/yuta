import research.Right.Program10
import research.Right.Typed11

namespace Right.Reject11
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open _root_.Param (Sig Types)
open Kept3 (s void outerType)
open Waiting3.Example (z N)
open Visit10 (h H)

theorem argument {d : Sig} {g f x t k m a b}
    (j : Types d g (.app f x) t) (p : Types d g f (.pi k m a b)) :
    Types d g x a := by
  generalize e : Expr.app f x = u at j
  induction j using Types.rec (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | conv _ _ ih => exact ih p e
  | app l q i =>
    cases e
    cases i with | cons v =>
      rw [runEmpty,id_eq] at v
      exact .conv v ((Param.typeUnique p l).trans q).pi.2.2.1.symm
  | _ => first | trivial | contradiction

theorem noCall {d : Sig} {g t} (n : d.find "N" = some Kept3.n)
    {f} (j : Types d g f outerType) : ¬ Types d g (.app f z) t := by
  intro bad
  have zn : Types d g z N := .intro (row := ⟨[],[]⟩) n rfl .nil
  have q := Param.typeUnique zn (argument bad j)
  have q : Ev N void := by apply Even.of; simpa [N,void,OneContext.Many.erase] using q
  exact (by decide : "N" ≠ "E") q.ofFam.1

theorem noHidden {d : Sig} {g t} (n : d.find "N" = some Kept3.n) :
    ¬ Types d g h t := by
  intro bad
  obtain ⟨_,⟨_,j,_⟩,_⟩ := bad.origin
  obtain ⟨_,⟨_,_,body,_,_⟩,_⟩ := j.origin
  apply noCall n _ body
  simpa [outerType,void,N,lift,mapVars] using
    (Param.Types.var (d := d) (g := ⟨reuse,outerType⟩::g) (i := 0) (b := ⟨reuse,outerType⟩) rfl)

theorem visit : ¬ ∀ e ∈ Visit10.v.vars, Types s [] e.2.1 e.2.2 :=
  fun t => noHidden rfl (t ("h",h,H) (.head _))

theorem program : ¬ ∀ e ∈ Program10.world.defs, ∃ a, Types s [] e.2 a := by
  intro t
  obtain ⟨_,bad⟩ := t ("M.h",h) (.head _)
  exact noHidden rfl bad

-- The artificial world has no declared entry for h at all. In addition
-- to this missing name, 'program' above rules out every proposed type.
theorem notAllTyped : ¬ Typed11.AllTyped Program10.world := by
  intro good
  obtain ⟨g,m,_⟩ := good ("M.h",h) (by change _ ∈ [("M.h",h)]; exact .head _)
  cases m

#print axioms notAllTyped
#print axioms argument
#print axioms visit
#print axioms program
end Right.Reject11
