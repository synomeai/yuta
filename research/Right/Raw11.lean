import research.Right.Typed11
import Yuta.Kernel.ColumnCheck
import Yuta.Kernel.SigAction

namespace Right.Raw11
open Surface Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Types Column TypeOf)

def col (d : Kernel) : Column := {sig := d.fams.sig}
theorem ready (d : Kernel) : (col d).Ready :=
  ⟨d.log.tabled.table.2.ready,fun _ _ h => (by cases h),fun k _ => by
    change d.fams.sig.hole? k = none
    rw [Yuta.Typing.Sig.hole?,d.log.tabled.none]; rfl⟩

def raw (d : Kernel) (t : Expr) := Yuta.Metatheory.run d.module.scope.sub (d.entry t)

def walks (d : Kernel) (t a : Expr) : Decidable
    (TypeOf d.fams.sig d.module.scope.ctx a ∧ Types d.fams.sig d.module.scope.ctx t a) := by
  let w := d.module.known.formed
  let ok := ready d
  let A := Yuta.Typing.Column.check ok w a
  let T := Yuta.Typing.Column.check ok w t
  have hA : A.out = a := A.eq.trans (SigMap.actId a)
  have hT : T.out = t := T.eq.trans (SigMap.actId t)
  rw [← hA,← hT]
  exact match A.sort ok.sig w with
    | .yes l j => match Yuta.Typing.against ok.sig w ⟨l,j⟩ T.ans with
      | .isTrue h => .isTrue ⟨⟨l,j⟩,h⟩
      | .isFalse h => .isFalse (fun p => h p.2)
    | .no h => .isFalse (fun p => h p.1)

def test (d : Kernel) (t a : Expr) : Bool :=
  @decide _ (walks d (raw d t) (raw d a))

theorem typed {d : Kernel} {t a} (h : test d t a = true) :
    Types d.fams.sig d.module.scope.ctx (raw d t) (raw d a) := by
  letI := walks d (raw d t) (raw d a)
  unfold test at h
  exact (of_decide_eq_true h).2

#print axioms typed
end Right.Raw11
