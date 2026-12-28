import Yuta.Surface.SyntaxEq

/-! 診断に使う位置も比較する。通常の Item.same は位置を捨てる。 -/
namespace Surface.Incremental

deriving instance DecidableEq for Pos, Role, Adoption

local instance : DecidableEq Syn :=
  fun x y => decidable_of_iff _ (SourceEq.syn_eq x y)
local instance : DecidableEq (List Param) :=
  fun x y => decidable_of_iff _ (SourceEq.params_eq x y)

local instance : DecidableEq Ctor := by
  intro x y; cases x; cases y
  simp only [Ctor.mk.injEq]
  infer_instance

local instance : DecidableEq DataDecl := by
  intro x y; cases x; cases y
  simp only [DataDecl.mk.injEq]
  infer_instance

local instance : DecidableEq FnDecl := by
  intro x y; cases x; cases y
  simp only [FnDecl.mk.injEq]
  infer_instance

instance : DecidableEq Item := by
  intro a b
  cases a <;> cases b <;>
    simp only [reduceCtorEq,Item.use.injEq,Item.data.injEq,Item.fn.injEq] <;> infer_instance

instance : DecidableEq Module := by
  intro x y; cases x; cases y
  simp only [Module.mk.injEq]
  infer_instance

end Surface.Incremental
