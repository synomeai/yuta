import K98
namespace Yuta.K98.Tests
open K7 Mixed

def fnTy : Term n := .pi .many .linear (.univ 0) (.univ 0)
def ident : Term n := .lam .many .linear (.univ 0) (.var 0)
def bothLive : PairGoal 2 := ⟨.linear,.linear,fnTy,fnTy⟩
def two := Ctx.bind (.bind .nil .linear fnTy) .linear fnTy
def vars : List (Term 2) := [.var 0,.var 1]

-- Rechecking each solution against the entire linear context loses BOTH permutations.
#guard (vars.filter (executable two)).isEmpty
#guard solve two bothLive vars vars == [
  .pack bothLive.ty (.var 0) (.var 1), .pack bothLive.ty (.var 1) (.var 0)]
#guard (solve two bothLive [.var 0] [.var 0]).isEmpty
#guard (solve two bothLive [ident] [.var 1]).isEmpty
#guard (solve two {bothLive with b := .reuse} vars vars).isEmpty

-- A fixed family E and evidence h : E(f), but no evidence for E(g).
def fam := Ctx.bind .nil .ghostReuse (.pi .many .ghostReuse fnTy (.univ 0))
def ops := Ctx.bind (.bind fam .reuse fnTy) .reuse fnTy
def evidence := Ctx.bind ops .erased (.app (.var 2) (.var 1))
def dep : PairGoal 4 := ⟨.linear,.erased,fnTy,.app (.var 4) (.var 0)⟩
def good := Term.pack dep.ty (.var 2) (.var 0)
#guard solve evidence dep [.var 1,.var 2] [.var 0] == [good]
#guard (probe evidence (dep.right (.var 1)) (.var 0)).isNone
example : compile 12 evidence good = some (.pack (some (.var 1)) none) := rfl
#guard (solve evidence dep [.var 2] [ident]).isEmpty

-- Same candidate: valid as an erased type witness, no code as a live field.
def typeField (b : Mode) : PairGoal 0 := ⟨b,.linear,.univ 1,fnTy⟩
def examplePair (b : Mode) := Term.pack (typeField b).ty (.univ 0) ident
#guard (checkWith exactView .nil (examplePair .linear)).isSome
#guard (solve .nil (typeField .linear) [.univ 0] [ident]).isEmpty
#guard solve .nil (typeField .erased) [.univ 0] [ident] == [examplePair .erased]
example : compile 12 .nil (examplePair .erased) =
    some (.pack none (some (.lam (.var 0)))) := rfl

-- A variable has a type even when its runtime slot is absent.
def token := Ctx.bind .nil .erased fnTy
def leak : PairGoal 1 := ⟨.linear,.linear,fnTy,fnTy⟩
#guard (probe token leak.left (.var 0)).isSome
#guard (solve token leak [.var 0] [ident]).isEmpty

-- Exact synthesis is NOT complete for conversion-aware checking.
def betaTy : Term 0 := .app (.lam .many .linear (.univ 1) (.var 0)) fnTy
def viaBeta : PairGoal 0 := ⟨.linear,.linear,betaTy,fnTy⟩
#guard (solve .nil viaBeta [ident] [ident]).isEmpty
#guard (compile 12 .nil (.pack viaBeta.ty ident ident)).isSome

-- The live child of an erased parent need not emit at all.
def outer : Term 0 := .sigma .erased .linear (typeField .linear).ty fnTy
example : compile 12 .nil (.pack outer (examplePair .linear) ident) =
    some (.pack none (some (.lam (.var 0)))) := rfl

-- Projection succeeds for both candidates but the same linear slot is consumed twice.
#guard ready (layout two) .linear (.var 0)
#guard (checkWith exactView two (.pack bothLive.ty (.var 0) (.var 0))).isNone

end Yuta.K98.Tests
