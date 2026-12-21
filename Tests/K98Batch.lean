import Tests.K98
import K98.Batch
namespace Yuta.K98.Tests
open K7 Batch

#guard attempt 0 .nil viaBeta [ident] [ident] == .pending
#guard attempt 12 .nil viaBeta [ident] [ident] == .found [.pack viaBeta.ty ident ident]
#guard select 12 evidence dep [.var 1,.var 2,.var 1] [.var 0] == [good]
#guard select 12 evidence dep [.var 2,.var 2] [.var 0] == [good,good]
#guard select 12 two bothLive vars vars == solve two bothLive vars vars
#guard select 12 two bothLive [] vars == []
#guard select 12 .nil (typeField .linear) [.univ 0] [ident] == []
#guard select 12 .nil (typeField .erased) [.univ 0] [ident] == [examplePair .erased]

def three := Ctx.bind two .linear fnTy
def pair3 : PairGoal 3 := ⟨.linear,.linear,fnTy,fnTy⟩
def pool : List (Term 3) := [.var 0,.var 1,.var 2]
def budget3 := mass (Yuta.Mixed.lo ∘ modes three)
def left3 := prepare (view 12) three (.var 0)
def cap3 (ys : List (Term 3)) := limit pair3 (ys.map (prepare (view 12) three))
#guard budget3 == 3 && cap3 pool == 1
#guard !possible three pair3 budget3 (cap3 pool) left3
#guard select 12 three pair3 pool pool == []
-- A single term can spend two slots. Counting holes would lose this solution.
def op : Term 2 := .pi .once .linear fnTy fnTy
def ctx3 := Ctx.bind two .linear op
def arg3 : Term 3 := .app (.var 0) (.var 1)
#guard select 12 ctx3 pair3 [.var 2] [arg3] == [.pack pair3.ty (.var 2) arg3]
-- Sufficient total capacity does not rule out aliasing.
#guard select 12 ctx3 pair3 [.var 1] [arg3] == []
end Yuta.K98.Tests
