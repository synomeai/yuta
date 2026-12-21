import K92
namespace Yuta.K94.Erasure
open K92 K92.Examples
-- In Nat's successor branch v0 is the child. In Bool's true branch it
-- is the outer slot. Both have the same runtime instruction before closing.
def term := T.elim 0 false (.v 0) B [bit false,.v 0]
def before (decl : Decl) (mode : Mixed.Mode) : Result IR := do
  let e ← extendEnv [] 32 decl
  let g : Context := [⟨mode,B,false⟩]
  let info ← judge e 32 g term
  equal e 32 info.ty B
  let _ ← discharge g info.uses 1
  return info.ir

def after (decl : Decl) : Result IR := do
  let e ← extendEnv [] 32 decl
  let z ← judge e 32 [] (bit false)
  equal e 32 z.ty B
  let info ← judge e 32 [] (plug e [bit false] term)
  equal e 32 info.ty B
  return info.ir

def input := IR.cases false (.v 0) [(0,.tag 0 []),(0,.v 0)]
def arg := IR.tag 0 []
def one := IR.cases false arg [(0,arg),(0,.v 0)]
def two := IR.cases false arg [(0,arg),(0,arg)]

-- Both situations can arise in checked code (see Tests.K94). The missing
-- bit is exactly whether this occurrence denotes a binder or a free variable.
def closeBranch (children : Nat) :=
  if 0 < children then IR.v 0 else arg
def expected (children : Nat) := IR.cases false arg [(0,arg),(0,closeBranch children)]

-- This is about literal IR equality, not observational equivalence.
theorem noBarePlug (p : IR → IR → IR) :
    ¬ (p input arg = expected 1 ∧ p input arg = expected 0) := by
  rintro ⟨h,g⟩
  cases h.symm.trans g
end Yuta.K94.Erasure

namespace Yuta.K94.Erasure
open K92 K92.Examples

-- Exact result on source syntax. Both branches see the same raw variable.
theorem closeAtSource :
    plug [number] [bit false] term = .elim 0 false (bit false) B [(bit false),.v 0] ∧
    plug [flag] [bit false] term = .elim 0 false (bit false) B [(bit false),(bit false)] := by
  simp [plug,substT,term,walk,bit,B,number,flag,slots,liftT]
end Yuta.K94.Erasure
