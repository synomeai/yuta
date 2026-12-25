import YutaCheck.Kernel
import Tests.Checker

-- No YutaLink import. A kernel client need not have a registry or providers.
namespace Tests.KernelAPI
open YutaCore YutaUsage ModuleBoundary YutaCore.UsageTests

def expectError {α : Type} (r : YutaKernel.Result α) (e : YutaCheck.Issue) :=
  match r with
  | .ok _ => false
  | .error actual => actual == e

#guard (YutaKernel.checkContext 2 env).isOk
#guard (YutaKernel.checkRequirement 2 ⟨env,.univ 0⟩).isOk
#guard (YutaKernel.check 2 ⟨env,.univ 0⟩ applied).isOk
#guard expectError (YutaKernel.checkContext 2 YutaCore.Tests.badCtx) (.rejected .universe)
#guard expectError (YutaKernel.checkRequirement 2 ⟨.nil,YutaCheck.Tests.badIndex⟩)
  (.rejected .sharing)
#guard (YutaKernel.infer 2 (one lin) duplicate).isOk
#guard expectError (YutaKernel.check 2 ⟨one lin,two⟩ duplicate) (.rejected .budget)
#guard expectError (YutaKernel.check 2 ⟨one gone,erasedPair⟩ twice) (.rejected .budget)
#guard expectError (YutaKernel.check 0 ⟨YutaCheck.Tests.withAlias,YutaCheck.Tests.onceTy⟩
  YutaCheck.Tests.useAlias) .unknown
#guard (YutaKernel.check 1 ⟨YutaCheck.Tests.withAlias,YutaCheck.Tests.onceTy⟩
  YutaCheck.Tests.useAlias).isOk
#guard expectError (YutaKernel.convert 2 (.univ 0 : Term 0) (.univ 1)) (.rejected .mismatch)

#guard (do
    let h ← YutaKernel.checkContext 2 env
    let i := YutaKernel.scope env h
    let _ ← YutaKernel.checkSubstitution 2 i i Term.var
    pure true : YutaKernel.Result Bool).isOk

def addLinear (i : Interface) : Interface where
  n := i.n+1
  ctx := .bind i.ctx (.pass .linear) (.univ 1)
  formed := .bind i.formed ⟨2,_,.univ,_,.refl,.refl⟩
  valid := .bind i.valid trivial (by intro h; cases h)

def single := addLinear ModuleBoundary.empty
def double := addLinear single

#guard (YutaKernel.checkSubstitution 8 double double Term.var).isOk
#guard expectError (YutaKernel.checkSubstitution 8 single double
  (fun _ => .var (0 : Fin 1))) (.rejected .budget)
#guard expectError (YutaKernel.checkSubstitution 8 single ModuleBoundary.empty
  (fun i => Fin.elim0 i)) (.rejected .budget)

-- T : U2, erased proof : T. Slot 0 is the newest, so its expected type
-- must be specialized with the image of slot 1.
def dependent : Interface where
  n := 2
  ctx := .bind (.bind .nil .index (.univ 2)) (.pass .erased) (.var 0)
  formed := .bind (.bind .nil ⟨3,_,.univ,_,.refl,.refl⟩) ⟨2,_,.var 0,_,.refl,.refl⟩
  valid := .bind (.bind .nil trivial trivial) trivial (by intro h; cases h)
def candidate (k : Nat) : Sub dependent.n 0 :=
  fun i => if i.val == 0 then .univ k else .univ 1
#guard (YutaKernel.checkSubstitution 8 ModuleBoundary.empty dependent (candidate 0)).isOk
#guard expectError (YutaKernel.checkSubstitution 8 ModuleBoundary.empty dependent
  (candidate 1)) (.rejected .mismatch)

example {I O : Interface} {t a : Term O.n} (f : Component I O)
    (s : Requirement.Solution ⟨O.ctx,a⟩ t) :
    Accepted I.ctx (sub f.term t) (sub f.term a) (s.val.replace f.plan) :=
  (Requirement.fill f (a := a) s).property

example {I O P : Interface} (r : Condition P) (f : Component I O) (g : Component O P) :
    (r.pull g).pull f = r.pull (chain f g) := Condition.pull_chain r f g
end Tests.KernelAPI
