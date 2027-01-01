import Yuta.Kernel_SchemaEnumeration
import Yuta.Kernel_EnvironmentInference

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Decision.Total.Tests
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory

def bit := fam "Bit" []
def z := intro "Bit" 0 []
def o := intro "Bit" 1 []
def bits : Family := ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
def env : Env := ⟨[("Bit",true,bits)],[⟨"zero",⟨.reuse,bit⟩,.definition z⟩],["Bit"]⟩

set_option maxRecDepth 4096
theorem formed : Schema env := by
  apply flatSchema
  · intro k f e
    by_cases eq : k = "Bit"
    · subst k
      have h : bits = f := Except.ok.inj e
      subst f
      simp [bits]
    · have ne : (k == "Bit") = false := by simp [eq]
      simp [family,env,List.lookup,ne,throw,throwThe] at e
  · intro g e mem
    simp [env] at mem
    subst e
    exact ⟨0,.fam (Yuta.Typing.Ordered.found (f := bits) rfl) .nil⟩

-- A conversion target can introduce a discarded non-normalizing redex.
def fake := app (lam .many .index (.univ 0) (.univ 1)) Discarded.omega

theorem unformedTarget : TypesWith Listed (asSig {}) [] (.univ 0) fake ∧ ¬ SN fake := by
  constructor
  · have p : Red fake (.univ 1) := by
      have e := Red.beta (k := .many) (b := .index) (a := .univ 0)
        (t := .univ 1) (x := Discarded.omega)
      simpa [fake,Yuta.Term.subst,mapVars] using e
    exact (Yuta.Typing.Derivation.univ (conversion := true) (resolve := Yuta.Typing.Listed)).conv p.par.join.symm
  · intro h
    obtain ⟨n,u,e⟩ := (SN.child h .appR).halts
    rw [Discarded.spins] at e; contradiction

theorem targetRequired : TypesWith Listed (asSig {}) [] (.univ 0) fake ∧ closed (.univ 0) fake = false := by
  refine ⟨unformedTarget.1, Bool.eq_false_iff.mpr ?_⟩
  intro h
  exact unformedTarget.2 (Yuta.Typing.typeSN ((Basis.legacy emptyOK).ready emptySchema) .nil ((closedComplete _ _).mp h).1)

-- Sharing is a separate permission. A variable type grants no evidence of reuse.
def opaqueReuse := pi .many .index (.univ 0) (pi .many .reuse (.var 0) (.univ 0))
theorem reuseJudgment :
    TypeOf {} [] (.univ 1) ∧ TypesWith Listed (asSig {}) [] opaqueReuse (.univ 1) ∧
    Spends {} [] opaqueReuse Yuta.Metatheory.zero ∧ InBudget [] Yuta.Metatheory.zero := by
  refine ⟨⟨_,.univ⟩,?_,.pi,fun i => Fin.elim0 i⟩
  · have j : TypesWith Listed (asSig {}) [Binder.index (.univ 0)] (.var 0) (.univ 0) := by
      simpa [lift,mapVars,Binder.index] using
        (Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig {}) (g := [Binder.index (.univ 0)]) (i := 0) (b := Binder.index (.univ 0)) rfl)
    exact .pi .univ (.pi j .univ)

def tower : Nat → Expr
  | 0 => .univ 1
  | n+1 => .app (.lam .many .index (.univ 2) (.var 0)) (tower n)

def deep : Nat → Expr
  | 0 => .univ 0
  | n+1 => .pi .many .index (.univ 0) (deep n)

def runTests (audit : env.audit true = .ok ()) : E Unit := do
  let checkBit := Yuta.Decision.Total.check (Basis.legacy audit) formed .nil
  let .error why := Request.check ⟨[],.univ 1⟩ {} opaqueReuse | throw "expected reuse failure"
  unless why.startsWith "sharing requires evidence" do throw why
  unless verify (Basis.legacy audit) formed [Binder.index bit] (.var 0) bit do throw "open term"
  if verify (Basis.legacy audit) formed [Binder.index (.var 0)] bit (.univ 0) then throw "invalid context"
  let ty := sigma lin .index bit bit
  let pair := pack ty z o
  let mot := lam .many .index bit bit
  let casesOk := Expr.elim "Bit" [[],[]] mot [o,z] z
  let globalZero := Expr.global "zero"
  let trials : List (Expr × Expr × Bool) :=
    [(.univ 0,.univ 1,true),(.univ 0,.univ 0,false),(.var 0,bit,false),
     -- The second premise sees the new variable. A term of Bit cannot be a domain.
     (.pi .many .index (.univ 0) (.var 0),.univ 1,true),
     (.sigma .index .index (.univ 0) (.var 0),.univ 1,true),
     (.lam .many .index (.univ 0) (.var 0),.pi .many .index (.univ 0) (.univ 0),true),
     (.pi .many .index z bit,.univ 0,false),(.sigma .index .index z bit,.univ 0,false),
     (.lam .many .index z o,.pi .many .index bit bit,false),
     (globalZero,bit,true),(.global "absent",bit,false),
     (bit,.univ 0,true),(.fam "Bit" [z],.univ 0,false),
     (z,bit,true),(.intro "Bit" 2 [],bit,false),(.intro "Bit" 0 [z],bit,false),
     (ty,.univ 0,true),(pair,ty,true),(.pack ty z bit,ty,false),
     (.split pair bit (.var 1),bit,true),(.split pair bit bit,bit,false),
     (.app (.lam .many lin bit (.var 0)) z,bit,true),(.app z o,bit,false),
     (casesOk,bit,true),(.elim "Bit" [[],[]] mot [bit,z] z,bit,false),
     (.elim "Bit" [[]] mot [z] z,bit,false),(.elim "Bit" [[true],[]] mot [z,z] z,bit,false),
     (.elim "Bit" [[],[]] mot [z,z] bit,bit,false),
     (Discarded.omega,bit,false),(.univ 0,fake,false)]
  for (t,a,ok) in trials do
    unless checkBit t a == ok do throw s!"unexpected result for {repr t} at {repr a}"
  let .yes _ j _ := Yuta.Decision.Total.infer (Basis.legacy audit) formed .nil casesOk | throw "missing eliminator"
  unless nf casesOk (Yuta.Typing.rawSN ((Basis.legacy audit).ready formed) .nil j) == o do throw "iota"
  let .yes _ p _ := Yuta.Decision.Total.infer (Basis.legacy audit) formed .nil globalZero | throw "missing global"
  unless expandedNF audit .nil p == z && nf globalZero (Yuta.Typing.rawSN ((Basis.legacy audit).ready formed) .nil p) == globalZero do
    throw "raw vs expanded"
  let .yes _ q _ := Yuta.Decision.Total.infer (Basis.legacy audit) formed .nil (.split pair bit (.var 1)) | throw "split"
  unless nf _ (Yuta.Typing.rawSN ((Basis.legacy audit).ready formed) .nil q) == z do throw "pair reduction"
  unless closed opaqueReuse (.univ 1) do throw "type layer"
  let a := tower 128
  let .error _ := Yuta.Term.computeAt 96 a | throw "computeAt 96 reached the result"
  Yuta.Term.same a (.univ 1)
  unless closed (.univ 0) a do throw "conversion beyond 96"
  let t := deep 540
  let .error why := Yuta.Term.infer {} 512 true [] t | throw "infer 512 reached the result"
  unless why == checkingExhausted && closed t (.univ 1) do throw "inference beyond 512"
  Yuta.Term.Request.check ⟨[],.univ 1⟩ {} t

#eval show IO Unit from do
  match h : env.audit true with
  | .ok () => IO.ofExcept (runTests h)
  | .error m => throw (IO.userError m)
  IO.println "M1-N1: 30 judgments, beta/iota/split, globals, terms past the old budgets passed"
#print axioms reuseJudgment
#print axioms targetRequired
end Yuta.Decision.Total.Tests
