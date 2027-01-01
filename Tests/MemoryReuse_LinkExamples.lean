import Yuta.Ownership_MemoryReuse_LinkedOwnership

namespace Yuta.Memory.Link.Examples
open Yuta.Term Yuta.Admission
open Surface (Kernel)
def blank : Kernel := {log := .nil, module := .empty}
def U := Expr.univ 1
def X := Expr.univ 0
def one := blank.push (.const "x" ⟨linear,U⟩ none)
def two := do
  let p ← one
  p.push (.const "y" ⟨linear,U⟩ none)
def pairTy := Expr.sigma linear linear U U
def pair := Expr.pack pairTy (.global "x") (.global "y")
def provider (m : YutaUsage.Grant) := blank.push (.const "z" ⟨m,U⟩ (some X))
def test (m : YutaUsage.Grant) := do
  let d ← provider m
  let client ← two
  let out ← d.link client [some "z",some "z"] id id
  return (out.module.items.all (·.body.isSome),out.accepts pair pairTy)
#guard (one.map (fun p => p.accepts (.global "x") U)) == some true
#guard (two.map (fun p => p.accepts pair pairTy)) == some true
#guard ((provider linear).map (fun p => p.accepts (.global "z") U)) == some true
#guard (test linear) == none
#guard (test reuse) == some (true,false)
def single (m : YutaUsage.Grant) := do
  let d ← provider m
  let client ← one
  let out ← d.link client [some "z"] id id
  return out.module.items.all (·.body.isSome)
#guard (single linear) == none
#guard (single reuse) == some true
def extra := do
  let z ← provider reuse
  let d ← z.push (.const "spare" ⟨linear,U⟩ (some X))
  let client ← one
  let out ← d.link client [some "z"] id id
  return (out.module.items.all (·.body.isSome),out.module.scope.names == [linear,linear,reuse],
    out.entry (.global "x") == Expr.global "x",out.module.scope.at_ (.var 0) == X)

def missing := do
  let client ← one
  let out ← blank.link client [some "unknown"] id id
  return out.module.items.all (·.body.isSome)
#guard (extra) == some (true,true,true,true)
#guard (missing) == some false
def F := Expr.pi .once linear U U
def fn := Expr.lam .once linear U (.var 0)
def higher := do
  let client ← blank.push (.const "f" ⟨linear,F⟩ none)
  let d ← blank.push (.const "impl" ⟨reuse,F⟩ (some fn))
  let out ← d.link client [some "impl"] id id
  let t := Expr.app (.global "f") X
  return (client.accepts t U, out.module.items.all (·.body.isSome),
    out.module.scope.at_ (client.entry t) == Expr.app fn X)
#guard (higher) == some (true,true,true)

def clientTy := Expr.pi .once linear F U
def useFn := Expr.lam .once linear F (.app (.var 0) X)
def callback := do
  let client ← blank.push (.const "apply" ⟨linear,clientTy⟩ none)
  let d ← blank.push (.const "impl" ⟨reuse,clientTy⟩ (some useFn))
  let out ← d.link client [some "impl"] id id
  let t := Expr.app (.global "apply") fn
  return (client.accepts t U, out.module.items.all (·.body.isSome),
    out.module.scope.at_ (client.entry t) == Expr.app useFn fn)
#guard callback == some (true,true,true)

def program := (Frag.call (.fn linear (.call (.var 0) [.imm])) [.fn linear (.var 0)]).program

theorem callbackRun :
    Compiles blank.fams.sig (.app useFn fn) program ∧
    run 30 (init program) = .done [none,none] .unit := by
  have f : _root_.Yuta.Typing.Types blank.fams.sig [⟨linear,F⟩] (.var 0) F := by
    simpa [lift,F,U,mapVars] using (_root_.Yuta.Typing.Derivation.var (conversion := true) (d := blank.fams.sig)
      (g := [⟨linear,F⟩]) (i := 0) (b := ⟨linear,F⟩) rfl)
  have ty : _root_.Yuta.Typing.Types blank.fams.sig [] useFn clientTy := by
    apply _root_.Yuta.Typing.Derivation.lam (.pi .univ .univ)
    simpa [F,U,Yuta.Term.subst,mapVars] using
      (_root_.Yuta.Typing.Derivation.app (conversion := true) (k := .once) (b := linear) (a := U) (e := U) (x := X) f (.refl _)
        (.cons (by rw [Yuta.Metatheory.runEmpty]; exact .univ) .nil))
  refine ⟨⟨_,.app (ty := clientTy) (k := .once) (b := linear) (a := F) (t := U)
    (by rw [_root_.Yuta.Typing.flatAct]; exact ty) (.refl _)
    (.lam (.app (ty := F) (k := .once) (b := linear) (a := U) (t := U)
      ?_ (.refl _) .var (.keep rfl .univ .nil))) (.keep rfl (.lam .var) .nil),rfl⟩,rfl⟩
  rw [_root_.Yuta.Typing.flatAct,_root_.Yuta.Typing.flatAct]
  exact f
#print axioms callbackRun
end Yuta.Memory.Link.Examples

namespace Yuta.Memory.Link.Examples
open Yuta.Term

/-- A first successful link may be open. A second link can finish it. -/
def staged := do
  let client ← one
  let mid ← blank.link client [none] id id
  let d ← provider reuse
  let out ← d.link mid [some "z"] id id
  return (mid.module.items.all (·.body.isSome),out.module.items.all (·.body.isSome),
    out.module.scope.at_ (client.entry (.global "x")) == X)
#guard staged == some (false,true,true)

/-- Looking up the same spelling again can even give a different type. -/
def shadow := do
  let client ← one
  let z ← provider reuse
  let d ← z.push (.const "x" ⟨reuse,.univ 2⟩ (some U))
  let out ← d.link client [some "z"] id id
  let arg := Expr.global "x"
  return (client.accepts arg U,out.module.items.all (·.body.isSome),
    out.module.scope.at_ (client.entry arg) == X,out.module.scope.at_ (out.entry arg) == U)
#guard shadow == some (true,true,true,true)
end Yuta.Memory.Link.Examples
