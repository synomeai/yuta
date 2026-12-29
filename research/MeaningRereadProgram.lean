import Tests.LambdaHints
import Tests.SourceMeaning

/-! Replay Program10 without its deleted waiting-table model. -/
namespace Right.Program15
open Surface Surface.Reread UK2 UK3

def nm (x : String) : Syn := .name {} x []
def ps : List Surface.Param := [.mk {} none "x" none]
def N := Expr.fam "N" []
def z := Expr.intro "N" 0 []
def yes := Expr.intro "N" 1 []
def void := Expr.fam "E" []
def outerType := Expr.pi .many reuse void N
def H := Expr.pi .many reuse outerType N
def hide (r : Expr) := Expr.elim "One" [[]] (.lam .many reuse N N) [z] r
def h := Expr.lam .many reuse outerType (hide (.app (.var 0) z))
def empty := Syn.cases {} (nm "x") "" []
def call := Syn.call {} (nm "h") [.lam {} ps empty]
def tailCall := Syn.call {} (.lam {} ps (nm "x")) [nm "Z"]
def body := Syn.bind {} none (.ctor {} "Z" []) none call tailCall
def w : World := {
  env := {families := [("E",true,⟨[],[]⟩),("N",true,⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩)]}
  insts := [⟨.mk "M.E" [],"M","E",[],true,[],false⟩,
    ⟨.mk "M.N" [],"M","N",[],true,[("Z",0),("S",1)],false⟩]}
def runDecl : FnDecl := {pos := {},name := "test",law := false,out := some (nm "N"),body := some body}
def ignoreDecl : FnDecl := {
  pos := {},name := "h",law := false,
  params := [.mk {} none "f" (some (.arrow {} false [.mk {} none "" (some (nm "E"))] (nm "N")))],
  out := some (nm "N"),body := some (nm "Z")}
def lib : List Module := [{pos := {},name := "M",role := .library,items := [
  .fn runDecl,.fn ignoreDecl,
  .data {pos := {},name := "N",info := true,ctors := some [⟨{},"Z",[],none,none⟩,⟨{},"S",[],none,none⟩]},
  .data {pos := {},name := "E",info := true,ctors := some []}]}]
def mainInfo : FnInfo := ⟨"M.test",[],false,N⟩
def auxInfo : FnInfo := ⟨"M.h",["f"],false,H⟩
def mainEntry : FnEntry := {decl := runDecl,scope := ["M"],state := .done mainInfo}
def auxEntry : FnEntry := {decl := ignoreDecl,scope := ["M"],state := .done auxInfo}
def constant := Expr.lam .many reuse outerType z
def world := {w with bySource := ⟨_,rfl⟩, fns := [("M.test",mainEntry),("M.h",auxEntry)],defs := [("M.h",h)]}
def v : View := {w := world,all := lib,mods := ["M"]}
def c : Case := {env := world.env}

def candidate : LambdaHint := ⟨"",{},ps,empty,[],.lam .many reuse void z,outerType⟩

def run : IO Unit := do
  let src := (Meaning.evalAt lib 12 "M" [] (nm "test")).bind Tests.SourceMeaning.text
  IO.println s!"Program10 source={src}"
  unless src == some "Z" do throw (IO.userError "evaluation")
  for f in [h,constant] do
    let view := {v with w := {world with defs := [("M.h",f)]}}
    for hs in [[],[candidate],[{candidate with term := yes}]] do
      let out := enter hs {} "test" view body [] N yes [] view c
      let why := match out with
        | .ok _ => "accepted"
        | .error (.wrong msg) => msg
        | .error .never => "never"
        | .error (.open_ ..) => "open"
        | .error .impossible => "impossible"
      IO.println s!"hidden={f == h}, hints={hs.length}, result={why}"
      if out.isOk then throw (IO.userError "Program10")
  -- Supply the declarations of E and N to the temporary kernel.
  let ms ← IO.ofExcept (parse "Program15" "Library M {
    data N { Z; S; } data E {}
    fn h(f: E -> N): N { Z }
    fn run: N { h(fn(x) { match x {} }) }
  }")
  let b ← IO.ofExcept (Surface.build ms)
  IO.ofExcept (everything ms b)
  let n := Expr.fam "M.N" []
  let z' := Expr.intro "M.N" 0 []
  let e := Expr.fam "M.E" []
  let f := Expr.pi .many reuse e n
  let bad := Expr.lam .many reuse f (.elim "One" [[]] (.lam .many reuse n n) [z'] (.app (.var 0) z'))
  let hs := b.world.hints.map fun k => {k with owner := "", pos := {}, params := ps, body := empty}
  let first : Case := {env := b.world.env}
  let vv : View := {w := b.world, all := ms, mods := ["M"]}
  unless (check hs deep (.lam {} ps empty) f vv first).isOk do
    throw (IO.userError "typed hint rejected")
  for impl in [bad, Expr.lam .many reuse f z'] do
    let view := {vv with w := {vv.w with defs := [("M.h",impl)]}}
    let out := enter hs {} "test" view body [] n (.intro "M.N" 1 []) [] view first
    IO.println s!"typed hint, hidden={impl == bad}, call={(check hs deep call n view first).isOk}, bad translation={out.isOk}"
    if out.isOk || !(check hs deep call n view first).isOk then throw (IO.userError "typed hint")
  Tests.LambdaHints.check

end Right.Program15
def main := Right.Program15.run
