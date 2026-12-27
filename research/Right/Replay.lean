import Yuta.Surface.Certify

/-! Replay the two original enter calls, independently of parse and build.
The definitions are copied from Never, Outer and Nested so this file can
run on either reader, including the one where the old proofs fail. -/
namespace Right.Replay
open Surface UK2 Surface.Reread
open _root_.Param (Decl)
def result : Except Stop (Unit × Case) → String
  | .ok _ => "ok"
  | .error (.wrong m) => "wrong " ++ m
  | .error (.never _) => "never"
  | .error (.open_ ..) => "open"
  | .error .impossible => "impossible"
namespace Never
def n : Decl := ⟨"N",0,some [],⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩⟩
def e : Decl := ⟨"E",0,some [],⟨[],[]⟩⟩
def nm (x : String) : Syn := .name {} x []
/-- rewrite match force(fn(x) { match x { Z => Z; S => Z; } }) {}; S -/
def src : Syn :=
  .rewrite {} false (.cases {} (.call {} (nm "force") [
    .lam {} [.mk {} none "x" none] (.cases {} (nm "x") ""
      [(.ctor {} "Z" [],nm "Z"),(.ctor {} "S" [],nm "Z")])]) "" []) (nm "S")
def forceBody : Syn := .call {} (nm "f") [nm "Z"]
def force : FnDecl := {pos := {}, name := "force", law := false, out := some (nm "E"), params := [.mk {} none "f" (some (.arrow {} false [.mk {} none "" (some (nm "N"))] (nm "E")))], body := some forceBody}
def fn : FnDecl := {pos := {}, name := "bad", law := false, out := some (nm "N"), body := some src}
def mods : List Module := [{pos := {}, name := "M", role := .library, items := [
  .fn fn, .fn force,
  .data {pos := {},name := "N",info := true,ctors := some [⟨{},"Z",[],none,none⟩,⟨{},"S",[],none,none⟩]},
  .data {pos := {},name := "E",info := true,ctors := some []}]}]
def info : FnInfo := ⟨"M.bad",[],false,.fam "N" []⟩
def entry : FnEntry := {decl := fn, scope := ["M"], state := .done info}
def arr : Expr := .pi .many reuse (.fam "N" []) (.fam "E" [])
def fi : FnInfo := ⟨"M.force",["f"],false,.pi .many reuse arr (.fam "E" [])⟩
def fe : FnEntry := {decl := force, scope := ["M"], state := .done fi}
def world : World := {
  env := { families := [("E",true,e.shape),("N",true,n.shape)] }
  insts := [⟨.mk "M.N" [],"M","N",[],true,[("Z",0),("S",1)],false⟩,
            ⟨.mk "M.E" [],"M","E",[],true,[],false⟩]
  fns := [("M.bad",entry),("M.force",fe)] }
def v : View := {w := world,all := mods,mods := ["M"]}
def c := startOf world
def z : Expr := .intro "N" 0 []

#eval result (enter {} "bad" v src [] info.ty z [] v c)
end Never
namespace Nested
open Never (n e nm src force z fe)
def outer : Syn := .lam {} [.mk {} none "u" none] src
def A : Expr := .pi .many reuse (.fam "N" []) (.fam "N" [])
def l : Expr := .lam .many reuse (.fam "N" []) z

def fn : FnDecl := {Never.fn with out := some (.arrow {} false
  [.mk {} none "" (some (nm "N"))] (nm "N")), body := some outer}
def mods : List Module := [{pos := {}, name := "M", role := .library, items := [
  .fn fn, .fn force,
  .data {pos := {},name := "N",info := true,ctors := some [⟨{},"Z",[],none,none⟩,⟨{},"S",[],none,none⟩]},
  .data {pos := {},name := "E",info := true,ctors := some []}]}]
def info : FnInfo := {Never.info with ty := A}
def entry : FnEntry := {Never.entry with decl := fn, state := .done info}
def world : World := {Never.world with fns := [("M.bad",entry),("M.force",fe)]}
def v : View := {Never.v with w := world, all := mods}
def c := startOf world

#eval result (enter {} "bad" v outer [] A l [] v c)
end Nested
end Right.Replay
