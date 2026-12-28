import Yuta.Surface.Approval

namespace Surface.Test
private def A : Syn := .name {} "A" []
def arg : Syn := .name {} "e" []
def reflTerm : Syn := .name {} "refl" []
def inspect (t : Syn) : Syn := .bind {} none (.var {} "z") (some (.same {} A A)) t <| .cases {} (.name {} "z" []) "" [(.ctor {} "refl" [], A)]
def ctorA : Ctor := ⟨{},"A",[],none,none⟩
def decl : DataDecl := {pos := {}, name := "Bit", info := true, ctors := some [ctorA]}
def demo : Module := {pos := {}, name := "Demo", role := .spec, items := [.data decl]}
def test : FnDecl := {
  pos := {}, name := "test", law := false
  params := [.mk {} none "e" (some (.same {} A A))]
  out := some (.name {} "Bit" [])
  body := some (inspect arg) }
def replaced : FnDecl := {test with name := "replaced",body := some (inspect reflTerm)}
def program : Module := {demo with items := [.data decl,.fn test,.fn replaced]}

#guard (match Surface.accept [program] with | .ok _ => true | .error _ => false)
end Surface.Test
