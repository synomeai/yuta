import research.RecursiveReplay

namespace DataMirror
open YutaLang.Rows

-- Adapt the single mirror to the existing two-fold certificate interface.
def project (src : String) : Except String File := do
  let f ← parseRows src
  let _ ← compileProject 256 f
  let [a,_,c] := f.signatures | throw "expected tree signatures"
  let [p,_,q] := f.definitions | throw "expected tree definitions"
  let .calls body := q.body | throw "expected composition"
  unless p.fn == "mirror" && q.fn == "mirrorBack" &&
      body == .call p.fn [.call p.fn [.call q.arg []]] do
    throw "expected double mirror"
  let alias := "innerMirror"
  let client := {q with body := .calls (.call p.fn [.call alias [.call q.arg []]])}
  return {f with signatures := [a, {a with fn := alias}, c],
                 definitions := [p, {p with fn := alias}, client]}

def source := include_str "../Examples/Data/Tree.yuta"
def certificate := (project source).bind RecursiveReplay.certify
#guard certificate.isOk

-- Identity also satisfies involution, but does not match the reverse layout.
def identitySource := source.replace "Node(r, x, l)" "Node(l, x, r)"
#guard (project identitySource).isOk
#guard !((project identitySource).bind RecursiveReplay.certify).isOk
end DataMirror
