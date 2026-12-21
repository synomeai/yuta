import K11.Delivery

namespace Yuta.K11.Exchange
open K10 K10.Z Delivery

-- Consumer-owned interface. One operation and one law per side for this experiment.
structure Port where
  op : String
  signature : String
  law : String
  witness : String
  entry : String
  resultLaw : String
  deriving Lean.ToJson, Lean.FromJson, DecidableEq

structure Client where
  foundation : String
  port : Port
  source : String
  deriving Lean.ToJson, Lean.FromJson, DecidableEq

def pair (src : String) : Except String (Linker.Decl × Linker.Decl) := do
  let [(.impl,i),(.proof,p)] ← Linker.parseRoles.run src | throw "expected Impl then Proof"
  return (i,p)

def goal (d : Linker.Decl) (law target : String) : Except String Unit := do
  let .app (.ref l) (.ref t) := d.ty | throw "expected law(target)"
  unless l == law && t == target do throw "wrong law or target"

-- Bind a hypothetical reusable export, without introducing a global axiom.
private def assumeExport (ds : Defs) (g : Public) (name : String)
    (raw : Self.RawF Mode) : Except String Public := do
  if g.names.contains name || (ds.lookup name).isSome || ["U0","U1","U2"].contains name then
    throw "import collision"
  let a ← lower ds g.names g.size raw
  let some (.univ _) := norm <$> inferWith norm g.ctx a | throw "bad import type"
  unless contracts a && shareable (norm a) do throw "not a reusable import"
  return ⟨g.size+1,name::g.names,.bind g.ctx (.pass .reuse) a,K7.extend true g.layout⟩

-- No provider input. The client may unfold its own entry in its goal.
def checkClient (c : Client) : Except String Unit := do
  let p := c.port
  let (ds,g) ← Linker.foundationView c.foundation
  let names := [p.op,p.witness,p.entry]
  unless names.eraseDups.length == names.length &&
      names.all (fun x => !g.names.contains x && (ds.lookup x).isNone &&
        !["U0","U1","U2"].contains x) do throw "reserved or duplicate port"
  let (i,h) ← pair c.source
  unless i.label == p.entry do throw "wrong client entry"
  goal h p.resultLaw p.entry
  let ops ← assumeExport ds empty p.op (.ref p.signature)
  let e ← compileWith ds ops i
  unless e.code.isSome do throw "no client code"
  let imports ← assumeExport ds g p.op (.ref p.signature)
  let ctx ← assumeExport ds imports p.witness (.app (.ref p.law) (.ref p.op))
  let t ← compileWith ds ctx {h with ty := .app (.ref p.resultLaw) i.body}
  unless t.code.isSome do throw "no client proof"

def policy (c : Client) : Policy :=
  ⟨c.foundation,c.port.entry,[(c.port.law,c.port.op),(c.port.resultLaw,c.port.entry)]⟩

-- Pin the checked client only when producing a concrete installation.
def bind (c : Client) (provider : Part) : Except String (List Part) := do
  checkClient c
  let p := c.port
  let base ← pack "base" c.foundation []
  verifyPart [base] provider
  let (i,h) ← pair provider.body.source
  unless i.label == p.op && h.label == p.witness do throw "wrong exports"
  goal h p.law p.op
  let (ds,_) ← Linker.foundationView c.foundation
  let e ← compileWith ds empty i
  let some expected := ds.lookup p.signature | throw "missing signature"
  unless compareAt 64 e.ty expected == .equal do throw "different signature"
  let app ← pack "client" c.source [base,provider]
  return [base,provider,app]

def install (c : Client) (provider : Part) (image : Image) : Except String Linker.Artifact := do
  receive (policy c) (← bind c provider) image

end Yuta.K11.Exchange
