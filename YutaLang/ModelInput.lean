import research.UK35.Bridge

namespace YutaLang.Model
open Rows Std.Internal.Parsec Std.Internal.Parsec.String

private def marker := do
  let owner ← header
  kw "model"
  sym ";"
  return owner

def recognizes (s : String) := (ws *> marker).run s |>.isOk

private def commands := do
  let xs ← many (nodeP <* sym ";")
  sym "}"
  return xs.toList

def contract := do
  let owner ← marker
  return (owner, ← commands)

private def certificate (f : File) := do
  kw "Proof"
  discard nameP
  sym ":"
  kw "Spec"
  sym "."
  kw f.spec
  kw "for"
  kw "Impl"
  sym "."
  kw f.impl
  sym "{"
  commands

def identOf : Node → E String
  | .call n [] => pure n
  | _ => throw "expected a name"

-- An implementation uses its own vocabulary, even if a constructor happens
-- to have the same spelling as a model combinator.
structure Encoding where
  param : Option String
  unary : Option (String × String × String)
  ctors : List (String × String)

private def encoding (f : File) (spec : List Node) : E Encoding := do
  let mut param := none
  let mut unary := none
  for cmd in spec do
    match cmd with
    | .call "specialize" [a] =>
      let name ← identOf a
      unless param.isNone && f.types.any (fun t => t.name == name && t.params.isEmpty) do
        throw "invalid specialization"
      param := some name
    | .call "natural" [t,z,s] =>
      let n ← identOf t
      let a ← identOf z
      let b ← identOf s
      unless unary.isNone && f.types.any (fun d => d.name == n && d.params.isEmpty &&
          d.ctors == [z,.call b [t]]) do throw "expected unary natural"
      unary := some (n,a,b)
    | .call "shape" (name::cs) =>
      let x ← identOf name
      unless f.types.any (fun t => t.name == x && t.ctors == cs) do throw s!"changed interface: {x}"
    | _ => pure ()
  return ⟨param,unary,f.types.flatMap (fun t => t.ctors.map fun | .call x _ => (x,t.name))⟩

private partial def mentions (fn : String) : Node → Bool
  | .call x xs => (x == fn && xs.length == 1) || xs.any (mentions fn)

structure Input where
  file : File
  spec : List Node
  evidence : List Node
  codec : Encoding
  project : UK35.Bridge.Project
  calls : List Construction
  laws : List (String × Node × Node)

def readInput (spec src proof : String) : E Input := do
  let (owner,cmds) ← (ws *> contract <* eof).run spec
  let f ← parseRows src
  unless owner == f.spec do throw "wrong specification"
  let evidence ← (ws *> certificate f <* eof).run proof
  let e ← encoding f cmds
  let (project,cs) ← UK35.Bridge.compileWithTrace f
  let mut signatures := []
  let mut laws := []
  let mut exports := []
  for cmd in cmds do
    match cmd with
    | .call "operation" [n,a,b] =>
      let fn ← identOf n
      unless f.signatures.any (fun t => t.fn == fn && t.input == a && t.output == b) do
        throw s!"changed signature: {fn}"
      signatures := fn::signatures
    | .call "field" [n,_,_] => discard <| identOf n
    | .call "law" [n,entry,b,t] =>
      let fn ← identOf entry
      unless f.exports.contains fn && mentions fn t do throw s!"law must use exported {fn}"
      laws := laws ++ [(← identOf n,b,t)]
      exports := fn::exports
    | .call "natural" [_,_,_] | .call "specialize" [_] | .call "shape" (_::_) => pure ()
    | .call "define" [_,_,_,_] | .call "data" (_::_) => pure ()
    | .call x _ => throw s!"invalid model declaration {x}"
  let names := laws.map Prod.fst
  unique "model law" names
  unique "public signature" signatures
  unless f.exports.all signatures.contains do throw "missing public signature"
  unless f.exports.all exports.contains do throw "missing law for public operation"
  let mut proved := []
  for cmd in evidence do
    match cmd with
    | .call "lemma" [_,_,_,_] => pure ()
    | .call "prove" [n,_] =>
      let x ← identOf n
      let some _ := laws.lookup x | throw s!"unknown law {x}"
      if proved.contains x then throw s!"duplicate proof {x}"
      proved := x::proved
    | .call "define" [_,_,_,_] => pure ()
    | .call x _ => throw s!"unexpected proof declaration {x}"
  for x in names do unless proved.contains x do throw s!"missing proof {x}"
  return ⟨f,cmds,evidence,e,project,cs,laws⟩

structure Projection where
  ctor : String
  width : Nat
  position : Nat

def selectFields (f : File) (domain field : Node) : E (List Projection) := do
  let t ← identOf domain
  let some d := f.types.find? (·.name == t) | throw "unknown projection domain"
  unless d.params.isEmpty do throw "expected a closed projection domain"
  d.ctors.mapM fun | .call ctor xs => do
    unless xs.count field == 1 do throw "expected a unique observable field"
    return ⟨ctor,xs.length,xs.idxOf field⟩

end YutaLang.Model
