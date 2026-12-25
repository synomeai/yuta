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
  return ⟨param,unary⟩

private partial def mentions (fn : String) : Node → Bool
  | .call x xs => (x == fn && xs.length == 1) || xs.any (mentions fn)

abbrev Libraries := List (String × String)

-- Bundled library sources are parsed and replayed for each import.
def standard : Libraries :=
  [("Arithmetic",include_str "../Std/Arithmetic.yuta"),("Length",include_str "../Std/Length.yuta"),
   ("HistorySteps",include_str "../Std/History.yuta"),
   ("Order",include_str "../Std/Order.yuta"),("Peano",include_str "../Std/Peano.yuta"),("Natural",include_str "../Std/Natural.yuta"),
   ("Sequence",include_str "../Std/Sequence.yuta")]

private def libraryP := do
  kw "Library"
  let headerNode ← nodeP
  sym "{"
  return (headerNode,← commands)

private partial def rename (sub : List (String × String)) : Node → Node
  | .call n xs => .call ((sub.lookup n).getD n) (xs.map (rename sub))

-- A formal stands for one symbol. Refuse substitution across a binder
-- of the same name, including names introduced by constructor patterns.
private partial def avoidCapture (keys : List String) (node : Node) : E Unit := do
  let .call name xs := node
  let bound ← match name,xs with
    | "args",args => args.mapM fun
      | .call "indexArg" [x,_] | .call "reuseArg" [x,_] => identOf x
      | .call x _ => pure x
    | "arm",.call _ fields::_ =>
      pure (fields.filterMap fun | .call n [] => some n | _ => none)
    | "lambda",x::_ | "existsOf",x::_ | "existsShared",x::_ | "forallOne",x::_ | "forallIndex",x::_
    | "transportWith",_::_::x::_ | "takeArg",x::_ | "cong",x::_ | "shareEq",_::x::_ | "retain",_::x::_ => do pure [← identOf x]
    | "unpack",[_,x,y,_] => do pure [← identOf x,← identOf y]
    | _,_ => pure []
  if bound.any keys.contains then throw "library parameter capture"
  for child in xs do avoidCapture keys child

private def instantiateLibrary (libs : Libraries) (key : String) (args : List Node) : E (List Node) := do
  let some source := libs.lookup key | throw s!"missing library {key}"
  let (.call label params,body) ← (ws *> libraryP <* eof).run source
  let names ← params.mapM identOf
  unique "library parameter" names
  let actual ← args.mapM identOf
  unless label == key && names.length == args.length do throw s!"library signature {key}"
  let sub := names.zip actual
  for cmd in body do
    avoidCapture (names ++ actual) cmd
    match cmd with
    | .call "data" (_::_) => pure ()
    | .call "define" [_,_,_,_] | .call "lemma" [_,_,_,_] => pure ()
    | _ => throw "unsupported library declaration"
  return body.map (rename sub)

def loadLibraries (spec path : String) : IO Libraries := do
  let (_,cmds) ← IO.ofExcept ((ws *> contract <* eof).run spec)
  let mut libs := standard
  for cmd in cmds do
    if let .call "use" (.call key []::_) := cmd then
      unless key.length > 0 && key.toList.all (fun c => c.isAlphanum || c == '_') do
        throw (IO.userError "invalid library name")
      if (libs.lookup key).isNone then
        let dir := (System.FilePath.mk path).parent.getD "."
        libs := (key,← IO.FS.readFile (dir / (key ++ ".yuta")))::libs
  return libs

structure Input where
  file : File
  spec : List Node
  evidence : List Node
  codec : Encoding
  project : UK35.Bridge.Project
  laws : List (String × Node × Node)

def readInput (spec src proof : String) (libs := standard) : E Input := do
  let (owner,raw) ← (ws *> contract <* eof).run spec
  let mut cmds := []
  let mut imported := []
  let mut seen := []
  for cmd in raw do
    match cmd with
    | .call "use" (.call key []::args) =>
      if seen.contains key then throw "duplicate library"
      seen := key::seen
      for decl in ← instantiateLibrary libs key args do
        if decl matches .call "lemma" _ then imported := decl::imported
        else cmds := decl::cmds
    | _ => cmds := cmd::cmds
  cmds := cmds.reverse
  let f ← parseRows src
  unless owner == f.spec do throw "wrong specification"
  let mut proofDecls := imported
  for cmd in ← (ws *> certificate f <* eof).run proof do
    match cmd with
    | .call "use" (.call key []::args) =>
      if seen.contains key then throw "duplicate library"
      seen := key::seen
      for decl in ← instantiateLibrary libs key args do proofDecls := decl::proofDecls
    | _ => proofDecls := cmd::proofDecls
  let evidence := proofDecls.reverse
  let e ← encoding f cmds
  let project ← UK35.Bridge.compile f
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
  for cmd in cmds do avoidCapture signatures cmd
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
  return ⟨f,cmds,evidence,e,project,laws⟩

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
