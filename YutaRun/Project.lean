import YutaLang.Thread
import YutaRun.Entry

namespace YutaRun.Project
open YutaLang

structure Row where
  loc : String
  name : String
  args : List String

structure Config where
  files : List Row
  target : Row
  input : Option Row
  entry : Option Row

def config (path src : String) : Except String Config := do
  let mut files := []
  let mut target := none
  let mut input := none
  let mut entry := none
  for (line,i) in (src.splitOn "\n").zipIdx do
    let loc := s!"{path}:{i+1}:1"
    let words := (line.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty)
    if words.isEmpty then continue
    let key::name::args := words | throw s!"{loc}: missing name"
    let r : Row := ⟨loc,name,args⟩
    match key with
    | "source" =>
      unless args.isEmpty do throw s!"{loc}: expected one file"
      files := r::files
    | "target" =>
      if target.isSome then throw s!"{loc}: duplicate target"
      target := some r
    | "from" =>
      if input.isSome then throw s!"{loc}: duplicate from"
      input := some r
    | "entry" =>
      if entry.isSome then throw s!"{loc}: duplicate entry"
      entry := some r
    | _ => throw s!"{loc}: unknown directive {key}"
  let some t := target | throw s!"{path}:1:1: missing target"
  return ⟨files.reverse,t,input,entry⟩

def atRow (r : Row) (x : Except String α) : Except String α :=
  x.mapError fun e =>
    let msg := if e.contains "YutaCheck.Issue.unknown" then "undecided (checking budget exhausted)" else e
    s!"{r.loc}: {r.name} {r.args}: {msg}"

def process (cmd : String) (c : Config) (bs : List Block) (xs : List String) :
    Except String String := do
  let t := c.target
  let pkg ← atRow t (load 32 bs t.name)
  if t.args.isEmpty then
    if c.input.isSome then throw s!"{t.loc}: missing consumer selection"
    if cmd != "check" then throw s!"{t.loc}: unresolved Spec.{t.name}"
    return s!"open Spec.{t.name}: {pkg.spec.tel.names.reverse}"
  if let some r := c.input then
    if r.args.isEmpty && cmd == "check" then
      let client ← atRow t (prepareOpen 32 bs r.name t.name t.args)
      return s!"checked Spec.{r.name} -> Spec.{t.name}; requires Spec.{r.name}: {client.input.tel.names.reverse}"
  let out ← show Except String Output from do
    if let some r := c.input then
      let client ← atRow t (prepareOpen 32 bs r.name t.name t.args)
      if r.args.isEmpty then throw s!"{r.loc}: unresolved Spec.{r.name}: {client.input.tel.names.reverse}"
      let ps := pkg.providers.filter (·.target == r.name)
      atRow r (client.bind 32 ps r.args)
    else atRow t (assemble 32 pkg t.args)
  let label := s!"Spec.{t.name} {t.args}" ++
    (c.input.map fun r => s!" with Spec.{r.name} {r.args}").getD ""
  let some r := c.entry | do
    if cmd == "check" then return s!"checked {label}"
    throw s!"{t.loc}: missing entry"
  let p ← atRow r (Entry.compile pkg.spec out r.name r.args)
  if cmd == "run" then atRow r (Entry.execute p xs.toArray)
  else return s!"{if cmd == "build" then "built" else "checked"} {label} entry {r.name} {r.args}"

def run (cmd file : String) (xs : List String) : IO UInt32 := do
  try
    let cfg ← match config file (← IO.FS.readFile file) with
      | .ok c => pure c
      | .error e => IO.eprintln e; return 1
    let base := (System.FilePath.mk file).parent.getD "."
    let mut blocks := []
    for f in cfg.files do
      let path := base / f.name
      let src ← try IO.FS.readFile path catch e =>
        IO.eprintln s!"{f.loc}: {e}"
        return 1
      if Rows.recognizes src then
        let result : Except String String := do
          unless cfg.files.length == 1 && cfg.input.isNone do
            throw "inductive project requires a single source and no from directive"
          let f ← Rows.parseRows src
          unless cfg.target.name == f.spec && cfg.target.args == ["Impl." ++ f.impl] do
            throw s!"{cfg.target.loc}: expected target {f.spec} Impl.{f.impl}"
          let some entry := cfg.entry | throw "missing entry"
          unless entry.args == ["input"] do
            throw s!"{entry.loc}: expected entry FUNCTION input"
          Thread.process cmd f xs (some entry.name)
        match result with
        | .ok msg => IO.println msg; return 0
        | .error msg => IO.eprintln s!"{path}: {msg}"; return 1
      match parseFile path.toString src with
      | .error e => IO.eprintln e; return 1
      | .ok bs => blocks := blocks ++ bs
    match process cmd cfg blocks xs with
    | .ok msg => IO.println msg; return 0
    | .error msg => IO.eprintln msg; return 1
  catch e =>
    IO.eprintln s!"{file}: {e}"
    return 1

end YutaRun.Project
