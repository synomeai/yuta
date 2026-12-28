import Yuta.Surface.Compile
import Yuta.Surface.Outside

/-! A closed program can be shipped without the source tree. The module is
read as data by the shell. Only the fixed launcher interprets shell syntax. -/
namespace Surface.Executable

private def hex (code : ByteArray) : String := Id.run do
  let mut s := ""
  for b in code do
    s := (s.push (b.toNat / 16).digitChar).push (b.toNat % 16).digitChar
  return s

/-- What every host shares: the values, the move and, for a tool, the loop. -/
private def shared (function : Bool) : String :=
  (include_str "../Runtime/move.mjs") ++ (include_str "../Runtime/values.mjs") ++
    if function then include_str "../Runtime/text.mjs" else include_str "../Runtime/loop.mjs"

/-- One file for Node.js, with the error reporting of a command. -/
private def script (function : Bool) (code : ByteArray) (layout : String) : String :=
  let (host,entry) := if function
    then (include_str "../Runtime/function.mjs", "calls(caller(machine), args, 3)")
    else (include_str "../Runtime/tool.mjs", "tool(turns, machine, args, 3)")
  (include_str "../Runtime/start.sh") ++ shared function ++ (include_str "../Runtime/command.mjs") ++ host ++
    "\nconst [label, ...args] = process.argv.slice(2);\nrun(reason, label, () => {\n" ++
    "const code = new WebAssembly.Module(Buffer.from('" ++ hex code ++ "', 'hex'));\n" ++
    "const machine = instantiate(code, " ++ layout ++ ", {ensureCapacity, makeMove});\n" ++
    entry ++ ";\n});\nYUTA_MODULE\n"

/-- An ES module for Cloudflare Workers. They compile no bytes at run time, so
the WebAssembly is the file `wasm` beside it. Each export of a Worker is an entry
point: only the last lines make some. -/
private def worker (function : Bool) (wasm layout : String) : String :=
  let host := if function then include_str "../Runtime/worker-function.mjs"
    else include_str "../Runtime/worker-tool.mjs"
  let body := ("\n" ++ shared function ++ host).replace "\nexport " "\n"
  s!"import code from \"./{wasm}\";\n{body}\n" ++
    "const open = () => instantiate(code, " ++ layout ++ ", {ensureCapacity, makeMove});\n" ++
    (if function then
      "export const call = (...inputs) => caller(open())(inputs);\n" ++
      "const handle = (request) => serve(caller(open()), request);\n"
    else
      "export const run = (arg, stream) => answer(turns, open(), arg, stream);\n" ++
      "const handle = (request) => serve(turns, open, request);\n") ++
    "export default {\n  async fetch(request) {\n    try { return await handle(request); }\n" ++
    "    catch (e) { return new Response(reason(e) + \"\\n\", { status: 500 }); }\n  },\n};\n"

/-- Only the command requires a closed program even for a single function.
The host uses its own declarations for the three exports of Tool. -/
private def compiled {all : List Module} (c : Closed build all) (fn : Option String) : Err (ByteArray × String) := do
  let names := fn.elim Outside.exports (fun f => [f])
  let where_ ← match fn with
    | none => pure "Tool"
    | some key => do
      let some e := c.world.fns.lookup key | throw s!"unknown function {key}"
      if e.decl.law then fail e.decl.pos s!"{key} is a law, not a function"
      pure s!"{e.decl.pos.show}: {key}"
  (Compile.named c.toCheckedWorld names fn.isSome).mapError fun why =>
    s!"{where_}: cannot compile to WebAssembly: {why}"

structure File where
  path : System.FilePath
  bytes : ByteArray
  runs := false

/-- The files of a build: one executable, or `OUT.mjs` and `OUT.wasm`. -/
def make {all : List Module} (c : Closed build all) (fn : Option String) (forWorker : Bool)
    (out : String) : Err (List File) := do
  if forWorker then
    let name := (out : System.FilePath).fileName.getD ""
    -- It is part of an import, where some characters mean something else.
    unless name != "" && name.toList.all fun c => c.isAlphanum || "._-".contains c do
      throw "use letters, digits, `.`, `_` and `-` for the name of a Worker"
    let (code,layout) ← compiled c fn
    return [⟨out ++ ".wasm",code,false⟩,⟨out ++ ".mjs",(worker fn.isSome (name ++ ".wasm") layout).toUTF8,false⟩]
  let (code,layout) ← compiled c fn
  return [⟨out,(script fn.isSome code layout).toUTF8,true⟩]

/-- Do not truncate a source file or a previous build. All files, or none. -/
def save : List File → IO (Err Unit)
  | [] => return .ok ()
  | f::rest => do
    match ← (IO.FS.Handle.mk f.path .writeNew).toBaseIO with
    | .error e => return .error e.toString
    | .ok h =>
      let undo := discard (IO.FS.removeFile f.path).toBaseIO
      try
        h.write f.bytes
        h.flush
        if f.runs then
          IO.setAccessRights f.path {user := {read := true, write := true, execution := true}}
        let r ← save rest
        if r matches .error _ then undo
        return r
      catch e =>
        undo
        return .error e.toString

end Surface.Executable
