import YutaLang.Replay

namespace YutaGen.Discover
open YutaLang YutaLang.Rows YutaLang.Replay

structure Path where
  image : List Nat
  steps : List (String × Nat)

-- With permutation established locally, all remaining obligations are
-- predicates on output alone. Equal images admit the same continuations.
def search (t : Task) (depth : Nat) : E (Path × Nat × Nat) := do
  let moves := t.rules.filter fun r => !t.conserve || r.preserves
  let initial := List.range t.dom.values.size
  let mut frontier : List Path := [⟨initial,[]⟩]
  let mut seen := [initial]
  let mut attempts := 0
  if depth > 64 then throw "depth budget must be at most 64"
  for level in [:depth+1] do
    let mut next := #[]
    for path in frontier do
      if path.image.all (ordered t) then return (path,attempts,seen.length)
      if level < depth then
        for r in moves do
          attempts := attempts+1
          let image := (path.image.map fun i => r.table[i]!).eraseDups.mergeSort
          if !seen.contains image then
            if seen.length >= 4096 then throw "unresolved: image budget exhausted"
            seen := image::seen
            next := next.push (⟨image,(r.name,image.length)::path.steps⟩ : Path)
    if level < depth && next.isEmpty then throw "no solution in the selected local rule closure"
    frontier := next.toList
  throw s!"unresolved: depth {depth} exhausted"

def generate (t : Task) (depth : Nat) : E (String × String × String) := do
  let (path,attempts,count) ← search t depth
  let fn := t.target.sig.fn
  let names := t.lib.signatures.map (·.fn) ++ t.lib.types.flatMap fun dt =>
    dt.name :: dt.ctors.map fun | .call n _ => n
  let some arg := (List.range (names.length+2)).map (fun i => s!"input{i}") |>.find?
    (fun x => x != fn && !names.contains x) | throw "no fresh binder"
  let mut body := arg
  let mut proof := "Proof Composition : Spec." ++ t.target.owner ++ " for Impl.Found {\n  fn " ++ fn ++ " {\n"
  for (name,n) in path.steps.reverse do
    body := name ++ "(" ++ body ++ ")"
    proof := proof ++ s!"    apply {name}({n});\n"
  proof := proof ++ "    discharge(" ++ String.intercalate ", " (t.target.laws.map Prod.fst) ++ ");\n  }\n}\n"
  let impl := "Impl Found : Spec." ++ t.target.owner ++ " {\n  fn " ++ fn ++ "(" ++ arg ++ ") { " ++ body ++ " }\n}\n"
  let _ ← Replay.verify t impl proof
  return (impl,proof,s!"length={path.steps.length} transitions={attempts} images={count}")

def cli (args : List String) : IO UInt32 := do
  let args := if args.length == 3 then args ++ ["10"] else args
  let [src,lib,dir,n] := args | IO.eprintln "usage: yuta-gen search SPEC LIB NEW_DIR [DEPTH]"; return 2
  let some depth := n.toNat? | IO.eprintln "invalid depth"; return 2
  try
    let dst := System.FilePath.mk dir
    if ← dst.pathExists then IO.eprintln "output directory already exists"; return 1
    let t := prepare (← IO.FS.readFile src) (← readLibrary lib)
    match t.bind (generate · depth) with
    | .error e => IO.eprintln e; return 1
    | .ok (impl,proof,stats) =>
      IO.FS.createDir dst
      IO.FS.writeFile (dst / "Impl.yuta") impl
      IO.FS.writeFile (dst / "Proof.yuta") proof
      IO.println stats
      return 0
  catch e =>
    IO.eprintln e
    return 1

end YutaGen.Discover
