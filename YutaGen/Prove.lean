import YutaLang.LocalProof

namespace YutaGen.Prove
open YutaLang YutaLang.Rows YutaLang.LocalProof

-- The state is a vector of symbolic results, or the relation of known
-- inequalities. In neither case do we enumerate runtime inputs.
private def findChain {α : Type} [BEq α] (initial : α)
    (moves : List (String × (α → Option α))) (done : α → Bool) : E (List String) := do
  let mut queue := [(initial,([] : List String))]
  let mut seen := [initial]
  for _ in [:10] do
    let mut next := #[]
    for (state,path) in queue do
      for (name,step) in moves do
        if let some v := step state then
          if done v then return (name::path).reverse
          unless seen.contains v do
            if seen.length >= 4096 then throw "unresolved: proof search state limit"
            seen := v::seen
            next := next.push (v,name::path)
    if next.isEmpty then throw "unresolved: no further local derivations"
    queue := next.toList
  throw "unresolved: proof search depth limit"

def recognize (n : Nat) (enum : List String) (gs : List Laws.Goal) :
    Option (Nat × Nat) := Id.run do
  for a in [:n] do
    for b in [:n] do
      if a != b && gs.all (comparator enum a b) then return some (a,b)
  return none

-- A pending goal belongs to one already checked Task. Replay the chosen
-- spine from its source each time, never accept a serialized state as evidence.
private def focus {α : Type} [BEq α] (initial : α)
    (moves : List (String × (α → Option α))) (done : α → Bool)
    (describe : α → String) (chosen : List String) (inspectOnly : Bool) :
    E (List String × String) := do
  let mut current := initial
  for name in chosen do
    let some (_,step) := moves.find? (·.1 == name)
      | throw s!"no eligible rule {name}"
    let some v := step current | throw s!"cannot apply {name} to {describe current}"
    current := v
  let report := describe current
  if inspectOnly then return (chosen, report)
  if !chosen.isEmpty && done current then return (chosen, report)
  match findChain current moves done with
  | .error e => throw (e ++ "\n" ++ report)
  | .ok tail => return (chosen ++ tail, report)

private def search (t : Task) (chosen : List String := []) (inspectOnly := false) :
    E (List String × String) := do
  match t.goal with
  | .equations gs =>
    let start := (t.sig.input,gs.map (·.input))
    let moves : List (String × ((Node × List Node) → Option (Node × List Node))) := t.lib.signatures.map fun s =>
      let rules := rulesFor t s.fn
      (s.fn,fun (ty,vs) => do
        guard (ty == s.input)
        let ys ← vs.mapM fun v => rules.findSome? (fun r => applyLaw r v)
        some (s.output,ys))
    let describe := fun (ty, vs) =>
      let rows := (gs.zip vs).map fun (g,v) =>
        s!"{g.law}: ?next({Symbolic.showNode v}) = {Symbolic.showNode g.output}"
      s!"?next : linear {Symbolic.showNode ty} → {Symbolic.showNode t.sig.output}\n" ++
        String.intercalate "\n" rows
    focus start moves (fun (ty,vs) => ty == t.sig.output && vs == gs.map (·.output))
      describe chosen inspectOnly
  | .order n enum claims =>
    let initial := matrix n (fun i j => i == j)
    let mut moves : List (String × (Array (Array Bool) → Option (Array (Array Bool)))) := []
    for s in t.lib.signatures do
      let gs := rulesFor t s.fn
      if s.input == t.sig.input && s.output == t.sig.output && gs.all permutes then
        let indices := recognize n enum gs
        moves := (s.fn,fun m => some (match indices with
          | none => initial
          | some (a,b) => propagate n m (a,b)))::moves
    let missing := fun (m : Array (Array Bool)) => claims.filterMap fun
      | (_, .permutation) => none
      | (name, .le i j) => if m[i]![j]! then none else some s!"{name}: le({i}, {j})"
    focus initial moves.reverse (fun m => (missing m).isEmpty)
      (fun m => "permutation-preserving steps only; currently missing: " ++
        String.intercalate ", " (missing m)) chosen inspectOnly

def derive (t : Task) (chain : List String) : E String := do
  let mut text := "Proof Derived : Spec." ++ t.owner ++ " for Impl.Linked {\n"
  match t.goal with
  | .equations gs =>
    for g in gs do
      text := text ++ "  fn " ++ g.law ++ " {\n"
      let mut v := g.input
      for name in chain do
        let rules := rulesFor t name
        let some (r,i) := rules.zipIdx.find? (fun (r,_) => (applyLaw r v).isSome)
          | throw s!"{g.law}: unresolved at {name}, refine input pattern or supply a lemma"
        let some y := applyLaw r v | throw "unresolved instance"
        v := y
        text := text ++ s!"    use {r.law}({i});\n"
      text := text ++ "  }\n"
  | .order n enum _ =>
    text := text ++ "  fn " ++ t.sig.fn ++ " {\n"
    let mut cache : List (String × String) := []
    for name in chain do
      if let some step := cache.lookup name then
        text := text ++ step
      else
        let gs := rulesFor t name
        if gs.isEmpty then throw s!"unknown component {name}"
        let step := match recognize n enum gs with
          | some (a,b) => s!"    compare {name}({a}, {b});\n"
          | none => s!"    permute {name};\n"
        cache := (name,step)::cache
        text := text ++ step
    text := text ++ "  }\n"
  return text ++ "}\n"

def issue (t : Task) (chain : List String) (proof : String) : E (String × String) := do
  let names := t.sig.fn :: (t.lib.signatures.map (·.fn) ++ t.lib.types.flatMap fun d =>
    d.name :: d.ctors.map fun | .call x _ => x)
  let some arg := (List.range (names.length+1)).map (fun i => s!"input{i}") |>.find?
    (fun x => !names.contains x) | throw "no fresh argument"
  let expr := chain.foldl (fun x name => name ++ "(" ++ x ++ ")") arg
  let code := "Impl Linked : Spec." ++ t.owner ++ " {\n  fn " ++ t.sig.fn ++
    "(" ++ arg ++ ") { " ++ expr ++ " }\n}\n"
  let _ ← verify t code proof
  return (code,proof)

def generate (t : Task) (chain : List String) : E (String × String) := do
  let chain ← match chain with
    | [] => pure (← search t).1
    | "--after" :: steps => pure (← search t steps).1
    | _ => pure chain
  issue t chain (← derive t chain)

def refineCli (args : List String) : IO UInt32 := do
  let target::spec::impl::proof::steps := args |
    IO.eprintln "usage: yuta-gen refine TARGET SPEC IMPL PROOF [FN ...]"; return 2
  try
    let t ← load target spec impl proof
    match t.bind (search · steps true) with
    | .error e => IO.eprintln e; return 1
    | .ok (_,report) => IO.println report; return 0
  catch e =>
    IO.eprintln e
    return 1

def cli (args : List String) : IO UInt32 := do
  let target::spec::impl::proof::dir::rest := args |
    IO.eprintln "usage: yuta-gen prove TARGET SPEC IMPL PROOF OUT [--after] [FN ...]"; return 2
  try
    let path := System.FilePath.mk dir
    if ← path.pathExists then IO.eprintln "output directory already exists"; return 1
    let t ← load target spec impl proof
    match t.bind (generate · rest) with
    | .error e => IO.eprintln e; return 1
    | .ok (code,cert) =>
      IO.FS.createDir path
      IO.FS.writeFile (path / "Impl.yuta") code
      IO.FS.writeFile (path / "Proof.yuta") cert
      IO.println s!"derived and checked {path}"
      return 0
  catch e =>
    IO.eprintln e
    return 1

end YutaGen.Prove
