import YutaUsage.Matrix
import YutaLang.Display
open YutaLang.Rows

-- Interpret the monomorphic B63 instance. Constructors are prefixed to
-- distinguish them from variables in Lean patterns.
def symbol (x : String) : String :=
  match x with
  | "Count" => "Nat"
  | "Z" => "Nat.zero"
  | "S" => "Nat.succ"
  | "T" => "Page"
  | _ => x

def functions := ["visit","front","advance","push","pop","init","grow","finish","offer","take","eval","run"]

partial def render (cs : List String) : Node → String
  | .call x xs =>
    let name := if cs.contains x && x != "S" && x != "Z" then "c" ++ x
      else if functions.contains x || cs.contains x then symbol x else "v_" ++ x
    if xs.isEmpty then name else "(" ++ String.intercalate " " (name :: xs.map (render cs)) ++ ")"

def ty : Node → String
  | .call x _ => symbol x

def emit (f : File) : IO Unit := do
  IO.println "import Std\nnamespace B64\nset_option autoImplicit false"
  let cs := f.types.flatMap fun t => t.ctors.map fun | .call n _ => n
  unless f.spec == "Circular" && f.impl == "Rotation" && f.exports == ["init","run"] &&
      f.definitions.length == functions.length && cs.eraseDups == cs do
    throw (IO.userError "expected the B63 interface with distinct constructors")
  let some counts := f.types.find? (·.name == "Count") | throw (IO.userError "missing Count")
  unless counts.params.isEmpty && counts.ctors == [.call "Z" [],.call "S" [.call "Count" []]] do
    throw (IO.userError "expected unary Count")
  let term := render cs
  for t in f.types do
    if t.name == "Count" then continue
    unless t.params.isEmpty || t.params == ["T"] do throw (IO.userError "expected T")
    IO.println s!"inductive {t.name} where"
    for .call c args in t.ctors do
      for .call _ xs in args do
        unless xs.isEmpty || xs == [.call "Page" []] || xs == [.call "T" []] do
          throw (IO.userError "expected Page specialization")
      IO.println s!"  | c{c} : {String.intercalate " → " (args.map ty ++ [t.name])}"
    IO.println s!"open {t.name}"
  -- Dependency order for the reference program.
  for fn in functions do
    let some d := f.definitions.find? (·.fn == fn) | throw (IO.userError fn)
    let some sg := f.allSigs.find? (·.fn == fn) | throw (IO.userError fn)
    for .call _ xs in [sg.input,sg.output] do
      unless xs.isEmpty || xs == [.call "Page" []] do throw (IO.userError "expected Page")
    let dom := ty sg.input
    let cod := ty sg.output
    let head := s!"def {fn} (v_{d.arg} : {dom}) : {cod} :="
    match d.body with
    | .calls e => IO.println s!"{head} {term e}"
    | .branches k arms =>
      IO.println s!"{head}\n  match v_{d.arg} with"
      let some t := f.types.find? (·.name == dom) | throw (IO.userError dom)
      for a in arms do
        let some (.call _ fields) := t.ctors.find? (fun | .call n _ => n == a.name)
          | throw (IO.userError a.name)
        let mut pats := #[]
        let mut rhs := term a.body
        for ((p,field),i) in (a.patterns.zip fields).zipIdx.reverse do
          if k == .fold && ty field == dom then
            pats := #["child" ++ toString i] ++ pats
            rhs := s!"(match {fn} child{i} with | {term p} => {rhs})"
          else pats := #[term p] ++ pats
        IO.println s!"  | c{a.name} {String.intercalate " " pats.toList} => {rhs}"

def rules := ["capRec","one","more","queueRec","empty","snoc","beginOK",
              "enqueueOK","dequeueOK","opsRec"]

def proofTerm : YutaLang.Expr → Except String String
  | .ref x => if rules.contains x then .ok x else .error s!"unknown lemma {x}"
  | .app f x => do return "(" ++ (← proofTerm f) ++ " " ++ (← proofTerm x) ++ ")"
  | _ => .error "expected application of an induction rule or lemma"

def main (args : List String) : IO Unit := do
  if let ["--definitions", path] := args then
    let f ← IO.ofExcept (parseRows (← IO.FS.readFile path))
    return ← emit f
  let [path,proof,library] := args | throw (IO.userError "expected implementation, proof, library")
  let .ok f := parseRows (← IO.FS.readFile path) | throw (IO.userError "parse")
  let .ok [.spec "Induction" [_],.provider ⟨.proof,"Simulation","Induction",[],
      [⟨"fifo",params,body⟩]⟩] := YutaLang.parse (← IO.FS.readFile proof)
    | throw (IO.userError "expected Proof.Simulation")
  unless params == ["Cap","Q","X","Ops","oneC","moreC","nilQ","snocQ","start","put","get",
                    "Initial","Front","Correct"] ++ rules do
    throw (IO.userError "unexpected proof telescope")
  let term ← IO.ofExcept (proofTerm body)
  emit f
  IO.println (← IO.FS.readFile library)
  IO.println s!"theorem simulation : ∀ c p, Correct c p := {term}"
  IO.println "#print axioms simulation\nend B64"
