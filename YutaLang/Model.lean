import research.UK4.Driver
import Lean

/- First-order models and structured proof replay. Only parsed identifiers,
   constructors and a closed vocabulary of combinators enter the elaborator. -/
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

private def contract := do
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

private def identOf : Node → E String
  | .call n [] => pure n
  | _ => throw "expected a name"

private def idn (x : String) := "y_" ++ x
private def app (f : String) (xs : List String) :=
  if xs.isEmpty then f else "(" ++ String.intercalate " " (f::xs) ++ ")"

-- An implementation uses its own vocabulary, even if a constructor happens
-- to have the same spelling as a model combinator.
structure Encoding where
  param : Option String
  unary : Option (String × String × String)
  ctors : List (String × String)

private def Encoding.name (e : Encoding) (x : String) : String :=
  match e.unary with
  | some (t,z,s) => if x == t then "Nat" else if x == z then "Nat.zero"
                    else if x == s then "Nat.succ" else idn x
  | none => idn x

private def Encoding.ty (e : Encoding) (t : Node) : E String := do
  let .call x args := t
  unless args.isEmpty || e.param.any (fun p => args == [.call p []]) do
    throw s!"{x}: expected one fixed type argument"
  return e.name x

private partial def raw (e : Encoding) : Node → String
  | .call "_" [] => "_"
  | .call x args => app (e.name x) (args.map (raw e))

private def data (n : String) (cs : List (String × List String)) :=
  "inductive " ++ idn n ++ " where\n" ++ String.join (cs.map fun (c,xs) =>
    "  | " ++ idn c ++ " : " ++ String.intercalate " → " (xs ++ [idn n]) ++ "\n") ++
    "open " ++ idn n ++ "\n"

private def encodeTypes (e : Encoding) (f : File) : E String := do
  let mut out := ""
  for t in f.types do
    if e.unary.any (·.1 == t.name) then continue
    let mut cs := []
    for .call c args in t.ctors do
      let ts ← args.mapM fun a => do
        let .call x xs := a
        if t.params.contains x && xs.isEmpty then
          let some p := e.param | throw "missing specialization"
          return e.name p
        let xs := xs.map fun b => match b,e.param with
          | .call v [],some p => if t.params.contains v then Node.call p [] else b
          | _,_ => b
        e.ty (.call x xs)
      cs := cs ++ [(c,ts)]
    out := out ++ data t.name cs
  return out

private def encodeOp (e : Encoding) (f : File) (fn : String) : E String := do
  let some d := f.definitions.find? (·.fn == fn) | throw "missing definition"
  let some s := f.allSigs.find? (·.fn == fn) | throw "missing signature"
  let .call root _ := s.input
  let some t := f.types.find? (·.name == root) | throw "missing domain"
  let head := "def " ++ idn fn ++ " (" ++ idn d.arg ++ " : " ++ (← e.ty s.input) ++
    ") : " ++ (← e.ty s.output) ++ " :="
  match d.body with
  | .calls v => return head ++ " " ++ raw e v ++ "\n"
  | .branches k arms =>
    let mut out := head ++ "\n  match " ++ idn d.arg ++ " with\n"
    for a in arms do
      let some (.call _ fields) := t.ctors.find? (fun | .call n _ => n == a.name)
        | throw "unknown branch"
      let mut ps := []
      let mut rhs := raw e a.body
      for ((p,field),i) in (a.patterns.zip fields).zipIdx.reverse do
        let .call x _ := field
        if k == .fold && x == root then
          let v := "child" ++ toString i
          ps := v::ps
          rhs := "(match " ++ idn fn ++ " " ++ v ++ " with | " ++ raw e p ++ " => " ++ rhs ++ ")"
        else ps := raw e p :: ps
      out := out ++ "  | " ++ app (e.name a.name) ps ++ " => " ++ rhs ++ "\n"
    return out

private partial def term (e : Encoding) : Node → E String
  | .call "matchOn" (x::arms) => do
    let alts ← arms.mapM fun a => do
      let .call "arm" [p,b] := a | throw "expected arm(pattern, value)"
      return "| " ++ (← term e p) ++ " => " ++ (← term e b)
    return "(match " ++ (← term e x) ++ " with " ++ String.intercalate " " alts ++ ")"
  | .call "existsOf" [x,t,b] => do
    return "(∃ " ++ idn (← identOf x) ++ " : " ++ (← term e t) ++ ", " ++ (← term e b) ++ ")"
  | .call x args => do
    let xs ← args.mapM (term e)
    let bin := fun a op b => "(" ++ a ++ " " ++ op ++ " " ++ b ++ ")"
    match x,xs with
    | "number",[] => return "Nat"
    | "truth",[] => return "Prop"
    | "zeroN",[] => return "0"
    | "oneN",[] => return "1"
    | "nilList",[] => return "[]"
    | "singleton",[a] => return "[" ++ a ++ "]"
    | "listOf",[a] => return app "List" [a]
    | "pairOf",[a,b] => return bin a "×" b
    | "pair",[a,b] => return "(" ++ a ++ ", " ++ b ++ ")"
    | "leftOf",[a] => return "(" ++ a ++ ").1"
    | "rightOf",[a] => return "(" ++ a ++ ").2"
    | "size",[a] => return app "List.length" [a]
    | "plus",[a,b] => return bin a "+" b
    | "cat",[a,b] => return bin a "++" b
    | "cons",[a,b] => return bin a "::" b
    | "less",[a,b] => return bin a "<" b
    | "same",[a,b] => return bin a "=" b
    | "both",[a,b] => return bin a "∧" b
    | "implies",[a,b] => return bin a "→" b
    | "choose",[p,a,b] => return "(if " ++ p ++ " then " ++ a ++ " else " ++ b ++ ")"
    | _,_ => return app (e.name x) xs

private def params (e : Encoding) (b : Node) : E String := do
  let .call "args" xs := b | throw "expected args"
  let bs ← xs.mapM fun x => do
    let .call name [t] := x | throw "expected a typed binder"
    return " (" ++ idn name ++ " : " ++ (← term e t) ++ ")"
  return String.join bs

private def simpName (n : Node) : E String := do
  match ← identOf n with
  | "appendAssoc" => return "List.append_assoc"
  | "addComm" => return "Nat.add_comm"
  | n => return idn n

private partial def tactic (e : Encoding) (indent : String) : Node → E String
  | .call n xs => do
    let names := fun ys => do return String.intercalate " " (← ys.mapM fun y => do return idn (← identOf y))
    let rules := fun ys => do return "[" ++ String.intercalate ", " (← ys.mapM simpName) ++ "]"
    let sub := tactic e (indent ++ "  ")
    match n,xs with
    | "steps",ts => return String.intercalate ("\n" ++ indent) (← ts.mapM (tactic e indent))
    | "next",(.call "args" ns :: [t]) => return "next " ++ (← names ns) ++ " =>\n" ++ indent ++ "  " ++ (← sub t)
    | "allGoals",[t] => return "all_goals\n" ++ indent ++ "  " ++ (← sub t)
    | "each",[t,u] => return (← sub t) ++ " <;> " ++ (← sub u)
    | "cases",[x] => return "cases " ++ (← term e x)
    | "decideCase",[h,x] => return "by_cases " ++ idn (← identOf h) ++ " : " ++ (← term e x)
    | "record",[h,x] => return "cases " ++ idn (← identOf h) ++ " : " ++ (← term e x)
    | "induct",[x] => return "induction " ++ (← names [x])
    | "reflexive",[] => return "rfl"
    | "arith",[] => return "omega"
    | "simplify",ts => return "simp " ++ (← rules ts)
    | "atHyp",h::ts => return "simp " ++ (← rules ts) ++ " at " ++ (← names [h])
    | "expand",ts => return "unfold " ++ (← names ts) ++ " at *"
    | "expandAt",h::ts => return "unfold " ++ (← names ts) ++ " at " ++ (← names [h])
    | "replaceVar",[x] => return "subst " ++ (← names [x])
    | "unpack",x::ns =>
      let vs ← ns.mapM fun y => do
        let v ← identOf y
        return if v == "byEq" then "rfl" else idn v
      return "obtain ⟨" ++ String.intercalate "," vs ++ "⟩ := " ++ (← term e x)
    | "derive",[h,x] => return "have " ++ (← names [h]) ++ " := " ++ (← term e x)
    | "deriveBy",[h,p,t] => return "have " ++ (← names [h]) ++ " : " ++ (← term e p) ++ " := by\n" ++ indent ++ "  " ++ (← sub t)
    | "useArith",[h,v] => return "have " ++ (← names [h]) ++ " := " ++ (← names [v]) ++ " (by omega)"
    | "emptyBySize",[] => return "exact List.length_eq_zero_iff.mp (by omega)"
    | "witness",[x] => return "refine ⟨" ++ (← term e x) ++ ", ?_⟩"
    | "combine",[] => return "constructor"
    | "finishWith",[x] => return "exact " ++ (← term e x)
    | "applyRule",[x] => return "apply " ++ (← term e x)
    | "rewrite",ts => return "rw " ++ (← rules ts)
    | _,_ => throw s!"unsupported proof step {n}"

private def declaration (e : Encoding) (cmd : Node) : E String := do
  match cmd with
  | .call "data" (t::cs) =>
    let ctors ← cs.mapM fun c => do
      let .call n ts := c
      return (n,← ts.mapM (term e))
    return data (← identOf t) ctors
  | .call "define" [n,b,t,v] =>
    return "def " ++ idn (← identOf n) ++ (← params e b) ++ " : " ++ (← term e t) ++
      " := " ++ (← term e v) ++ "\n"
  | .call x _ => throw s!"invalid model declaration {x}"

private def theoremText (e : Encoding) (n : String) (b t proof : Node) : E String := do
  return "theorem " ++ idn n ++ (← params e b) ++ " : " ++ (← term e t) ++
    " := by\n  " ++ (← tactic e "  " proof) ++ "\n"

structure Plan where
  project : UK35.Bridge.Project
  text : String
  goals : List String
  encoding : Encoding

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

-- A receiver can require a direct projection of a uniquely typed field.
-- Proof authors cannot replace the returned event stream by a computed one.
private def projection (e : Encoding) (f : File) (name domain field : Node) : E String := do
  let t ← identOf domain
  let some d := f.types.find? (·.name == t) | throw "unknown projection domain"
  unless d.params.isEmpty do throw "expected a closed projection domain"
  let mut out := "def " ++ idn (← identOf name) ++ " (state : " ++ e.name t ++ ") : " ++
    (← e.ty field) ++ " := match state with"
  for .call ctor xs in d.ctors do
    unless xs.count field == 1 do throw "expected a unique observable field"
    let pat := app (e.name ctor) (xs.map fun x => if x == field then "value" else "_")
    out := out ++ " | " ++ pat ++ " => value"
  return out ++ "\n"

private partial def mentions (fn : String) : Node → Bool
  | .call x xs => (x == fn && xs.length == 1) || xs.any (mentions fn)

private def plan (spec src proof : String) : E Plan := do
  let (owner,cmds) ← (ws *> contract <* eof).run spec
  let f ← parseRows src
  unless owner == f.spec do throw "wrong specification"
  let evidence ← (ws *> certificate f <* eof).run proof
  let e ← encoding f cmds
  let (project,cs) ← UK35.Bridge.compileWithTrace f
  let mut text := "set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 2000000\n"
  text := text ++ (← encodeTypes e f)
  for c in cs do text := text ++ (← encodeOp e f c.name)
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
    | .call "field" [n,domain,ty] => text := text ++ (← projection e f n domain ty)
    | .call "law" [n,entry,b,t] =>
      let fn ← identOf entry
      unless f.exports.contains fn && mentions fn t do throw s!"law must use exported {fn}"
      laws := laws ++ [(← identOf n,b,t)]
      exports := fn::exports
    | .call "natural" [_,_,_] | .call "specialize" [_] | .call "shape" (_::_) => pure ()
    | _ => text := text ++ (← declaration e cmd)
  let names := laws.map Prod.fst
  unique "model law" names
  unique "public signature" signatures
  unless f.exports.all signatures.contains do throw "missing public signature"
  unless f.exports.all exports.contains do throw "missing law for public operation"
  let mut proved := []
  for cmd in evidence do
    match cmd with
    | .call "lemma" [n,b,t,p] => text := text ++ (← theoremText e (← identOf n) b t p)
    | .call "prove" [n,p] =>
      let x ← identOf n
      let some (b,t) := laws.lookup x | throw s!"unknown law {x}"
      if proved.contains x then throw s!"duplicate proof {x}"
      text := text ++ (← theoremText e x b t p)
      proved := x::proved
    | .call "define" _ => text := text ++ (← declaration e cmd)
    | .call x _ => throw s!"unexpected proof declaration {x}"
  for x in names do unless proved.contains x do throw s!"missing proof {x}"
  return ⟨project,text,names,e⟩

open Lean in
private unsafe def base : IO Lean.Environment := do
    searchPathRef.set (← getBuiltinSearchPath (← findSysroot))
    enableInitializersExecution
    importModules #[{module := `Std}] {} (loadExts := true)

open Lean in
private def check (env : Lean.Environment) (p : Plan) : IO Lean.Environment := do
    let (env,msgs) ← Elab.process p.text env {} (some "yuta model")
    if msgs.hasErrors then
      for msg in msgs.toList do
        if msg.severity == .error then
          let lines := p.text.splitOn "\n"
          let context := (lines.take msg.pos.line).reverse.find? fun s =>
            s.startsWith "theorem " || s.startsWith "def " || s.startsWith "inductive "
          let label := ((context.getD "model").splitOn " ").take 2
          throw (IO.userError (String.intercalate " " label ++ ": " ++ (← msg.toString)))
      throw (IO.userError "model check failed")
    for g in p.goals do
      let n := Name.mkSimple (idn g)
      let some (.thmInfo _) := env.find? n | throw (IO.userError s!"missing theorem {g}")
      let axs ← ((collectAxioms n : CoreM (Array Name))).toIO' {fileName := "model",fileMap := default} {env}
      unless axs.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
        throw (IO.userError s!"{g}: unexpected proof assumption {axs}")

    return env

private partial def literal (e : Encoding) : Node → E Lean.Expr
  | .call x xs => do
    let some family := e.ctors.lookup x | throw "not a constructor"
    let n := Lean.Name.str (.mkSimple (e.name family)) (idn x)
    let n := match e.unary with
      | some (_,z,s) => if x == z then `Nat.zero else if x == s then `Nat.succ else n
      | none => n
    return Lean.mkAppN (Lean.mkConst n) (← xs.mapM (literal e)).toArray

-- Relate each actual input to the definition used in the theorem. Never
-- substitute the result of a second evaluator when validation fails.
def agrees (p : Plan) (env : Lean.Environment) (op : UK4.Program p.project)
    (input actual : String) : E Bool := do
  let parse := fun x => (ws *> nodeP <* eof).run x
  let x ← literal p.encoding (← parse input)
  let v ← literal p.encoding (← parse actual)
  let applied := Lean.mkApp (Lean.mkConst (.mkSimple (idn op.op.name))) x
  return (Lean.Kernel.check env {} applied).isOk && (Lean.Kernel.check env {} v).isOk &&
      Lean.Kernel.isDefEqGuarded env {} applied v

def invoke (p : Plan) (env : Lean.Environment) (op : UK4.Program p.project)
    (input : String) : E String := do
  let actual ← op.invoke input
  unless ← agrees p env op input actual do throw "model and executable disagree"
  return actual

theorem invoke_success {p : Plan} {env : Lean.Environment} {op : UK4.Program p.project}
    {input result : String} (ok : invoke p env op input = .ok result) :
    agrees p env op input result = .ok true ∧
    ∃ (x : UK2.Expr) (v : UK25.View), op.input input = .ok x ∧
      op.execute x 2048 = .ok v ∧
      UK25.observe p.project.env op.target (op.source x) 512 = .ok v ∧
      UK4.render 256 op.op.output v = .ok result := by
  unfold invoke at ok
  cases h : op.invoke input with
  | error e => simp [h,Bind.bind,Except.bind] at ok
  | ok actual =>
    cases ha : agrees p env op input actual with
    | error e => simp [h,ha,Bind.bind,Except.bind] at ok
    | ok b =>
      cases b <;> simp [h,ha,Bind.bind,Except.bind,pure,Except.pure,throw] at ok
      subst result
      exact ⟨ha,op.invoke_success h⟩

unsafe def verify (spec src proof : String) (args : List String)
    (previous : Option (String × String) := none) : IO UInt32 := do
  let p ← IO.ofExcept (plan spec src proof)
  let initial ← base
  if let some (old,cert) := previous then
    let current ← IO.ofExcept (plan spec old cert)
    discard <| check initial current
  -- Each offer elaborates against Std alone. No lemma can leak from the previous one.
  let env ← check initial p
  match args with
  | [] => IO.println s!"verified Spec.{p.project.spec} Impl.{p.project.impl} {p.goals}"
  | ["--batch",name] =>
    let op ← IO.ofExcept (UK4.prepare p.project name)
    let stdin ← IO.getStdin
    repeat
      let row ← stdin.getLine
      if row.isEmpty then break
      IO.println (← IO.ofExcept (invoke p env op row.trimAscii.toString))
  | [name,x] =>
    let op ← IO.ofExcept (UK4.prepare p.project name)
    IO.println (← IO.ofExcept (invoke p env op x))
  | _ => return 2
  return 0

end YutaLang.Model
