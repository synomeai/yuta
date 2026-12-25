import YutaLang.Execute

/- Thread a single linear state through an input sequence. Batch is notation
   for the boundary. Every operation is one checked call of an exported
   function, and the state it returns is the input of the next call. -/
namespace YutaLang.Thread
open Rows YutaRun.Direct
open UK25 (View)
open Std.Internal.Parsec Std.Internal.Parsec.String

def tagOf (k : Key) (name : String) : E (Tag k.root.decl) := do
  let n := k.root.ctors.idxOf name
  if h : n < k.root.decl.shape.rows.length then return ⟨n,h⟩
  throw s!"{k.label}: unknown constructor {name}"

def tailFields (k : Key) (j : Tag k.root.decl) (state : Key) : E (List Key) := do
  let s::rest ← k.fields j | throw s!"{k.label}: missing state"
  unless s == state do throw s!"expected state {state.label}, got {s.label}"
  return rest

-- The first field of every request and every response is the state.
def shape (dom cod : Key) : E Key := do
  let some first := dom.root.ctors.head? | throw "empty request type"
  let s::_ ← dom.fields (← tagOf dom first) | throw "missing state field"
  for k in [dom,cod] do
    if k.root.envelope.isNone then throw s!"{k.label}: expected closed constructor rows"
    for c in k.root.ctors do
      let _ ← tailFields k (← tagOf k c) s
  return s

structure Action where
  name : String
  slots : List Nat

structure Reaction where
  trigger : String
  actions : List Action

-- A reaction consumes its triggering payload once. The generated commands
-- themselves produce terminal replies. No implicit recursive retries.
def usesAll (slots : List Nat) (n : Nat) := slots.mergeSort == List.range n

theorem usesAll_perm {xs : List Nat} {n : Nat} (h : usesAll xs n = true) :
    xs.Perm (List.range n) := by
  have e : xs.mergeSort = List.range n := eq_of_beq h
  rw [← e]
  exact (List.mergeSort_perm _ _).symm

def reaction (dom cod s : Key) (rule : Node) : E Reaction := do
  let .call "on" (.call trigger params :: body) := rule
    | throw "expected on(Reply(fields), Commands...)"
  if body.isEmpty then throw "empty reaction"
  let fields ← tailFields cod (← tagOf cod trigger) s
  unless params.length == fields.length do throw "wrong response arity"
  let names ← params.mapM fun
    | .call x [] => pure x
    | _ => throw "expected payload binder"
  unique "response binder" ("_" :: names)
  let mut used := []
  let mut actions := []
  for cmd in body do
    let .call name args := cmd
    let types ← tailFields dom (← tagOf dom name) s
    unless types.length == args.length do throw s!"{name}: wrong request arity"
    let mut slots := []
    for (a,t) in args.zip types do
      let .call x [] := a | throw "expected payload reference"
      let i := names.idxOf x
      unless fields[i]? == some t do throw s!"{x}: unknown or incompatible payload"
      slots := i :: slots
      used := i :: used
    actions := ⟨name,slots.reverse⟩ :: actions
  unless usesAll used fields.length do
    throw "each response field must be transferred exactly once"
  return ⟨trigger,actions.reverse⟩

structure Driver (p : UK35.Bridge.Project) where
  name : String
  op : UK4.Program p
  state : Key
  rules : List Reaction

namespace Driver
variable {p : UK35.Bridge.Project}
def dom (d : Driver p) := d.op.op.input
def cod (d : Driver p) := d.op.op.output
end Driver

def prepare (p : UK35.Bridge.Project) (sig : Signature) (d : Definition) : E (Driver p) := do
  let .calls (.call "thread" (.call x [] :: .call fn [] :: rules)) := d.body
    | throw "expected thread(input, operation, ...)"
  unless x == d.arg && x != fn do throw "ambiguous or missing thread input"
  let op ← UK4.prepare p fn
  let (dom,cod) := (op.op.input,op.op.output)
  let .call "Batch" [a] := sig.input | throw "expected Batch(Request)"
  let .call "Batch" [b] := sig.output | throw "expected Batch(Result)"
  unless (← key dom.owner p.source.families a) == dom &&
      (← key cod.owner p.source.families b) == cod do throw "incompatible batch signature"
  let s ← shape dom cod
  let rs ← rules.mapM (reaction dom cod s)
  unique "reaction" (rs.map (·.trigger))
  if !rs.isEmpty && cod.root.ctors.contains "Handled" then
    throw "Handled is reserved for transferred responses"
  return ⟨sig.fn,op,s,rs⟩

structure Request where
  name : String
  args : List UK2.Expr

-- Inputs are checked against their exact field keys, before any action runs.
def input {p} (d : Driver p) (src : String) : E (UK2.Expr × List Request) := do
  let .call "Batch" (initial :: xs) ← (ws *> nodeP <* eof).run src
    | throw "expected Batch(initial, operations...)"
  let tree := UK35.Pipeline.encode [] 256
  let s ← tree d.state initial
  let cmds ← xs.mapM fun (.call name args) => do
    let ts ← tailFields d.dom (← tagOf d.dom name) d.state
    unless ts.length == args.length do throw s!"{name}: wrong arity"
    return Request.mk name (← (ts.zip args).mapM fun (t,x) => tree t x)
  return (s,cmds)

-- The source syntax has only live fields, so a result is again a term. The
-- next call checks its type, a missing field could not pass unnoticed.
def quote : View → E UK2.Expr
  | .node k j xs => return .intro k j (← xs.mapM quote)
  | .pair _ => throw "expected constructor"

-- A reply carries only its payload, never the state. It keeps the call that
-- produced it, whose result `UK4.Agreement.executeDenotes` relates to UK.
structure Reply {p} (d : Driver p) (fuel : Nat) where
  name : String
  tag : Tag d.cod.root.decl
  args : List View
  call : ∃ x s, d.op.execute x fuel = .ok (.node d.cod.label tag.val (s::args))

def step {p} (d : Driver p) (fuel : Nat) (s : UK2.Expr) (c : Request) :
    E (UK2.Expr × Reply d fuel) := do
  let j ← tagOf d.dom c.name
  let x := UK2.Expr.intro d.dom.label j.val (s::c.args)
  match e : d.op.execute x fuel with
  | .error err => throw err
  | .ok (.node k i (t::args)) =>
    if h : k = d.cod.label ∧ i < d.cod.root.decl.shape.rows.length then
      let some name := d.cod.root.ctors[i]? | throw "missing response tag"
      return (← quote t,⟨name,⟨i,h.2⟩,args,x,t,by rw [e]; simp only [h.1]⟩)
    throw "wrong result family"
  | .ok _ => throw "missing successor"

def follow (r : Reaction) (args : List View) : E (List Request) :=
  r.actions.mapM fun a => do
    let args ← a.slots.mapM fun i => do
      let some x := args[i]? | throw "missing payload"
      quote x
    return ⟨a.name,args⟩

-- A handled reply leaves its tag only. Its payload went into new requests.
inductive Entry {p} (d : Driver p) (fuel : Nat) where
  | reply (r : Reply d fuel)
  | handled (name : String)

-- Newest entry first.
def run {p} (d : Driver p) (fuel : Nat) (s : UK2.Expr) (xs : List Request) :
    E (UK2.Expr × List (Entry d fuel)) := do
  let mut state := s
  let mut log := []
  for c in xs do
    let (t,y) ← step d fuel state c
    state := t
    let some rule := d.rules.find? (·.trigger == y.name) | log := .reply y :: log; continue
    log := .handled y.name :: log
    for cmd in ← follow rule y.args do
      let (u,z) ← step d fuel state cmd
      state := u
      log := .reply z :: log
  return (state,log)

def Entry.render {p} {d : Driver p} {fuel : Nat} : Entry d fuel → E String
  | .handled name => return s!"Handled({name})"
  | .reply r => do
    let ts ← tailFields d.cod r.tag d.state
    unless ts.length == r.args.length do throw "unexpected response field"
    if ts.isEmpty then return r.name
    let args ← (ts.zip r.args).mapM fun (t,x) => UK4.render 256 t x
    return r.name ++ "(" ++ String.intercalate ", " args ++ ")"

-- `fuel` bounds each call. The number of calls is fixed by the input.
def invoke {p} (d : Driver p) (arg : String) (fuel := 2048) : E String := do
  let (s,xs) ← input d arg
  let (t,log) ← run d fuel s xs
  let final ← UK4.render 256 d.state (← UK25.payload p.env 256 t)
  return "Batch(" ++ String.intercalate ", " (final :: (← log.reverse.mapM Entry.render)) ++ ")"

def lifted (f : Rows.File) (sig : Signature) : Bool :=
  !f.types.any (·.name == "Batch") && match sig.input with
    | .call "Batch" _ => true
    | _ => false

def compile (f : Rows.File) : E ((p : UK35.Bridge.Project) × List (Driver p)) := do
  let (ss,normal) := f.signatures.partition (lifted f)
  let _ ← Rows.declarations f
  let names := ss.map (·.fn)
  let (batch,ds) := f.definitions.partition fun d => names.contains d.fn
  let p ← UK35.Bridge.compile {f with signatures := normal, definitions := ds}
  let drivers ← ss.mapM fun sig => do
    let some d := batch.find? (·.fn == sig.fn) | throw s!"missing {sig.fn}"
    prepare p sig d
  return ⟨p,drivers⟩

def process (cmd : String) (f : Rows.File) (args : List String)
    (selected : Option String := none) : E String := do
  unless f.signatures.any (lifted f) do return ← Execute.process cmd f args selected
  let ⟨p,ds⟩ ← compile f
  if let some e := selected then
    unless f.exports.contains e do throw s!"unknown entry {e}"
  match cmd,args with
  | "check",[] | "build",[] =>
    return s!"{if cmd == "check" then "checked" else "built"} Spec.{f.spec} Impl.{f.impl} entries {f.exports}"
  | "run",_ =>
    let (name,arg) ← match selected,args with
      | none,[n,x] => pure (n,x)
      | some n,[x] => pure (n,x)
      | none,[x] => do
        let [d] := ds | throw "select a batch function"
        pure (d.name,x)
      | _,_ => throw "expected [entry] Batch(initial, operations...)"
    if let some d := ds.find? (·.name == name) then invoke d arg
    else UK4.Agreement.direct (← UK4.prepare p name) arg
  | _,_ => throw "expected check, build or run"

end YutaLang.Thread
