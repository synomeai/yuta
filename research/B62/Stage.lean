import YutaLang.Certified
import YutaLang.Execute

/- Thread a single linear state through an input sequence. Batch is a
   boundary view over a checked stage, not a new kernel type constructor. -/
namespace B62.Stage
open YutaLang YutaLang.Rows YutaCore YutaUsage YutaRun.Direct YutaRun.Direct.Elim
open Std.Internal.Parsec Std.Internal.Parsec.String

namespace Frame
def lin := Mode.pass .linear
def pair (s r : Term n) : Term n := .sigma lin lin s (wk r)
-- S H R, acc : S ⊗ H, action : S ⊸ S ⊗ R
def ctx : Ctx 5 :=
  .bind (.bind (.bind (.bind (.bind .nil .index (.univ 0)) .index (.univ 0))
    .index (.univ 0)) lin (pair (.var 2) (.var 1))) lin
    (.pi .once lin (.var 3) (pair (.var 4) (.var 2)))
def out : Term 5 := pair (.var 4) (pair (.var 2) (.var 3))

def expand (state : Term 7) (reply history : Term 9) : Term 5 :=
  .split (.var 1) (wk out)
    (.split (.app (.var 2) state) (wk (wk (wk out)))
      (.pack (wk (wk (wk (wk out)))) (.var 1)
        (.pack (pair (.var 6) (.var 7)) reply history)))

def term := expand (.var 1) (.var 0) (.var 2)
def compile (t : Term 5) : E YutaRun.Code := do
  let p ← (YutaKernel.check 2 ⟨ctx,out⟩ t).mapError reprStr
  let some code := YutaRun.emit p.val | throw "thread has no execution plan"
  return code

-- Only the application crosses the checked Stage boundary. Evaluate the
-- continuation using precisely the slots of the emitted split.
def tailCode (c : YutaRun.Code) : E YutaRun.Code := do
  let .split (.slot 1) (.split (.app (.slot 2) (.slot 1)) k) := c
    | throw "invalid linear call boundary"
  return k
end Frame

abbrev V := YutaRun.Value
def tagOf (k : Key) (name : String) : E (Tag k.root.decl) := do
  let n := k.root.ctors.idxOf name
  if h : n < k.root.decl.shape.rows.length then return ⟨n,h⟩
  throw s!"{k.label}: unknown constructor {name}"

def tailFields (k : Key) (j : Tag k.root.decl) (state : Key) : E (List Key) := do
  let s::rest ← k.fields j | throw s!"{k.label}: missing state"
  unless s == state do throw s!"expected state {state.label}, got {s.label}"
  return rest

def shape (op : Stage) : E Key := do
  let some first := op.dom.root.ctors.head? | throw "empty request type"
  let s::_ ← op.dom.fields (← tagOf op.dom first) | throw "missing state field"
  for k in [op.dom,op.cod] do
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

def reaction (op : Stage) (s : Key) (rule : Node) : E Reaction := do
  let .call "on" (.call trigger params :: body) := rule
    | throw "expected on(Reply(fields), Commands...)"
  if body.isEmpty then throw "empty reaction"
  let fields ← tailFields op.cod (← tagOf op.cod trigger) s
  unless params.length == fields.length do throw "wrong response arity"
  let names ← params.mapM fun
    | .call x [] => pure x
    | _ => throw "expected payload binder"
  unique "response binder" ("_" :: names)
  let mut used := []
  let mut actions := []
  for cmd in body do
    let .call name args := cmd
    let types ← tailFields op.dom (← tagOf op.dom name) s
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

structure Driver where
  name : String
  op : Stage
  state : Key
  rules : List Reaction
  code : YutaRun.Code

def prepare (p : Project) (sig : Signature) (d : Definition) (code : YutaRun.Code) :
    E Driver := do
  let .calls (.call "thread" (.call x [] :: .call fn [] :: rules)) := d.body
    | throw "expected thread(input, operation, ...)"
  unless x == d.arg && x != fn do throw "ambiguous or missing thread input"
  let op ← lookup p.library fn
  let .call "Batch" [a] := sig.input | throw "expected Batch(Request)"
  let .call "Batch" [b] := sig.output | throw "expected Batch(Result)"
  unless (← key op.dom.owner p.families a) == op.dom &&
      (← key op.cod.owner p.families b) == op.cod do throw "incompatible batch signature"
  let s ← shape op
  let rs ← rules.mapM (reaction op s)
  unique "reaction" (rs.map (·.trigger))
  if !rs.isEmpty && op.cod.root.ctors.contains "Handled" then
    throw "Handled is reserved for transferred responses"
  return ⟨sig.fn,op,s,rs,code⟩

-- Inputs are checked against their exact field keys, before any action runs.
-- Ordinary recursive inputs retain a proof for each child. Payloads cross
-- their own declaration boundary. Closed sums still use the existing checker.
def literalPlain (budget : Nat) : Nat → (k : Key) → Node → E (Seal k budget)
  | 0,_,_ => throw "batch field depth exceeded"
  | n+1,k,.call name xs => do
    if k.root.envelope.isSome then throw "expected plain family"
    let j ← tagOf k name
    let fs := row k.root.decl j
    unless fs.length == xs.length do throw s!"{name}: wrong arity"
    let fields ← (fs.zip xs).mapM fun (role,x) => do
      match role with
      | .child => return Piece.child (← literalPlain budget n k x)
      | .param =>
        let some a := k.arg | throw "missing type argument"
        return Piece.param (← literalPlain budget n ⟨k.owner,a,none⟩ x).val
    enclose j fields

def literal : Nat → Key → Node → E V
  | 0,_,_ => throw "batch field depth exceeded"
  | n+1,k,.call name xs => do
    if h : k.root.envelope = none then
      let s ← literalPlain 256 (n+1) k (.call name xs)
      return (← s.packet h).val
    let j ← tagOf k name
    let ts ← k.fields j
    unless ts.length == xs.length do throw s!"{name}: wrong arity"
    let vs ← (ts.zip xs).mapM fun (t,x) => literal n t x
    return (← certify k 256 (node k.root.decl j vs)).val

structure Request where
  name : String
  args : List V

def input (d : Driver) (src : String) : E (V × List Request) := do
  let .call "Batch" (initial :: xs) ← (ws *> nodeP <* eof).run src
    | throw "expected Batch(initial, operations...)"
  let s ← literal 256 d.state initial
  let cmds ← xs.mapM fun (.call name args) => do
    let ts ← tailFields d.op.dom (← tagOf d.op.dom name) d.state
    unless ts.length == args.length do throw s!"{name}: wrong arity"
    return Request.mk name (← (ts.zip args).mapM fun (t,x) => literal 256 t x)
  return (s,cmds)

-- Keep the checker's witness for the exact response layout. The proof
-- retains no reference to the state in the emitted history.
structure Reply (k : Key) where
  name : String
  args : List V
  typed : ∃ (j : Tag k.root.decl) (s : V),
    k.root.ctors[j.val]? = some name ∧ k.Valid (node k.root.decl j (s::args))

def step (d : Driver) (s : V) (c : Request) : Execution (V × Reply d.op.cod) := do
  let j ← tagOf d.op.dom c.name
  let x ← certify d.op.dom 256 (node d.op.dom.root.decl j (s::c.args))
  let y ← d.op.call x
  match e : unpack d.op.cod.root.decl y.val with
  | .error err => throw err
  | .ok (_,[]) => throw "missing successor"
  | .ok (i,t::args) =>
    match f : d.op.cod.root.ctors[i.val]? with
    | none => throw "missing response tag"
    | some name =>
      return (t,⟨name,args,i,t,f,by rw [← (unpack_sound e).1]; exact y.property⟩)

def follow {k : Key} (r : Reaction) (y : Reply k) : E (List Request) :=
  r.actions.mapM fun a => do
    let args ← a.slots.mapM fun i => do
      let some x := y.args[i]? | throw "missing payload"
      return x
    return ⟨a.name,args⟩

-- A reply carries only its payload. The state is never stored in the log.
-- The tag selects the dependent layout; a handled reply leaves a tag only.
structure Mark where
  name : String
  moved : Bool

structure Acc where
  state : V
  history : V
  marks : List Mark

def keep (code : YutaRun.Code) (t h : V) (ms : List Mark) (m : Mark)
    (payload : List V) : E Acc := do
  let r := payload.foldr YutaRun.Value.pair (.atom .request 0)
  let .pair s log ← YutaRun.eval 16 [r,t,h] code | throw "invalid frame result"
  return ⟨s,log,m::ms⟩

def run (d : Driver) (s : V) (xs : List Request) : Execution Acc := do
  let mut a : Acc := ⟨s,.atom .left 0,[]⟩
  for c in xs do
    let (t,y) ← step d a.state c
    if let some rule := d.rules.find? (·.trigger == y.name) then
      let pending ← follow rule y
      a ← keep d.code t a.history a.marks ⟨y.name,true⟩ []
      for cmd in pending do
        let (u,z) ← step d a.state cmd
        a ← keep d.code u a.history a.marks ⟨z.name,false⟩ z.args
    else
      a ← keep d.code t a.history a.marks ⟨y.name,false⟩ y.args
  return a

def render (d : Driver) (a : Acc) : E String := do
  let mut h := a.history
  let mut replies := []
  for m in a.marks do
    let .pair r tail := h | throw "empty history"
    h := tail
    if m.moved then
      replies := ("Handled(" ++ m.name ++ ")") :: replies
    else
      let ts ← tailFields d.op.cod (← tagOf d.op.cod m.name) d.state
      let mut v := r
      let mut args := []
      for k in ts do
        let .pair x rest := v | throw "missing response field"
        args := (← display 256 k x)::args
        v := rest
      let .atom .request 0 := v | throw "unexpected response field"
      let suffix := if args.isEmpty then "" else "(" ++ String.intercalate ", " args.reverse ++ ")"
      replies := (m.name ++ suffix)::replies
  let .atom .left 0 := h | throw "extra history"
  return "Batch(" ++ String.intercalate ", " ((← display 256 d.state a.state)::replies) ++ ")"

def invoke (d : Driver) (arg : String) (budget := 65536) : E String := do
  let (s,xs) ← input d arg
  let (a,_) ← run d s xs budget
  render d a

def lifted (f : Rows.File) (sig : Signature) : Bool :=
  !f.types.any (·.name == "Batch") && match sig.input with
    | .call "Batch" _ => true
    | _ => false

def compileWith (f : Rows.File) (frameCode : Unit → E YutaRun.Code) : E (Rows.Project × List Driver) := do
  let (ss,normal) := f.signatures.partition (lifted f)
  let _ ← Rows.declarations f
  let names := ss.map (·.fn)
  let (batch,ds) := f.definitions.partition fun d => names.contains d.fn
  let p ← compileProject 256 {f with signatures := normal, definitions := ds}
  let code ← Frame.tailCode (← frameCode ())
  let drivers ← ss.mapM fun sig => do
    let some d := batch.find? (·.fn == sig.fn) | throw s!"missing {sig.fn}"
    prepare p sig d code
  return (p,drivers)

def compile (f : Rows.File) := compileWith f (fun _ => Frame.compile Frame.term)

def process (cmd : String) (f : Rows.File) (args : List String)
    (selected : Option String := none) : E String := do
  unless f.signatures.any (lifted f) do return ← Execute.process cmd f args selected
  let (p,ds) ← compile f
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
    else Rows.invoke 256 65536 p name arg
  | _,_ => throw "expected check, build or run"

end B62.Stage
