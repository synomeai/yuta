import YutaRun.Dispatch
import YutaRun.Boundary
import YutaLang.Lower
import YutaRun.Handoff

/-! A closed unary Spec/Impl over directly recursive families. No built-in
family names. Commands outside this grammar keep their existing parser. -/
namespace YutaLang.Rows
open YutaCore YutaRun.Direct YutaRun.Direct.Elim
open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Node where
  | call (name : String) (children : List Node)
  deriving Inhabited, Repr, BEq

structure DataDecl where
  name : String
  params : List String
  ctors : List Node

structure Arm where
  name : String
  vars : List String
  body : Node

structure Signature where
  fn : String
  input : Node
  output : Node

inductive Body where
  | branches (kind : Kind) (arms : List Arm)
  | calls (expr : Node)

structure Definition where
  fn : String
  arg : String
  body : Body

structure File where
  spec : String
  impl : String
  types : List DataDecl
  signatures : List Signature
  definitions : List Definition

private def nameP : Parser String := do
  let x ← ident
  if ["inductive","case","fold"].contains x then fail s!"reserved {x}"
  return x

private partial def nodeP : Parser Node := do
  let name ← nameP
  return .call name (← args nodeP)

private def dataP : Parser DataDecl := do
  kw "inductive"
  let name ← nameP
  let ps ← args nameP
  sym "{"
  let cs ← many (nodeP <* sym ";")
  sym "}"
  return ⟨name,ps,cs.toList⟩

private def armP : Parser Arm := do
  let name ← nameP
  let vars ← args nameP
  sym "=>"
  let t ← nodeP
  sym ";"
  return ⟨name,vars,t⟩

private def header : Parser String := kw "Spec" *> nameP <* sym "{"

def recognizes (src : String) : Bool :=
  (ws *> header *> kw "inductive").run src |>.isOk

private def signatureP : Parser Signature := do
  kw "fn"
  kw "reuse"
  let fn ← nameP
  sym "("
  kw "linear"
  let _ ← nameP
  sym ":"
  let dom ← nodeP
  sym ")"
  sym ":"
  let cod ← nodeP
  sym ";"
  return ⟨fn,dom,cod⟩

private def definitionP : Parser Definition := do
  kw "fn"
  let fn ← nameP
  sym "("
  let arg ← nameP
  sym ")"
  sym "{"
  let k ← optional ((kw "case" *> pure Kind.inspect) <|> (kw "fold" *> pure Kind.fold))
  let body ← match k with
    | some kind => do
      unless (← nameP) == arg do fail s!"expected scrutinee {arg}"
      sym "{"
      let arms ← many armP
      sym "}"
      pure (Body.branches kind arms.toList)
    | none => do pure (Body.calls (← nodeP))
  sym "}"
  return ⟨fn,arg,body⟩

private def fileP : Parser File := do
  let spec ← header
  let types ← many dataP
  let sigs ← many signatureP
  sym "}"
  kw "Impl"
  let impl ← nameP
  sym ":"
  kw "Spec"
  sym "."
  unless (← nameP) == spec do fail s!"expected Spec.{spec}"
  sym "{"
  let defs ← many definitionP
  sym "}"
  return ⟨spec,impl,types.toList,sigs.toList,defs.toList⟩

def parseRows (src : String) : E File :=
  match (ws *> fileP <* eof) ⟨src,src.startPos⟩ with
  | .success _ f => .ok f
  | .error it e =>
    let lines := (it.1.sliceTo it.2).toString.splitOn "\n"
    .error s!"{lines.length}:{(lines.getLast?.getD "").length+1}: {e}"

structure Family where
  name : String
  ctors : List String
  decl : Decl

def Family.names (f : Family) := f.ctors ++ [f.name]

def declare (dt : DataDecl) : E Family := do
  if dt.params.length > 1 || dt.params.contains dt.name then
    throw s!"{dt.name}: expected zero or one distinct type parameter"
  let self := Node.call dt.name (dt.params.map fun a => .call a [])
  let mut rows := []
  let mut names := []
  for ctor in dt.ctors do
    let .call name fields := ctor
    let bs ← fields.mapM fun x => do
      if x == self then return YutaRun.Direct.Field.child
      if dt.params.any (fun a => x == .call a []) then return YutaRun.Direct.Field.param
      throw s!"{name}: field must be the parameter or a direct child of {dt.name}"
    rows := bs::rows
    names := name::names
  let d ← (YutaRun.Direct.check ⟨!dt.params.isEmpty,rows.reverse⟩).mapError
    fun e => s!"{dt.name}: {e}"
  return ⟨dt.name,names.reverse,d⟩

def findFamily (fs : List Family) (x : String) : E Family := do
  let some f := fs.find? (·.name == x) | throw s!"unknown type {x}"
  return f

def resolveType (fs : List Family) (x : Node) : E (Family × Option Family) := do
  let .call name ps := x
  let f ← findFamily fs name
  match f.decl.shape.parameter,ps with
  | false,[] => return (f,none)
  | true,[.call p []] =>
    let a ← findFamily fs p
    if a.decl.shape.parameter then throw s!"{p}: expected a closed, nullary parameter type"
    return (f,some a)
  | _,_ => throw s!"{name}: wrong type arguments"

-- Every family contributes constructors in declaration order followed
-- by its abstract head. Input and payload are installed first.
structure Layout where
  root : Family
  rest : List Family
  param : Option String
  result : Family

def Layout.ds (l : Layout) := l.rest.map (·.decl)
def Layout.names (l : Layout) := (l.root::l.rest).flatMap Family.names

def layout (fs : List Family) (f : Signature) : E Layout := do
  let (root,a) ← resolveType fs f.input
  let (result,b) ← resolveType fs f.output
  let p := (a <|> b).map (·.name)
  if let some y := b then
    unless p == some y.name do throw "input and output require different type arguments"
  let rest := fs.filter fun x => x.name != root.name && some x.name != p
  let first := (a <|> b).toList.filter (·.name != root.name)
  return ⟨root,first ++ rest,p,result⟩

def argType (l : Layout) : Expr :=
  match l.param with | some p => .ref p | none => .univ 0

-- Constructor names are elaborated to ordinary applications. The first
-- argument is an erased type argument (a fixed trigger for nullary types).
partial def expand (l : Layout) (locals : List String) : Node → E Expr
  | .call name xs => do
    if locals.contains name then
      unless xs.isEmpty do throw s!"{name}: a field is not a constructor"
      return .ref name
    let some f := (l.root::l.rest).find? (·.ctors.contains name)
      | throw s!"unknown constructor or field {name}"
    let some row := f.decl.shape.rows[f.ctors.idxOf name]? | throw "invalid declaration"
    unless row.length == xs.length do throw s!"{name}: expected {row.length} fields"
    let a := if f.decl.shape.parameter then argType l else Expr.univ 0
    return (← xs.mapM (expand l locals)).foldl Expr.app (.app (.ref name) a)

def mkTask (l : Layout) (k : Kind) : E (Task l.root.decl l.ds) := do
  let n := width (l.root.decl::l.ds)
  let a ← lower [] l.names n (argType l)
  let res := Expr.ref l.result.name
  let b ← lower [] l.names n (if l.result.decl.shape.parameter then .app res (argType l) else res)
  return .constant k a b

def armsFor (l : Layout) (t : Task l.root.decl l.ds) (arms : List Arm) : E (Source t) := do
  unique "branch" (arms.map (·.name))
  for a in arms do
    unless l.root.ctors.contains a.name do throw s!"unknown branch {a.name}"
  collect (B := fun j => Term (localCtx t j).n) fun j => do
    let some name := l.root.ctors[j.val]? | throw "invalid tag"
    let some a := arms.find? (·.name == name) | throw s!"missing branch {name}"
    unique s!"field in {name}" a.vars
    if a.vars.any l.names.contains then throw s!"{name}: field shadows a declaration"
    let bs := row l.root.decl j
    unless a.vars.length == bs.length do throw s!"{name}: expected {bs.length} fields"
    let names := (a.vars.zip bs).foldl (fun env (x,b) =>
      if t.kind == .fold && b == .child then x::""::env else x::env) l.names
    let g := localCtx t j
    unless names.length == g.n do throw "branch layout mismatch"
    let body ← lower [] names g.n (← expand l a.vars a.body)
    return body


open YutaRun (Value)
def render (l : Layout) : Nat → Family → Value → E String
  | 0,_,_ => throw "output depth exhausted"
  | k+1,f,v => do
    let (j,xs) ← unpack f.decl v
    let some name := f.ctors[j.val]? | throw "invalid result tag"
    if xs.isEmpty then return name
    let ys ← ((row f.decl j).zip xs).mapM fun (b,x) => do
      match b with
      | .child => render l k f x
      | .param =>
        let some p := l.param | throw "missing parameter interpretation"
        render l k (← findFamily (l.root::l.rest) p) x
    return name ++ "(" ++ String.intercalate ", " ys ++ ")"

-- The input payload, when present, is the first declaration behind the
-- input. Its (nullary) constructor spines are certified in the same frame.
def supply (fuel : Nat) (d : Decl) : (ds : List Decl) →
    (P : Value → Prop) × Supply (frame (d::ds)) P
  | [] => ⟨_,noFields _⟩
  | p::ps => ⟨_,derive ((first p ps).weaken d) (noFields _) fuel⟩

structure Checked where
  layout : Layout
  task : Task layout.root.decl layout.ds
  table : Table task

-- Explanatory counts for this first-order grammar only. They never
-- decide acceptance: the typed branch checker is authoritative.
private partial def occurrences (v : String) : Node → Nat
  | .call x xs => xs.foldl (fun n a => n + occurrences v a) (if x == v then 1 else 0)

private def diagnostic (fn : String) (arms : List Arm) (name err : String) : String := Id.run do
  let location := fn ++ "/" ++ name
  if err == reprStr (YutaCheck.Issue.rejected .budget) then
    if let some a := arms.find? (·.name == name) then
      let issues := a.vars.filterMap fun x =>
        let count := occurrences x a.body
        if count == 1 then none else some s!"{x} used {count} times"
      if !issues.isEmpty then
        return s!"{location}: each linear field must be used once ({String.intercalate ", " issues})"
  if err == reprStr YutaCheck.Issue.unknown then
    return s!"{location}: undecided (checking budget exhausted)"
  return s!"{location}: {err}"

private def branches (fuel : Nat) (l : Layout) (fn : String) (kind : Kind)
    (arms : List Arm) : E Checked := do
  let t ← mkTask l kind
  let src ← armsFor l t arms
  let tab ← prepareNamed fuel t src fun j e =>
    diagnostic fn arms (l.root.ctors[j.val]?.getD "?") e
  return ⟨l,t,tab⟩

private def declarations (f : File) : E (List Family) := do
  let fs ← f.types.mapM declare
  let names := f.signatures.map (·.fn)
  if names.isEmpty then throw "missing function signature"
  unique "declaration" (fs.flatMap Family.names ++ names)
  unique "implementation" (f.definitions.map (·.fn))
  for d in f.definitions do
    unless names.contains d.fn do throw s!"undeclared function {d.fn}"
    if names.contains d.arg || (fs.flatMap Family.names).contains d.arg then
      throw s!"{d.fn}: argument shadows a declaration"
  return fs

-- Single-table access for the raw handoff comparison in CallBoundary.
def compileFile (fuel : Nat) (f : File) : E Checked := do
  let fs ← declarations f
  let [s] := f.signatures | throw "expected one signature"
  let [⟨_,_,.branches k arms⟩] := f.definitions | throw "expected one branch table"
  branches fuel (← layout fs s) s.fn k arms

def execute (fuel : Nat) (p : Checked) (arg : String) : E String := do
  let tree ← (ws *> nodeP <* eof).run arg
  let l := p.layout
  let term ← lower [] l.names (width (l.root.decl::l.ds)) (← expand l [] tree)
  let pay := supply fuel l.root.decl l.ds
  let input ← (produce fuel p.task pay.2 term).mapError fun e => s!"input: {e}"
  let v ← pipeline input p.table fuel
  render l fuel l.result v

deriving instance DecidableEq for Shape, Decl, Family

-- Identity is scoped to a closed Spec. Constructor order is part of the
-- representation. Positions in a particular VM frame are not.
structure Key where
  owner : String
  root : Family
  arg : Option Family
  deriving DecidableEq

def key (owner : String) (fs : List Family) (x : Node) : E Key := do
  let (r,a) ← resolveType fs x
  return ⟨owner,r,a⟩

def Key.payload (k : Key) (v : Value) : Prop :=
  match k.arg with
  | none => False
  | some a => Built a.decl (fun _ => False) v

def Packet (k : Key) := {v : Value // Built k.root.decl k.payload v}

def certify (k : Key) (fuel : Nat) (v : Value) : E (Packet k) := do
  let test := fun x => match k.arg with
    | none => false
    | some a => accepts a.decl (fun _ => false) fuel x
  have sound : ∀ x, test x = true → k.payload x := by
    intro x
    unfold test Key.payload
    cases k.arg with
    | none => simp
    | some a => exact accepts_sound (fun _ h => Bool.false_ne_true h) fuel x
  if h : accepts k.root.decl test fuel v then
    return ⟨v,accepts_sound sound fuel v h⟩
  throw s!"{k.root.name}: invalid representation or depth exhausted"

structure Stage where
  dom : Key
  cod : Key
  cost : Nat
  apply : Packet dom → E (Packet cod)

def Key.label (k : Key) : String :=
  k.owner ++ "." ++ k.root.name ++ (k.arg.map (fun a => "(" ++ a.name ++ ")")).getD ""

def connect (a b : Stage) : E Stage := do
  if h : a.cod = b.dom then
    return ⟨a.dom,b.cod,a.cost+b.cost,fun x => do
      let y ← a.apply x
      b.apply (h ▸ y)⟩
  throw s!"incompatible handoff {a.cod.label} → {b.dom.label} (type, parameter or layout)"

-- A single path ending in the bound input witnesses exactly one use.
private def calls (arg : String) (expr : Node) : E (List String) :=
  go expr []
where
  go : Node → List String → E (List String)
    | .call x [],acc => if x == arg then .ok acc else .error s!"expected linear input {arg}"
    | .call f [x],acc => go x (f::acc)
    | _,_ => .error "expected one linear argument"

structure Pending where
  name : String
  dom : Key
  cod : Key
  deps : List String

abbrev Library := List (String × Stage)

def lookup (lib : Library) (name : String) : E Stage := do
  let some s := lib.lookup name | throw s!"unknown function {name}"
  return s

-- Each closure references its callees. Cost counts dynamic calls, so a
-- short acyclic graph cannot silently request exponentially many calls.
private def link (lib : Library) (p : Pending) : E Stage := do
  let start : Stage := ⟨p.dom,p.dom,1,fun x => .ok x⟩
  let chain ← p.deps.foldlM (fun acc name => do
    connect acc (← lookup lib name)) start
  unless chain.cod = p.cod do throw s!"expected {p.cod.label}, found {chain.cod.label}"
  return chain

private def finish : Nat → Library → List Pending → E Library
  | _,lib,[] => .ok lib
  | 0,_,_ => .error "unresolved calls"
  | n+1,lib,ps => do
    let (ready,waiting) := ps.partition fun p =>
      p.deps.all fun name => (lib.lookup name).isSome
    if ready.isEmpty then throw s!"cyclic dependencies among {ps.map (·.name)}"
    let layer ← ready.mapM fun p => do
      let stage ← (link lib p).mapError fun e => s!"{p.name}: {e}"
      return (p.name,stage)
    finish n (layer ++ lib) waiting

structure Project where
  families : List Family
  library : Library

def compileProject (fuel : Nat) (f : File) : E Project := do
  let fs ← declarations f
  let mut lib := []
  let mut ps := []
  for s in f.signatures do
    let some d := f.definitions.find? (·.fn == s.fn) | throw s!"missing implementation {s.fn}"
    let a ← key f.spec fs s.input
    let b ← key f.spec fs s.output
    match d.body with
    | .branches k arms =>
      let p ← branches fuel (← layout fs s) s.fn k arms
      let stage : Stage := ⟨a,b,1,fun x => do
        let v ← YutaRun.Direct.Elim.run p.table fuel x.val
        certify b fuel v⟩
      lib := (s.fn,stage)::lib
    | .calls expr =>
      let deps ← calls d.arg expr
      for name in deps do
        unless f.signatures.any (·.fn == name) do throw s!"{s.fn}: unknown function {name}"
      ps := (⟨s.fn,a,b,deps⟩ : Pending)::ps
  return ⟨fs,← finish ps.length lib ps⟩

private def Key.ioLayout (k : Key) (fs : List Family) : Layout :=
  let rest := fs.filter fun x => x.name != k.root.name && some x.name != k.arg.map (·.name)
  ⟨k.root,k.arg.toList ++ rest,k.arg.map (·.name),k.root⟩

private def Key.inputSupply (k : Key) (fs : List Family) (fuel : Nat) :
    Supply (frame (k.root.decl::(k.ioLayout fs).ds)) k.payload := by
  cases k with
  | mk owner r arg =>
    cases arg with
    | none => exact noFields _
    | some a =>
      exact derive ((first a.decl _).weaken r.decl) (noFields _) fuel

private def evaluated {d : Decl} {ds : List Decl} {t : Task d ds} {P : Value → Prop}
    (input : Producer t P) (fuel : Nat) : E {v // Built d P v} :=
  match h : input.prog.run fuel with
  | .error e => .error e
  | .ok v =>
    have eq := YutaRun.Meaning.unique input.runs (YutaRun.Meaning.of_eval h)
    .ok ⟨v,eq ▸ input.built⟩

def invoke (fuel budget : Nat) (p : Project) (fn arg : String) : E String := do
  let s ← lookup p.library fn
  if s.cost > budget then throw s!"{fn}: call budget exceeded ({s.cost} > {budget})"
  let tree ← (ws *> nodeP <* eof).run arg
  let l := s.dom.ioLayout p.families
  let term ← lower [] l.names (width (l.root.decl::l.ds)) (← expand l [] tree)
  let pay := s.dom.inputSupply p.families fuel
  let task ← mkTask l .inspect
  let input ← (produce fuel task pay term).mapError fun e => s!"input: {e}"
  let x ← evaluated input fuel
  let y ← s.apply x
  render (s.cod.ioLayout p.families) fuel s.cod.root y.val

def process (cmd : String) (f : File) (args : List String)
    (selected : Option String := none) : E String := do
  let p ← compileProject 256 f
  if let some name := selected then
    let _ ← lookup p.library name
  let entry := selected <|> (if let [s] := f.signatures then some s.fn else none)
  let label := s!"Spec.{f.spec} Impl.{f.impl} " ++ match entry with
    | some name => s!"entry {name}"
    | none => s!"{p.library.length} functions"
  match cmd,args with
  | "run",[arg] =>
    let some name := entry | throw "select a function before the constructor expression"
    invoke 256 65536 p name arg
  | "run",[name,arg] =>
    if selected.isSome then throw "project entry already selected"
    invoke 256 65536 p name arg
  | "run",_ => throw "expected one constructor expression"
  | "check",[] => return s!"checked {label}"
  | "build",[] => return s!"built {label}"
  | _,_ => throw "expected check, build or run"

end YutaLang.Rows
