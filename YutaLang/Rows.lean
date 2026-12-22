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

structure File where
  spec : String
  impl : String
  types : List DataDecl
  fn : String
  input : Node
  output : Node
  kind : Kind
  arms : List Arm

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

private def fileP : Parser File := do
  let spec ← header
  let types ← many dataP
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
  sym "}"
  kw "Impl"
  let impl ← nameP
  sym ":"
  kw "Spec"
  sym "."
  unless (← nameP) == spec do fail s!"expected Spec.{spec}"
  sym "{"
  kw "fn"
  unless (← nameP) == fn do fail s!"expected fn {fn}"
  sym "("
  let arg ← nameP
  sym ")"
  sym "{"
  let k ← (kw "case" *> pure Kind.inspect) <|> (kw "fold" *> pure Kind.fold)
  unless (← nameP) == arg do fail s!"expected scrutinee {arg}"
  sym "{"
  let arms ← many armP
  sym "}"
  sym "}"
  sym "}"
  return ⟨spec,impl,types.toList,fn,dom,cod,k,arms.toList⟩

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

def layout (f : File) : E Layout := do
  let fs ← f.types.mapM declare
  unique "type or constructor name" (fs.flatMap Family.names)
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

private def diagnostic (f : File) (name err : String) : String := Id.run do
  let location := f.fn ++ "/" ++ name
  if err == reprStr (YutaCheck.Issue.rejected .budget) then
    if let some a := f.arms.find? (·.name == name) then
      let issues := a.vars.filterMap fun x =>
        let count := occurrences x a.body
        if count == 1 then none else some s!"{x} used {count} times"
      if !issues.isEmpty then
        return s!"{location}: each linear field must be used once ({String.intercalate ", " issues})"
  if err == reprStr YutaCheck.Issue.unknown then
    return s!"{location}: undecided (checking budget exhausted)"
  return s!"{location}: {err}"

def compileFile (fuel : Nat) (f : File) : E Checked := do
  let l ← layout f
  let t ← mkTask l f.kind
  let src ← armsFor l t f.arms
  let tab ← prepareNamed fuel t src fun j e =>
    diagnostic f (l.root.ctors[j.val]?.getD "?") e
  return ⟨l,t,tab⟩

def execute (fuel : Nat) (p : Checked) (arg : String) : E String := do
  let tree ← (ws *> nodeP <* eof).run arg
  let l := p.layout
  let term ← lower [] l.names (width (l.root.decl::l.ds)) (← expand l [] tree)
  let pay := supply fuel l.root.decl l.ds
  let input ← (produce fuel p.task pay.2 term).mapError fun e => s!"input: {e}"
  let v ← pipeline input p.table fuel
  render l fuel l.result v

def process (cmd : String) (f : File) (args : List String) : E String := do
  let p ← compileFile 256 f
  let label := s!"Spec.{f.spec} Impl.{f.impl} entry {f.fn}"
  match cmd,args with
  | "run",[arg] => execute 256 p arg
  | "run",_ => throw "expected one constructor expression"
  | "check",[] => return s!"checked {label}"
  | "build",[] => return s!"built {label}"
  | _,_ => throw "expected check, build or run"

end YutaLang.Rows
