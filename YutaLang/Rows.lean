import YutaRun.Dispatch
import YutaRun.Boundary
import YutaLang.Lower
import YutaRun.Handoff

/-! A closed unary Spec/Impl over directly recursive families. No built-in
family names. Commands outside this grammar keep their existing parser. -/
namespace YutaLang.Rows
open YutaCore YutaUsage YutaRun.Direct YutaRun.Direct.Elim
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
  patterns : List Node
  body : Node

def Arm.vars (a : Arm) := a.patterns.map fun | .call n _ => n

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
  internalSigs : List Signature := []

def File.allSigs (f : File) := f.signatures ++ f.internalSigs
def File.exports (f : File) := f.signatures.map (·.fn)

def nameP : Parser String := do
  let x ← ident
  if ["inductive","case","fold"].contains x then fail s!"reserved {x}"
  return x

partial def nodeP : Parser Node := do
  let name ← nameP
  return .call name (← args nodeP)

def dataP : Parser DataDecl := do
  kw "inductive"
  let name ← nameP
  let ps ← args nameP
  sym "{"
  let cs ← many (nodeP <* sym ";")
  sym "}"
  return ⟨name,ps,cs.toList⟩

private def armP (rhs : Parser Node) : Parser Arm := do
  let name ← nameP
  let vars ← args nodeP
  sym "=>"
  let t ← rhs
  sym ";"
  return ⟨name,vars,t⟩

def header : Parser String := kw "Spec" *> nameP <* sym "{"

def recognizes (src : String) : Bool :=
  (ws *> header *> kw "inductive").run src |>.isOk

private def typedHead : Parser (Signature × String) := do
  kw "reuse"
  let fn ← nameP
  sym "("
  kw "linear"
  let arg ← nameP
  sym ":"
  let dom ← nodeP
  sym ")"
  sym ":"
  return (⟨fn,dom,← nodeP⟩,arg)

def signatureP : Parser Signature := do
  kw "fn"
  let (s,_) ← typedHead
  sym ";"
  return s

private def definitionWith (rhs : Parser Node) : Parser (Definition × Option Signature) := do
  kw "fn"
  let head ← optional typedHead
  let (fn,arg) ← match head with
    | some (s,arg) => pure (s.fn,arg)
    | none => do
      let fn ← nameP
      sym "("
      let arg ← nameP
      sym ")"
      pure (fn,arg)
  sym "{"
  let k ← optional ((kw "case" *> pure Kind.inspect) <|> (kw "fold" *> pure Kind.fold))
  let body ← match k with
    | some kind => do
      unless (← nameP) == arg do fail s!"expected scrutinee {arg}"
      sym "{"
      let arms ← many (armP rhs)
      sym "}"
      pure (Body.branches kind arms.toList)
    | none => do pure (Body.calls (← nodeP))
  sym "}"
  return (⟨fn,arg,body⟩,head.map Prod.fst)

def implementation (rhs : Parser Node) (spec impl : String) (types : List DataDecl)
    (sigs : List Signature) : Parser File := do
  sym "{"
  let ds := (← many (definitionWith rhs)).toList
  sym "}"
  return ⟨spec,impl,types,sigs,ds.map Prod.fst,ds.filterMap Prod.snd⟩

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
  implementation nodeP spec impl types.toList sigs.toList

def parseRows (src : String) : E File :=
  match (ws *> fileP <* eof) ⟨src,src.startPos⟩ with
  | .success _ f => .ok f
  | .error it e =>
    let lines := (it.1.sliceTo it.2).toString.splitOn "\n"
    .error s!"{lines.length}:{(lines.getLast?.getD "").length+1}: {e}"

structure Base where
  name : String
  ctors : List String
  decl : Decl

-- Preserve the entire layout of an earlier closed declaration. Forgetting
-- inner fields would accept a different type with the same selector.
inductive Atom where
  | mk (root : Base) (arg : Option Base) (rows : Option (List (List Atom)))

structure Family extends Base where
  envelope : Option (List (List Atom)) := none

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
  return ⟨⟨dt.name,names.reverse,d⟩,none⟩

def findFamily (fs : List Family) (x : String) : E Family := do
  let some f := fs.find? (·.name == x) | throw s!"unknown type {x}"
  return f

def resolveType (fs : List Family) (x : Node) : E (Family × Option Family) := do
  let .call name ps := x
  let f ← findFamily fs name
  match f.decl.shape.parameter && f.envelope.isNone,ps with
  | false,[] => return (f,none)
  | true,[.call p []] =>
    let a ← findFamily fs p
    if a.decl.shape.parameter || a.envelope.isSome then throw s!"{p}: expected a closed, nullary parameter type"
    return (f,some a)
  | _,_ => throw s!"{name}: wrong type arguments"

-- Closed sums may refer to earlier ordinary families. The Direct layout
-- supplies selectors only. Each field's actual type is retained separately.
def declareIn (fs : List Family) (dt : DataDecl) : E Family := do
  if !dt.params.isEmpty || dt.ctors.all (fun | .call _ xs => xs.all (· == .call dt.name [])) then return ← declare dt
  let rows ← dt.ctors.mapM fun | .call _ xs => xs.mapM fun x => do
    let (r,a) ← resolveType fs x
    return (⟨r.toBase,a.map (·.toBase),r.envelope⟩ : Atom)
  let d ← YutaRun.Direct.check ⟨true,rows.map fun xs => xs.map fun _ => .param⟩
  return ⟨⟨dt.name,dt.ctors.map (fun | .call n _ => n),d⟩,some rows⟩

def plain (fs : List Family) := fs.filter (·.envelope.isNone)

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
partial def occurrences (v : String) : Node → Nat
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

def declarations (f : File) : E (List Family) := do
  let fs ← f.types.foldlM (fun fs dt => do return fs ++ [← declareIn fs dt]) []
  let names := f.allSigs.map (·.fn)
  if f.signatures.isEmpty then throw "missing function signature"
  unique "declaration" ("_" :: (fs.flatMap Family.names ++ names))
  unique "implementation" (f.definitions.map (·.fn))
  for d in f.definitions do
    unless names.contains d.fn do throw s!"undeclared function {d.fn}"
    if d.arg == "_" || names.contains d.arg || (fs.flatMap Family.names).contains d.arg then
      throw s!"{d.fn}: argument shadows a declaration"
  return fs

-- Single-table access for the raw handoff comparison in CallBoundary.
def compileFile (fuel : Nat) (f : File) : E Checked := do
  let fs ← declarations f
  let [s] := f.allSigs | throw "expected one signature"
  let [⟨_,arg,.branches k arms⟩] := f.definitions | throw "expected one branch table"
  if fs.any (·.envelope.isSome) then throw "closed sums require compileProject"
  for arm in arms do
    for pat in arm.patterns do
      let .call x [] := pat | throw "nested patterns require compileProject"
      if x == "_" || x == arg then throw "invalid field"
  branches fuel (← layout fs s) s.fn k arms

def execute (fuel : Nat) (p : Checked) (arg : String) : E String := do
  let tree ← (ws *> nodeP <* eof).run arg
  let l := p.layout
  let term ← lower [] l.names (width (l.root.decl::l.ds)) (← expand l [] tree)
  let pay := supply fuel l.root.decl l.ds
  let input ← (produce fuel p.task pay.2 term).mapError fun e => s!"input: {e}"
  let v ← pipeline input p.table fuel
  render l fuel l.result v

deriving instance DecidableEq for Shape, Decl, Base
-- Nested families require structural equality down to every field.
namespace LayoutEq
mutual
def atomEq : (a b : Atom) → Decidable (a=b)
  | .mk x u xs,.mk y v ys => by
    rw [Atom.mk.injEq]
    letI := optEq xs ys
    infer_instance
def optEq : (a b : Option (List (List Atom))) → Decidable (a=b)
  | none,none => isTrue rfl
  | none,some _ | some _,none => isFalse (by intro h; contradiction)
  | some x,some y => by rw [Option.some.injEq]; exact rowsEq x y
def rowsEq : (a b : List (List Atom)) → Decidable (a=b)
  | [],[] => isTrue rfl
  | [],_::_ | _::_,[] => isFalse (by intro h; contradiction)
  | x::xs,y::ys => by
    rw [List.cons.injEq]
    letI := rowEq x y
    letI := rowsEq xs ys
    exact instDecidableAnd
def rowEq : (a b : List Atom) → Decidable (a=b)
  | [],[] => isTrue rfl
  | [],_::_ | _::_,[] => isFalse (by intro h; contradiction)
  | x::xs,y::ys => by
    rw [List.cons.injEq]
    letI := atomEq x y
    letI := rowEq xs ys
    exact instDecidableAnd
end
end LayoutEq
instance : DecidableEq Atom := LayoutEq.atomEq
deriving instance DecidableEq for Family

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

def Atom.asKey (a : Atom) (owner : String) : Key :=
  match a with | .mk root arg rows => ⟨owner,⟨root,rows⟩,arg.map (⟨·,none⟩)⟩

def Key.Basic (k : Key) := Built k.root.decl k.payload

mutual
inductive Key.Valid : Key → Value → Prop where
  | plain {k : Key} {v} : k.root.envelope = none → k.Basic v → Key.Valid k v
  | group {k : Key} {v rows fields} {j : Tag k.root.decl} {xs : List Value} :
      k.root.envelope = some rows → v = node k.root.decl j xs →
      rows[j.val]? = some fields → xs.length = (row k.root.decl j).length →
      Fits k.owner fields xs → Key.Valid k v
inductive Fits : String → List Atom → List Value → Prop where
  | nil {o} : Fits o [] []
  | cons {o a ts x xs} : Key.Valid (Atom.asKey a o) x → Fits o ts xs →
      Fits o (a::ts) (x::xs)
end

def Packet (k : Key) := {v : Value // k.Valid v}

private def basic (k : Key) (fuel : Nat) (v : Value) : E (PLift (k.Basic v)) := do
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
    return ⟨accepts_sound sound fuel v h⟩
  throw s!"{k.root.name}: invalid representation or depth exhausted"

private def certifyFields (owner : String) (go : (k : Key) → (v : Value) → E (PLift (k.Valid v))) :
    (as' : List Atom) → (xs : List Value) → E (PLift (Fits owner as' xs))
  | [],[] => .ok ⟨.nil⟩
  | a::ts,x::xs => do
    let head ← go (a.asKey owner) x
    let tail ← certifyFields owner go ts xs
    return ⟨.cons head.down tail.down⟩
  | _,_ => .error "field count mismatch"

private def validateAt (fuel : Nat) (k : Key) (v : Value) : E (PLift (k.Valid v)) := do
  match h : k.root.envelope with
  | none =>
    let b ← basic k fuel v
    return ⟨.plain h b.down⟩
  | some rows =>
    match e : unpack k.root.decl v with
    | .error msg => throw msg
    | .ok (j,xs) =>
      match f : rows[j.val]? with
      | none => throw "missing field types"
      | some fields =>
        let n+1 := fuel | throw "nested field depth exhausted"
        let ok ← certifyFields k.owner (validateAt n) fields xs
        have eq := unpack_sound e
        return ⟨.group (j := j) h eq.1 f eq.2 ok.down⟩
termination_by fuel

def certify (k : Key) (fuel : Nat) (v : Value) : E (Packet k) := do
  return ⟨v,(← validateAt fuel k v).down⟩

theorem certify_plain (k : Key) (fuel : Nat) (v : Value) (p : k.root.envelope = none) :
    (certify k fuel v).isOk = accepts k.root.decl (fun x => match k.arg with
      | none => false
      | some a => accepts a.decl (fun _ => false) fuel x) fuel v := by
  rcases k with ⟨owner,⟨root,env⟩,arg⟩
  change env = none at p
  subst env
  unfold certify
  rw [validateAt]
  simp only [basic, bind, Except.bind]
  by_cases h : accepts root.decl (fun x => match arg with
    | none => false
    | some a => accepts a.decl (fun _ => false) fuel x) fuel v = true <;> simp [h] <;> rfl

-- Charge the branches actually taken. Structural depth and VM depth
-- remain separate limits. Sharing a callee never resets this counter.
abbrev Execution := StateT Nat E

structure Stage where
  dom : Key
  cod : Key
  execute : Packet dom → Execution (Packet cod)

def Stage.call (s : Stage) (x : Packet s.dom) : Execution (Packet s.cod) := do
  let n+1 ← get | throw "call budget exceeded"
  set n
  s.execute x

def Key.label (k : Key) : String :=
  k.owner ++ "." ++ k.root.name ++ (k.arg.map (fun a => "(" ++ a.name ++ ")")).getD ""

def connect (a b : Stage) : E Stage := do
  if h : a.cod = b.dom then
    return ⟨a.dom,b.cod,fun x => do
      let y ← a.execute x
      b.call (h ▸ y)⟩
  throw s!"incompatible handoff {a.cod.label} → {b.dom.label} (type, parameter or layout)"

-- A single path ending in the bound input witnesses exactly one use.
def calls (arg : String) (expr : Node) : E (List String) :=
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
  let start : Stage := ⟨p.dom,p.dom,fun x => pure x⟩
  let chain ← p.deps.foldlM (fun acc name => do
    connect acc (← lookup lib name)) start
  unless chain.cod = p.cod do throw s!"expected {p.cod.label}, found {chain.cod.label}"
  return chain

structure Project where
  families : List Family
  library : Library

-- Attach a client to the exact stages checked by the receiver. Keep the
-- provider's names and closure environments, without recompiling its rows.
def Project.attach (p : Project) (owner : String) (s : Signature)
    (arg : String) (chain : List String) : E Project := do
  unique "client declaration" (["_",s.fn,arg] ++ p.library.map Prod.fst ++
    p.families.flatMap Family.names)
  let a ← key owner p.families s.input
  let b ← key owner p.families s.output
  let stage ← link p.library ⟨s.fn,a,b,chain⟩
  return {p with library := (s.fn,stage)::p.library}

def Key.fields (k : Key) (j : Tag k.root.decl) : E (List Key) := do
  if let some rows := k.root.envelope then
    let some fields := rows[j.val]? | throw "missing field types"
    return fields.map (·.asKey k.owner)
  (row k.root.decl j).mapM fun
    | .child => pure k
    | .param => do
      let some a := k.arg | throw "missing type argument"
      return ⟨k.owner,a,none⟩

def Key.expr (k : Key) : Expr :=
  match k.arg with
  | none => .ref k.root.name
  | some a => .app (.ref k.root.name) (.ref a.name)

-- Keep the ordinary family frame. Closed sums add abstract heads and
-- constructor slots with the precise type of each linear argument.
private structure Scope where
  n : Nat
  ctx : Ctx n
  names : List String
  values : List Value

private def Scope.add (g : Scope) (x : String) (m : Mode) (ty : Expr) : E Scope := do
  let a ← lower [] g.names g.n ty
  return ⟨_,.bind g.ctx m a,x::g.names,g.values⟩

private def makeScope (fuel : Nat) (fs : List Family) : E Scope := do
  let ds := (plain fs).map (·.decl)
  let mut g : Scope := ⟨_,scope ds,(plain fs).flatMap Family.names,frame ds⟩
  for f in fs do
    if let some rows := f.envelope then
      g ← g.add f.name .index (.univ 0)
      g := {g with values := .absent::g.values}
      for j in List.finRange f.decl.shape.rows.length do
        let some fields := rows[j.val]? | throw "missing row"
        let some name := f.ctors[j.val]? | throw "missing constructor"
        let body := fields.foldr (fun a t =>
          Expr.bind false .once YutaRun.Binary.lin "" (a.asKey "").expr t) (.ref f.name)
        g ← g.add name YutaRun.Binary.reuse (.bind false .many .index "" (.univ 1) body)
        g := {g with values := maker f.decl j :: g.values}
  let _ ← (YutaCheck.context fuel g.ctx).mapError reprStr
  return g

-- A function reference is resolved to the checked stage before checking
-- its argument. The same slot is used by lowering and execution.
private structure Context where
  base : Scope
  functions : Library

private def contextFor (base : Scope) (lib : Library) : E Context := do
  let mut g := base
  for (name,s) in lib.reverse do
    let ty := Expr.bind false .many YutaRun.Binary.lin "" s.dom.expr s.cod.expr
    g ← g.add name YutaRun.Binary.reuse ty
    g := {g with values := .absent::g.values}
  return ⟨g,lib⟩

private def expectKey (actual expected : Key) : E Unit := do
  unless actual = expected do
    throw s!"incompatible handoff {actual.label} → {expected.label} (type, parameter or layout)"

private partial def resolveExpr (lib : Library) (vars : List (String × Key))
    (k : Key) : Node → E Expr
  | .call name xs => do
    if let some ty := vars.lookup name then
      unless xs.isEmpty do throw "cannot apply a field"
      expectKey ty k
      return .ref name
    if let some f := lib.lookup name then
      let [x] := xs | throw s!"{name}: expected one linear argument"
      expectKey f.cod k
      return .app (.ref name) (← resolveExpr lib vars f.dom x)
    let i := k.root.ctors.idxOf name
    if h : i < k.root.decl.shape.rows.length then
      let fields ← k.fields ⟨i,h⟩
      unless fields.length == xs.length do throw s!"{name}: wrong arity"
      let args ← (fields.zip xs).mapM fun (a,x) => resolveExpr lib vars a x
      let p := match k.arg with | some a => Expr.ref a.name | none => Expr.univ 0
      return args.foldl Expr.app (.app (.ref name) p)
    throw s!"unknown constructor or field {name} for {k.label}"

-- Proof observations permit repeated indices, but no function calls.
-- Reuse the implementation's constructor, field and type resolution.
def checkConstructorExpr (vars : List (String × Key)) (k : Key) (t : Node) : E Unit := do
  let _ ← resolveExpr [] vars k t
  pure ()

-- Partition a checked first-order VM expression at external call slots.
-- Each cut appends one result to the frame. No substitution of source text
-- and no changes to the VM or its ordinary constructor representation.
private structure Cut where
  callee : Stage
  argument : YutaRun.Code

private def partitionCalls (start width : Nat) (lib : Library) :
    YutaRun.Code → StateT (Array Cut) E YutaRun.Code
  | .app f x => do
    if let .slot i := f then
      if start ≤ i then
        if let some (_,callee) := lib[i-start]? then
          let argument ← partitionCalls start width lib x
          let n := (← get).size
          modify (·.push ⟨callee,argument⟩)
          return .slot (width+n)
    return .app (← partitionCalls start width lib f) (← partitionCalls start width lib x)
  | .slot i => do
    if i ≥ width || (start ≤ i && i < start + lib.length) then
      throw "unexpected free function or invalid slot"
    return .slot i
  | .absent => pure .absent
  | _ => throw "expected a first-order expression"

private structure Leaf where
  code : YutaRun.Code
  cuts : Array Cut

private def Leaf.run (p : Leaf) (fuel : Nat) (env : List Value) : Execution Value := do
  let mut g := env
  for cut in p.cuts do
    let x ← YutaRun.eval fuel g cut.argument
    let y ← cut.callee.call (← certify cut.callee.dom fuel x)
    g := g ++ [y.val]
  YutaRun.eval fuel g p.code

structure CheckedRhs where
  n : Nat
  g : Ctx n
  term : Term n
  expected : Term n
  plan : {p // Accepted g term expected p}

private def checkedRhs (fuel : Nat) (ctx : Context) (vars : List (String × Key))
    (out : Key) (expr : Node) : E CheckedRhs := do
  let rhs ← resolveExpr ctx.functions vars out expr
  let g ← vars.foldlM (fun g (x,k) => g.add x YutaRun.Binary.lin k.expr) ctx.base
  let t ← lower [] g.names g.n rhs
  let a ← lower [] g.names g.n out.expr
  let p ← (YutaCheck.certify fuel g.ctx t a).mapError reprStr
  return ⟨g.n,g.ctx,t,a,p⟩

private def CheckedRhs.emit (ctx : Context) (rhs : CheckedRhs) : E Leaf := do
  let some c := YutaRun.emit rhs.plan.val | throw "no runtime projection"
  let (code,cuts) ← partitionCalls (rhs.n - ctx.base.n) rhs.n ctx.functions c #[]
  return ⟨code,cuts⟩

private def emitLeaf (fuel : Nat) (base : Scope) (vars : List (String × Key))
    (out : Key) (expr : Node) : E YutaRun.Code := do
  let rhs ← checkedRhs fuel ⟨base,[]⟩ vars out expr
  return (← rhs.emit ⟨base,[]⟩).code

-- Check alternative right-hand sides in isolation. Pattern coverage and
-- binding agreement are still checked by compileProject on a representative.
def checkResult (fuel : Nat) (fs : List Family) (vars : List (String × Key))
    (out : Key) (expr : Node) : E Unit := do
  let _ ← emitLeaf fuel (← makeScope fuel fs) vars out expr
  return ()

-- Under the current unary surface grammar a body is an open construction.
-- Every result retains its actual checked term and plan. A split's routes
-- determine BOTH the branch context and the runtime argument order.
inductive BodyTerm where
  | result (whole : Bool) (rhs : CheckedRhs)
  | bindField (next : BodyTerm)
  | elim (k : Key) (routes : Tag k.root.decl → List Bool)
      (arms : Tag k.root.decl → BodyTerm)

private structure Clause where
  pats : List Node
  bound : List (String × Key)
  body : Node

private def buildResult (fuel : Nat) (ctx : Context) (arg : String) (a b : Key)
    (vars : List (String × Key)) (whole : Bool) (expr : Node) : E BodyTerm := do
  let names := vars.map Prod.fst
  unique "pattern variable" (names.filter (· != "_"))
  if names.contains arg then throw "field shadows input"
  if whole && names.any (· != "_") then throw "returning the input requires _ for every field"
  if !whole && names.contains "_" then throw "cannot discard a linear field"
  return .result whole (← checkedRhs fuel ctx (if whole then [(arg,a)] else vars) b expr)

-- A recursive step changes the field's type to the result type. Nested
-- pattern splits are inspections, never further recursion requests.
private def buildPatterns (fuel : Nat) (ctx : Context) (d : Definition) (a b : Key)
    (arms : List Arm) : Nat → Kind → List Key → List Clause → E BodyTerm
  | 0,_,_,_ => .error "pattern budget exhausted"
  | _+1,_,[],cs => do
    let [c] := cs | throw "overlapping or missing branches"
    unless c.pats.isEmpty do throw "extra patterns"
    buildResult fuel ctx d.arg a b c.bound.reverse (occurrences d.arg c.body > 0) c.body
  | n+1,kind,k::ks,cs => do
    if cs.isEmpty then throw "missing branch"
    let mut binds := []
    let mut splits := []
    for c in cs do
      let .call name xs :: tail := c.pats | throw "missing pattern"
      if k.root.ctors.contains name then
        splits := (name,xs,{c with pats := tail})::splits
      else
        if !xs.isEmpty || ctx.base.names.contains name then throw s!"unexpected pattern {name}"
        binds := {c with pats := tail, bound := (name,k)::c.bound}::binds
    if splits.isEmpty then
      return .bindField (← buildPatterns fuel ctx d a b arms n .inspect ks binds)
    unless binds.isEmpty do throw "mixed variable and constructor patterns"
    let routes := fun j => (row k.root.decl j).map fun f => kind == .fold && f == .child
    let choices ← collect (n := k.root.decl.shape.rows.length) (B := fun _ => BodyTerm) fun j => do
      let some name := k.root.ctors[j.val]? | throw "unknown tag"
      let fields ← k.fields j
      unless fields.length == (routes j).length do throw "invalid field layout"
      let types := ((routes j).zip fields).map fun (down,t) => if down then b else t
      let mut sub := []
      for (x,xs,c) in splits do
        if name == x then
          unless xs.length == fields.length do throw s!"{name}: wrong pattern arity"
          sub := {c with pats := xs ++ c.pats}::sub
      if sub.isEmpty then throw s!"missing branch {name}"
      (buildPatterns fuel ctx d a b arms n .inspect (types ++ ks) sub).mapError fun e =>
        if kind == .fold then diagnostic d.fn arms name e else s!"{name}: {e}"
    return .elim k routes choices

private def buildTerm (fuel : Nat) (ctx : Context) (d : Definition) (a b : Key) : E BodyTerm := do
  match d.body with
  | .calls expr =>
    return .bindField (.result false (← checkedRhs fuel ctx [(d.arg,a)] b expr))
  | .branches kind arms =>
    if kind == .fold then
      if a.root.envelope.isSome then throw "use case for closed sums"
      unique "branch" (arms.map (·.name))
      for arm in arms do
        if occurrences d.arg arm.body > 0 then throw "original input unavailable in fold"
    -- buildPatterns inspects each recursive result at b, never at a.
    -- Nested inspections do not introduce additional recursive calls.
    let cs ← arms.mapM fun arm => do
      unless a.root.ctors.contains arm.name do throw s!"unknown branch {arm.name}"
      return (⟨[.call arm.name arm.patterns],[],arm.body⟩ : Clause)
    buildPatterns fuel ctx d a b arms fuel kind [a] cs

private abbrev Decision := Nat → Value → List Value → List Value → Execution Value

private def dispatch (k : Key) (routes : Tag k.root.decl → List Bool)
    (arms : Tag k.root.decl → Decision) : Decision
  | 0,_,_,_ => throw "structural depth exhausted"
  | n+1,original,todo,bound => do
    let v::vs := todo | throw "missing scrutinee"
    let (j,xs) ← unpack k.root.decl v
    unless xs.length == (routes j).length do throw "invalid field layout"
    let ys ← ((routes j).zip xs).mapM fun (down,x) => do
      if !YutaRun.Meaning.live x then throw "absent field"
      if down then dispatch k routes arms n x [x] [] else pure x
    arms j (n+1) original (ys ++ vs) bound

private def BodyTerm.emit (ctx : Context) : BodyTerm → E Decision
  | .result whole rhs => do
    let leaf ← rhs.emit ctx
    return fun fuel original todo bound => do
      unless todo.isEmpty do throw "unexpected fields"
      leaf.run fuel ((if whole then [original] else bound) ++ ctx.base.values)
  | .bindField next => do
    let go ← next.emit ctx
    return fun fuel original todo bound => do
      let v::vs := todo | throw "missing field"
      go fuel original vs (v::bound)
  | .elim k routes arms => do
    let choices ← collect (n := k.root.decl.shape.rows.length) (B := fun _ => Decision)
      fun j => (arms j).emit ctx
    return dispatch k routes choices


def display : Nat → Key → Value → E String
  | 0,_,_ => throw "output depth exhausted"
  | n+1,k,v => do
    let (j,xs) ← unpack k.root.decl v
    let some name := k.root.ctors[j.val]? | throw "unknown tag"
    if xs.isEmpty then return name
    let args ← ((← k.fields j).zip xs).mapM fun (t,x) => display n t x
    return name ++ "(" ++ String.intercalate ", " args ++ ")"

private partial def references (names : List String) : Node → List String
  | .call n xs => (if names.contains n then [n] else []) ++ xs.flatMap (references names)

-- Read-only observation of the same construction used by the executable.
-- A record is not an import certificate. There is no public path from a
-- user-supplied BodyTerm to a checked Stage.
structure Construction where
  name : String
  slots : List String
  dependencies : List String
  body : BodyTerm
  stage : Stage

private def buildStage (fuel : Nat) (ctx : Context) (term : BodyTerm) (a b : Key) : E Stage := do
  let run ← term.emit ctx
  return ⟨a,b,fun x => do
    let v ← run fuel x.val [x.val] []
    liftM (certify b fuel v)⟩

-- One table per elaboration. A dependency chooses both an executable
-- stage and the consumer's interpretation of that very same definition.
private structure Binding (α : Type) where
  stage : Stage
  view : α

def restrict (exports : List String) (env : List (String × α)) :=
  env.filter fun entry => exports.contains entry.1

theorem lookup_restrict (exports : List String) (env : List (String × α)) (name : String) :
    (restrict exports env).lookup name =
      if exports.contains name then env.lookup name else none := by
  induction env with
  | nil => simp [restrict]
  | cons a tail ih =>
    rcases a with ⟨x,v⟩
    unfold restrict at *
    by_cases h : name = x
    · subst x
      rw [List.filter_cons]; cases hx : exports.contains name <;> simp only [hx, Bool.false_eq_true, ite_false, ite_true, ih, List.lookup, beq_self_eq_true]
    · have ne : (name == x) = false := by simp [h]
      rw [List.filter_cons]; cases hx : exports.contains x <;> simp only [Bool.false_eq_true,
        ite_false, ite_true, ih, List.lookup, ne]

private def compileWith (fuel : Nat) (f : File) (init : β)
    (observe : β → Construction → β)
    (derive : Construction → List (String × α) → E α) :
    E (Project × β × List (String × α)) := do
  let mut acc := init
  let fs ← declarations f
  let names := f.allSigs.map (·.fn)
  let mut pending ← f.allSigs.mapM fun s => do
    let some d := f.definitions.find? (·.fn == s.fn) | throw s!"missing implementation {s.fn}"
    let a ← key f.spec fs s.input
    let b ← key f.spec fs s.output
    let deps ← match d.body with
      | .calls expr => pure (references names expr)
      | .branches _ arms => do
        for arm in arms do
          unless (arm.patterns.flatMap (references names)).isEmpty do
            throw s!"{s.fn}: field shadows a function"
        pure (arms.flatMap fun arm => references names arm.body)
    return (d,a,b,deps.eraseDups)
  let mut lib : List (String × Binding α) := []
  let base ← makeScope fuel fs
  for _ in [:names.length] do
    if pending.isEmpty then break
    let (ready,rest) := pending.partition fun (_,_,_,deps) =>
      deps.all fun name => (lib.lookup name).isSome
    if ready.isEmpty then throw s!"cyclic dependencies among {pending.map fun p => p.1.fn}"
    for (d,a,b,deps) in ready do
      let used ← deps.mapM fun name => do
        let some b := lib.lookup name | throw s!"missing dependency {name}"
        return (name,b)
      let ctx ← contextFor base (used.map fun (n,b) => (n,b.stage))
      let term ← (buildTerm fuel ctx d a b).mapError fun e =>
        if e.startsWith (d.fn ++ "/") then e else s!"{d.fn}: {e}"
      let stage ← buildStage fuel ctx term a b
      let c : Construction := ⟨d.fn,ctx.base.names,deps,term,stage⟩
      let view ← derive c (used.map fun (n,b) => (n,b.view))
      acc := observe acc c
      lib := (d.fn,⟨stage,view⟩)::lib
    pending := rest
  let visible := restrict f.exports lib
  return (⟨fs,visible.map fun (n,b) => (n,b.stage)⟩,acc,
    visible.map fun (n,b) => (n,b.view))

-- Only caller-selected source is accepted. No external stages or bindings.
def interpretProject (fuel : Nat) (f : File)
    (derive : Construction → List (String × α) → E α) : E (Project × List (String × α)) := do
  let (p,_,vs) ← compileWith fuel f () (fun _ _ => ()) derive
  return (p,vs)

def compileProject (fuel : Nat) (f : File) : E Project := do
  return (← interpretProject fuel f fun _ _ => pure ()).1

-- Diagnostic access to the full source, never an import path.
def inspectProject (fuel : Nat) (f : File) : E (Project × List Construction) := do
  let (p,cs,_) ← compileWith fuel f [] (fun xs c => c::xs) (fun _ _ => pure ())
  return (p,cs.reverse)

-- A receiver may narrow the public interface further. Origin is a local
-- choice, not a signature. Pin the complete source, including type-only
-- dependencies and all opaque bodies. Never deserialize a Stage.
structure SourcePin where
  origin : String
  src : String
  exports : List String
  deriving DecidableEq

structure Observed (α : Type) where
  value : α
  unfolding : Option BodyTerm

def receiveProject (fuel : Nat) (expected incoming : SourcePin) (transparent : List String)
    (derive : Construction → List (String × α) → E α) :
    E (Project × List (String × Observed α)) := do
  unless expected = incoming do throw "wrong basis"
  let f ← parseRows incoming.src
  unique "export" expected.exports
  unless expected.exports.all f.exports.contains && transparent.all expected.exports.contains do
    throw "not public"
  let (p,vs) ← interpretProject (α := Observed α) fuel f fun c deps => do
    let v ← derive c (deps.map fun (n,b) => (n,b.value))
    let openBody := transparent.contains c.name && deps.all (·.2.unfolding.isSome)
    return ⟨v,if openBody then some c.body else none⟩
  return ({p with library := restrict expected.exports p.library},restrict expected.exports vs)

theorem receiveProject_pin {fuel : Nat} {r s : SourcePin} {t : List String}
    {d : Construction → List (String × α) → E α} {v}
    (h : receiveProject fuel r s t d = .ok v) : r = s := by
  by_cases ne : r = s
  · exact ne
  simp [receiveProject, ne, bind, Except.bind] at h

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
  let tree ← (ws *> nodeP <* eof).run arg
  let x ← (show E (Packet s.dom) from do
    if h : s.dom.root.envelope = none then
      let fs := plain p.families
      let l := s.dom.ioLayout fs
      let term ← lower [] l.names (width (l.root.decl::l.ds)) (← expand l [] tree)
      let pay := s.dom.inputSupply fs fuel
      let task ← mkTask l .inspect
      let input ← produce fuel task pay term
      let v ← evaluated input fuel
      return ⟨v.val,.plain h v.property⟩
    else
      let g ← makeScope fuel p.families
      let c ← emitLeaf fuel g [] s.dom tree
      certify s.dom fuel (← YutaRun.eval fuel g.values c)).mapError (fun e => s!"input: {e}")
  let (y,_) ← s.call x budget
  display fuel s.cod y.val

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
