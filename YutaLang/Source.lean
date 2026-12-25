import YutaLang.Parser
import YutaRun.Shape

/-! Surface syntax of a closed unary Spec/Impl over directly recursive
families, with names, field types and patterns resolved. No kernel is used
here. A `Construction` is a proposal: each consumer checks the terms it
builds from one. No built-in family names. -/
namespace YutaLang.Rows
open YutaRun.Direct YutaRun.Direct.Elim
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

partial def occurrences (v : String) : Node → Nat
  | .call x xs => xs.foldl (fun n a => n + occurrences v a) (if x == v then 1 else 0)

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

deriving instance DecidableEq for Base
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

def Atom.asKey (a : Atom) (owner : String) : Key :=
  match a with | .mk root arg rows => ⟨owner,⟨root,rows⟩,arg.map (⟨·,none⟩)⟩

def Key.label (k : Key) : String :=
  k.owner ++ "." ++ k.root.name ++ (k.arg.map (fun a => "(" ++ a.name ++ ")")).getD ""

def Key.fields (k : Key) (j : Tag k.root.decl) : E (List Key) := do
  if let some rows := k.root.envelope then
    let some fields := rows[j.val]? | throw "missing field types"
    return fields.map (·.asKey k.owner)
  (row k.root.decl j).mapM fun
    | .child => pure k
    | .param => do
      let some a := k.arg | throw "missing type argument"
      return ⟨k.owner,a,none⟩

-- A single path ending in the bound input witnesses exactly one use.
def calls (arg : String) (expr : Node) : E (List String) :=
  go expr []
where
  go : Node → List String → E (List String)
    | .call x [],acc => if x == arg then .ok acc else .error s!"expected linear input {arg}"
    | .call f [x],acc => go x (f::acc)
    | _,_ => .error "expected one linear argument"

def expectKey (actual expected : Key) : E Unit := do
  unless actual = expected do
    throw s!"incompatible handoff {actual.label} → {expected.label} (type, parameter or layout)"

-- A right-hand side with every name resolved. Fields count from the newest.
inductive Spine where
  | field (i : Nat)
  | ctor (name : String) (args : List Spine)
  | call (name : String) (arg : Spine)
  deriving Inhabited, Repr, BEq

partial def Spine.count (i : Nat) : Spine → Nat
  | .field j => if i == j then 1 else 0
  | .ctor _ xs => (xs.map (count i)).sum
  | .call _ x => count i x

structure Op where
  name : String
  dom : Key
  cod : Key

private partial def resolve (ops : List Op) (vars : List (String × Key))
    (k : Key) : Node → E Spine
  | .call name xs => do
    if let some i := vars.findIdx? (·.1 == name) then
      let some (_,ty) := vars[i]? | throw "unknown field"
      unless xs.isEmpty do throw "cannot apply a field"
      expectKey ty k
      return .field (vars.length-1-i)
    if let some f := ops.find? (·.name == name) then
      let [x] := xs | throw s!"{name}: expected one linear argument"
      expectKey f.cod k
      return .call name (← resolve ops vars f.dom x)
    let i := k.root.ctors.idxOf name
    if h : i < k.root.decl.shape.rows.length then
      let fields ← k.fields ⟨i,h⟩
      unless fields.length == xs.length do throw s!"{name}: wrong arity"
      return .ctor name (← (fields.zip xs).mapM fun (a,x) => resolve ops vars a x)
    throw s!"unknown constructor or field {name} for {k.label}"

-- Proof observations permit repeated indices, but no function calls.
-- Reuse the implementation's constructor, field and type resolution.
def checkConstructorExpr (vars : List (String × Key)) (k : Key) (t : Node) : E Unit := do
  let _ ← resolve [] vars k t
  pure ()

-- Keep the source next to its resolution. Consumers compare the two.
structure Rhs where
  vars : List (String × Key)
  out : Key
  expr : Node
  spine : Spine

-- The surface grammar only binds linear fields, so counting occurrences
-- explains every usage error. The kernel remains the authority.
private def rhs (ops : List Op) (vars : List (String × Key)) (out : Key)
    (expr : Node) : E Rhs := do
  let t ← resolve ops vars out expr
  let wrong := vars.zipIdx.filterMap fun ((x,_),i) =>
    let n := t.count (vars.length-1-i)
    if n == 1 then none else some s!"{x} used {n} times"
  unless wrong.isEmpty do
    throw s!"each linear field must be used once ({String.intercalate ", " wrong})"
  return ⟨vars,out,expr,t⟩

-- Check alternative right-hand sides in isolation. Pattern coverage and
-- binding agreement are still checked by `elaborate` on a representative.
def checkResult (vars : List (String × Key)) (out : Key) (expr : Node) : E Unit := do
  let _ ← rhs [] vars out expr
  return ()

-- Under the current unary surface grammar a body is an open construction.
-- A split's routes determine BOTH the branch context and the runtime
-- argument order.
inductive BodyTerm where
  | result (whole : Bool) (rhs : Rhs)
  | bindField (next : BodyTerm)
  | elim (k : Key) (routes : Tag k.root.decl → List Bool)
      (arms : Tag k.root.decl → BodyTerm)

private structure Context where
  reserved : List String
  ops : List Op

private structure Clause where
  pats : List Node
  bound : List (String × Key)
  body : Node

private def buildResult (ctx : Context) (arg : String) (a b : Key)
    (vars : List (String × Key)) (whole : Bool) (expr : Node) : E BodyTerm := do
  let names := vars.map Prod.fst
  unique "pattern variable" (names.filter (· != "_"))
  if names.contains arg then throw "field shadows input"
  if whole && names.any (· != "_") then throw "returning the input requires _ for every field"
  if !whole && names.contains "_" then throw "cannot discard a linear field"
  return .result whole (← rhs ctx.ops (if whole then [(arg,a)] else vars) b expr)

-- A recursive step changes the field's type to the result type. Nested
-- pattern splits are inspections, never further recursion requests.
private def buildPatterns (ctx : Context) (d : Definition) (a b : Key) :
    Nat → Kind → List Key → List Clause → E BodyTerm
  | 0,_,_,_ => .error "pattern budget exhausted"
  | _+1,_,[],cs => do
    let [c] := cs | throw "overlapping or missing branches"
    unless c.pats.isEmpty do throw "extra patterns"
    buildResult ctx d.arg a b c.bound.reverse (occurrences d.arg c.body > 0) c.body
  | n+1,kind,k::ks,cs => do
    if cs.isEmpty then throw "missing branch"
    let mut binds := []
    let mut splits := []
    for c in cs do
      let .call name xs :: tail := c.pats | throw "missing pattern"
      if k.root.ctors.contains name then
        splits := (name,xs,{c with pats := tail})::splits
      else
        if !xs.isEmpty || ctx.reserved.contains name then throw s!"unexpected pattern {name}"
        binds := {c with pats := tail, bound := (name,k)::c.bound}::binds
    if splits.isEmpty then
      return .bindField (← buildPatterns ctx d a b n .inspect ks binds)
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
      (buildPatterns ctx d a b n .inspect (types ++ ks) sub).mapError fun e =>
        if kind == .fold then s!"{d.fn}/{name}: {e}" else s!"{name}: {e}"
    return .elim k routes choices

private def buildTerm (fuel : Nat) (ctx : Context) (d : Definition) (a b : Key) : E BodyTerm := do
  match d.body with
  | .calls expr =>
    return .bindField (.result false (← rhs ctx.ops [(d.arg,a)] b expr))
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
    buildPatterns ctx d a b fuel kind [a] cs

partial def references (names : List String) : Node → List String
  | .call n xs => (if names.contains n then [n] else []) ++ xs.flatMap (references names)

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


-- The definition is kept: it is the reference for every translation.
structure Construction where
  name : String
  source : Definition
  dom : Key
  cod : Key
  dependencies : List String
  body : BodyTerm

-- Constructions come in dependency order and include private helpers.
structure Elaborated where
  file : File
  families : List Family
  constructions : List Construction

-- Only caller-selected source is accepted. No external bindings.
def elaborate (fuel : Nat) (f : File) : E Elaborated := do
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
  let mut ops : List Op := []
  let mut out := []
  for _ in [:names.length] do
    if pending.isEmpty then break
    let (ready,rest) := pending.partition fun (_,_,_,deps) =>
      deps.all fun name => ops.any (·.name == name)
    if ready.isEmpty then throw s!"cyclic dependencies among {pending.map fun p => p.1.fn}"
    for (d,a,b,deps) in ready do
      let ctx := ⟨fs.flatMap Family.names,ops.filter fun o => deps.contains o.name⟩
      let body ← (buildTerm fuel ctx d a b).mapError fun e =>
        if e.startsWith (d.fn ++ "/") then e else s!"{d.fn}: {e}"
      out := Construction.mk d.fn d a b deps body :: out
      ops := ⟨d.fn,a,b⟩ :: ops
    pending := rest
  return ⟨f,fs,out.reverse⟩

-- One table per elaboration. Private bindings are visible to later
-- definitions of the same source, but are not returned.
def Elaborated.interpret (p : Elaborated)
    (derive : Construction → List (String × α) → E α) : E (List (String × α)) := do
  let mut lib : List (String × α) := []
  for c in p.constructions do
    let deps ← c.dependencies.mapM fun name => do
      let some v := lib.lookup name | throw s!"missing dependency {name}"
      return (name,v)
    lib := (c.name,← derive c deps)::lib
  return restrict p.file.exports lib

def Elaborated.operation (p : Elaborated) (name : String) : E Construction := do
  let some c := p.constructions.find? (·.name == name) | throw s!"unknown function {name}"
  unless p.file.exports.contains name do throw s!"unknown function {name}"
  return c

end YutaLang.Rows
