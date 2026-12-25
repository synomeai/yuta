import YutaRun.Dispatch
import YutaRun.Boundary
import YutaLang.Lower
import YutaLang.Display
import YutaRun.Handoff

/-! Execution of elaborated sources through the old kernel and its VM.
Commands move to the UK pipeline one group at a time. See docs/uk-migration.md. -/
namespace YutaLang.Rows
open YutaCore YutaUsage YutaRun.Direct YutaRun.Direct.Elim
open Std.Internal.Parsec Std.Internal.Parsec.String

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

def Key.payload (k : Key) (v : Value) : Prop :=
  match k.arg with
  | none => False
  | some a => Built a.decl (fun _ => False) v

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

def connect (a b : Stage) : E Stage := do
  if h : a.cod = b.dom then
    return ⟨a.dom,b.cod,fun x => do
      let y ← a.execute x
      b.call (h ▸ y)⟩
  throw s!"incompatible handoff {a.cod.label} → {b.dom.label} (type, parameter or layout)"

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

private def BodyTerm.emit (fuel : Nat) (ctx : Context) : BodyTerm → E Decision
  | .result whole rhs => do
    let leaf ← (← checkedRhs fuel ctx rhs.vars rhs.out rhs.expr).emit ctx
    return fun fuel original todo bound => do
      unless todo.isEmpty do throw "unexpected fields"
      leaf.run fuel ((if whole then [original] else bound) ++ ctx.base.values)
  | .bindField next => do
    let go ← next.emit fuel ctx
    return fun fuel original todo bound => do
      let v::vs := todo | throw "missing field"
      go fuel original vs (v::bound)
  | .elim k routes arms => do
    let choices ← collect (n := k.root.decl.shape.rows.length) (B := fun _ => Decision)
      fun j => (arms j).emit fuel ctx
    return dispatch k routes choices


private def buildStage (fuel : Nat) (ctx : Context) (c : Construction) : E Stage := do
  let run ← (c.body.emit fuel ctx).mapError fun e => s!"{c.name}: {e}"
  return ⟨c.dom,c.cod,fun x => do
    let v ← run fuel x.val [x.val] []
    liftM (certify c.cod fuel v)⟩

-- Emit every elaborated definition through the old kernel, next to the
-- consumer's interpretation of that very same definition.
def interpretProject (fuel : Nat) (f : File)
    (derive : Construction → List (String × α) → E α) : E (Project × List (String × α)) := do
  let p ← elaborate fuel f
  let base ← makeScope fuel p.families
  let out ← p.interpret (α := Stage × α) fun c deps => do
    let ctx ← contextFor base (deps.map fun (n,b) => (n,b.1))
    let stage ← buildStage fuel ctx c
    return (stage,← derive c (deps.map fun (n,b) => (n,b.2)))
  return (⟨p.families,out.map fun (n,b) => (n,b.1)⟩,out.map fun (n,b) => (n,b.2))

def compileProject (fuel : Nat) (f : File) : E Project := do
  return (← interpretProject fuel f fun _ _ => pure ()).1

-- Diagnostic access to the full source, never an import path.
def inspectProject (fuel : Nat) (f : File) : E (Project × List Construction) := do
  return (← compileProject fuel f,(← elaborate fuel f).constructions)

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

end YutaLang.Rows
