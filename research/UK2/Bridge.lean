import research.UK2.Check
import YutaLang.Equation
namespace UK2.Bridge
open YutaLang.Rows
open YutaLang.Equation (Spine)

structure Table where
  env : Env := {}
  keys : List Key := []

def ty (k : Key) := Expr.fam k.label []

def register : Nat → Table → Key → E Table
  | 0,_,_ => throw "layout depth"
  | n+1,t,k => do
    if let some old := t.keys.find? (·.label == k.label) then
      unless old == k do throw "layout collision"
      return t
    let mut acc := t
    let mut rows := []
    for j in List.finRange k.root.decl.shape.rows.length do
      let fs ← k.fields j
      let shape := YutaRun.Direct.row k.root.decl j
      unless fs.length == shape.length do throw "shape"
      let mut fields := []
      for (s,x) in shape.zip fs do
        if s == .child then
          unless x == k do throw "nonuniform child"
          fields := Field.child lin [] :: fields
        else
          acc ← register n acc x
          fields := Field.stored ⟨lin,ty x⟩ :: fields
      rows := Row.mk fields.reverse [] :: rows
    let d ← UK2.declare acc.env k.label ⟨[],rows.reverse⟩
    return ⟨d,k::acc.keys⟩

-- The expected type disambiguates constructors of parameterized families.
-- The term check below independently compares every argument and result.
def fromSpine (cs : List Construction) (vars : List Expr)  : Nat → Key → Spine → E Expr
  | 0,_,_ => throw "spine depth"
  | _+1,_,.field i => do
    let some x := vars[i]? | throw "unknown variable"
    return x
  | n+1,k,.call f x => do
    let some a := cs.find? (·.name == f) | throw "unknown call"
    unless a.stage.cod == k do throw "call codomain"
    return .app (.global f) (← fromSpine cs vars n a.stage.dom x)
  | n+1,k,.ctor name xs => do
    let some j := (List.finRange k.root.decl.shape.rows.length).find?
      (fun i => k.root.ctors[i.val]? == some name) | throw "constructor outside family"
    let fs ← k.fields j
    unless fs.length == xs.length do throw "constructor arity"
    let mut args := []
    for i in List.finRange xs.length do
      let some a := fs[i.val]? | throw "missing field type"
      args := (← fromSpine cs vars n a xs[i]) :: args
    return .intro k.label j.val args.reverse

-- Each inspected constructor replaces one pending argument by its fields.
-- Reverse those replacements to rebuild a whole-input alias exactly once.
-- The vector below is in pattern order, not de Bruijn order.
structure Split where
  key : String
  tag : Nat
  start : Nat
  mask : List Bool

def rebuild : List Split → List Expr → E Expr
  | [],[x] => .ok x
  | [],_ => throw "incomplete input reconstruction"
  | s::ss,xs => do
    if s.mask.contains true then throw "original input unavailable in fold"
    unless s.start + s.mask.length ≤ xs.length do throw "missing input fields"
    let args := (xs.drop s.start).take s.mask.length
    rebuild ss (xs.take s.start ++ [.intro s.key s.tag args] ++ xs.drop (s.start + s.mask.length))

def body (d : Env) (cs : List Construction) (c : Construction) :
    BodyTerm → List Expr → List Expr → List Split → E (Expr × Nat)
  | .result whole r,todo,bound,path => do
    unless todo.isEmpty do throw "unconsumed pattern"
    let bound ← if whole then do pure [← rebuild path bound.reverse] else pure bound
    let rhs ← YutaLang.Equation.decode c r bound.length
    return (← fromSpine cs bound 512 c.stage.cod rhs,1)
  | .bindField next,todo,bound,path => do
    let x::xs := todo | throw "missing binder"
    body d cs c next xs (x::bound) path
  | .elim k routes arms,todo,bound,path => do
    let x::xs := todo | throw "missing scrutinee"
    let mut bs := []
    let mut bits := []
    let mut count := 0
    let m := Expr.lam .many .index (ty k) (ty c.stage.cod)
    let f ← family d k.label
    for j in List.finRange k.root.decl.shape.rows.length do
      let some row := f.rows[j.val]? | throw "missing branch"
      let mask := routes j
      let scope ← branchScope k.label row mask m
      let raise := lift scope.ctx.length
      let (e,n) ← body d cs c (arms j) (scope.slots ++ xs.map raise) (bound.map raise)
        (⟨k.label,j.val,bound.length,mask⟩::path)
      bs := scope.abstractBody e :: bs
      bits := mask::bits
      count := count + n
    return (.elim k.label bits.reverse m bs.reverse x,count)

-- Rows.typedHead admits reusable operations with one linear input.
def signature (a b : Key) := Expr.pi .many lin (ty a) (ty b)

-- Both the source-wide diagnostic and the exported dependency closure use
-- this one conversion. Callers choose the visible set before translation.
def translate (cs : List Construction) : E (Table × Nat) := do
  let mut t : Table := {}
  let mut count := 0
  for c in cs do
    t ← register 64 t c.stage.dom
    t ← register 64 t c.stage.cod
    let (e,n) ← body t.env cs c c.body [.var 0] [] []
    let a := ty c.stage.dom
    let want := signature c.stage.dom c.stage.cod
    let entry : Entry := ⟨c.name,⟨.pass .reuse,want⟩,.definition (.lam .many lin a e)⟩
    t := {t with env := ← t.env.extend entry}
    count := count + n
  t.env.audit
  return (t,count)

-- Diagnostic coverage includes unused internals. Do not expose them.
def recheck (f : File) : E Nat := do
  let (_,cs) ← inspectProject 256 f
  return (← translate cs).2
end UK2.Bridge
