import research.UK2.Check
import YutaLang.Source

/-! Compare a translated term with the definition it came from.

The translation is not proved correct. Instead every clause of the source is
read again, directly from its syntax, as an equation between UK terms, and the
kernel has to compute the left side to exactly the right side:

* `f(x) { rhs }`                gives `f x = rhs`,
* `case x { P => rhs; }`        gives `f P = rhs`, with `x` standing for `P`,
* `fold x { C(ps) => rhs; }`    gives `method_C ys = rhs`, where a recursive
  argument supplies the child, which the source cannot name, and its result.

Nothing here uses the resolved bodies of the translation (`BodyTerm`, `Spine`).
Shared with it are the parser, the resolution of types to `Key`s and `computeAt`. -/
namespace UK2.Bridge
open YutaLang.Rows

def ty (k : Key) := Expr.fam k.label []

-- Rows.typedHead admits reusable operations with one linear input.
def signature (a b : Key) := Expr.pi .many lin (ty a) (ty b)

private abbrev Names := List (String × Key × Expr)

private def read (cs : List Construction) (vs : Names) : Nat → Key → Node → E Expr
  | 0,_,_ => throw "source depth"
  | n+1,k,.call name xs => do
    if let some (a,x) := vs.lookup name then
      unless a == k && xs.isEmpty do throw s!"{name}: field at another type"
      return x
    if let some c := cs.find? (·.name == name) then
      let [x] := xs | throw s!"{name}: argument count"
      unless c.cod == k do throw s!"{name}: result type"
      return .app (.global name) (← read cs vs n c.dom x)
    let j := k.root.ctors.idxOf name
    if h : j < k.root.decl.shape.rows.length then
      let fs ← k.fields ⟨j,h⟩
      unless fs.length == xs.length do throw s!"{name}: field count"
      return .intro k.label j (← (fs.zip xs).mapM fun (a,x) => read cs vs n a x)
    throw s!"{name}: unknown in the source"

-- Every variable leaf is a distinct free variable, including `_`.
private def pattern : Nat → Key → Node → StateT Nat E (Expr × Names)
  | 0,_,_ => throw "pattern depth"
  | n+1,k,.call name xs => do
    let j := k.root.ctors.idxOf name
    if h : j < k.root.decl.shape.rows.length then
      let fs ← k.fields ⟨j,h⟩
      unless fs.length == xs.length do throw s!"{name}: field count"
      let ys ← (fs.zip xs).mapM fun (a,x) => pattern n a x
      return (.intro k.label j (ys.map Prod.fst),ys.flatMap Prod.snd)
    unless xs.isEmpty do throw s!"{name}: unknown constructor"
    let x := Expr.var (← getModify (·+1))
    return (x,if name == "_" then [] else [(name,k,x)])

structure Clause where
  lhs : Expr
  rhs : Expr

private def caseClause (cs : List Construction) (c : Construction) (t : Expr)
    (arm : Arm) : E Clause := do
  let ((p,vs),_) ← (pattern 64 c.dom (.call arm.name arm.patterns)).run 0
  return ⟨.app t p,← read cs ((c.source.arg,c.dom,p)::vs) 512 c.cod arm.body⟩

private def foldClause (cs : List Construction) (c : Construction) (t : Expr)
    (arm : Arm) : E Clause := do
  let k := c.dom
  let .lam .many mode a (.elim id routes m methods (.var 0)) := t | throw "expected a fold"
  unless mode == lin && a == ty k && id == k.label &&
      m == .lam .many .index (ty k) (ty c.cod) do throw "fold over another type"
  let j := k.root.ctors.idxOf arm.name
  if h : j < k.root.decl.shape.rows.length then
    let row := YutaRun.Direct.row k.root.decl ⟨j,h⟩
    let fs ← k.fields ⟨j,h⟩
    unless routes[j]? == some (row.map (· == .child)) do throw "wrong recursive fields"
    unless fs.length == row.length && arm.patterns.length == row.length do throw "field count"
    let some method := methods[j]? | throw "missing method"
    let args : StateT Nat E (List (List Expr × Names)) :=
      ((row.zip fs).zip arm.patterns).mapM fun ((s,b),x) => do
        if s == .child then
          let child := Expr.var (← getModify (·+1))
          let (r,vs) ← pattern 64 c.cod x
          return ([child,r],vs)
        let (y,vs) ← pattern 64 b x
        return ([y],vs)
    let (ys,_) ← args.run 0
    -- The scrutinee is not available in a branch. A leak stays visible.
    return ⟨apps (subst [.global "$input"] method) (ys.flatMap Prod.fst),
      ← read cs (ys.flatMap Prod.snd) 512 c.cod arm.body⟩
  else throw s!"{arm.name}: unknown constructor"

def clauses (cs : List Construction) (c : Construction) (t : Expr) : E (List Clause) :=
  match c.source.body with
  | .calls expr => do
    return [⟨.app t (.var 0),← read cs [(c.source.arg,c.dom,.var 0)] 512 c.cod expr⟩]
  | .branches .inspect arms => arms.mapM (caseClause cs c t)
  | .branches .fold arms => arms.mapM (foldClause cs c t)

structure Faithful (cs : List Construction) (c : Construction) (t : Expr) where
  -- A stray outer variable could coincide with a variable of a pattern.
  closed : lift 1 t = t
  equations : List Clause
  source : clauses cs c t = .ok equations
  holds : ∀ e ∈ equations, computeAt 512 e.lhs = .ok e.rhs

private def settle : (es : List Clause) → E (PLift (∀ e ∈ es, computeAt 512 e.lhs = .ok e.rhs))
  | [] => .ok ⟨by simp⟩
  | e::es =>
    match h : computeAt 512 e.lhs with
    | .error msg => .error msg
    | .ok v =>
      if eq : (v == e.rhs) = true then do
        let ⟨rest⟩ ← settle es
        return ⟨List.forall_mem_cons.mpr ⟨by rw [h,(Expr.eqb_iff v e.rhs).mp eq],rest⟩⟩
      else .error "a clause computes to another result"

-- `leaves` counts the branches of the translated term. Elaboration gives each
-- branch exactly one clause, so an extra branch is a translation error too.
def compare (cs : List Construction) (c : Construction) (t : Expr) (leaves : Nat) :
    E (Faithful cs c t) :=
  let fail := fun msg => s!"{c.name}: translation differs from its source: {msg}"
  if ct : (lift 1 t == t) = true then
  match h : clauses cs c t with
  | .error msg => .error (fail msg)
  | .ok es => do
    unless es.length == leaves do throw (fail "branch count")
    let ⟨ok⟩ ← (settle es).mapError fail
    return ⟨(Expr.eqb_iff (lift 1 t) t).mp ct,es,h,ok⟩
  else .error (fail "open term")

end UK2.Bridge
