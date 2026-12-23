import YutaLang.Rows

/- Replay closed first-order calls on open constructor inputs. The only
   runtime bindings used here are those supplied by interpretProject. -/
namespace YutaLang.Equation
open Rows
abbrev Result := Except String

-- Recover the first-order spine from the accepted kernel term, not Node
-- text. Only constructors have an initial index application in this grammar.
inductive Spine where
  | field (i : Nat)
  | ctor (name : String) (fields : List Spine)
  | call (name : String) (arg : Spine)
  deriving Inhabited

def decode (c : Construction) (r : CheckedRhs) (size : Nat) : Result Spine := do
  unless r.n == size + c.slots.length do throw "frame mismatch"
  go (spineSize r.term + 1) r.term []
where
  spineSize : YutaCore.Term r.n → Nat
    | .app f x => 1 + spineSize f + spineSize x
    | _ => 1
  go : Nat → YutaCore.Term r.n → List (YutaCore.Term r.n) → Result Spine
    | 0,_,_ => throw "spine depth"
    | n+1,.app f x,xs => go n f (x::xs)
    | n+1,.var i,xs => do
      if i.val < size then
        unless xs.isEmpty do throw "applied field"
        return .field i.val
      let some name := c.slots[i.val-size]? | throw "unknown slot"
      if c.dependencies.contains name then
        let [x] := xs | throw "call arity"
        return .call name (← go n x [])
      let _::args := xs | throw "missing constructor index"
      return .ctor name (← args.mapM fun x => go n x [])
    | _,_,_ => throw "outside the first-order grammar"

-- Report the first demanded unknown. The caller must prove every alternative
-- with the same substitution on input and output. Errors retain spent fuel.
inductive Stop where
  | need (x : String) (k : Key)
  | exhausted (message : String)
  | failed (message : String)

abbrev Work := ExceptT Stop (StateM Nat)
abbrev Answer := Node × Bool
abbrev Op := Node → Work Answer
abbrev Env := List (String × Op)
private abbrev Branch := Nat → Node → List Node → List Node → Work Answer

private def tick : Work Unit := do
  let n+1 ← get | throw (.exhausted "unresolved: replay budget exhausted")
  set n

-- Resolve names once at construction time against this function's exact
-- dependencies. The resulting evaluation uses only fields and closures.
private def compileExpr (env : Env) : Spine → Result (List Node → Work Node)
  | .field i => return fun xs => do
    let some v := xs[i]? | throw (.failed "missing field")
    return v
  | .ctor name args => do
    let fs ← args.mapM (compileExpr env)
    return fun xs => do
      tick
      return .call name (← fs.mapM fun f => f xs)
  | .call name arg => do
    let some op := env.lookup name | throw "missing call"
    let f ← compileExpr env arg
    return fun xs => do return (← op (← f xs)).1

private def eliminate (k : Key) (routes : YutaRun.Direct.Tag k.root.decl → List Bool)
    (arms : YutaRun.Direct.Tag k.root.decl → Branch) : Branch
  | 0,_,_,_ => throw (.exhausted "unresolved: replay depth exhausted")
  | n+1,original,todo,bound => do
    tick
    let .call name xs::rest := todo | throw (.failed "missing scrutinee")
    let i := k.root.ctors.idxOf name
    if h : i < k.root.decl.shape.rows.length then
      let j := (⟨i,h⟩ : YutaRun.Direct.Tag k.root.decl)
      unless xs.length == (routes j).length do throw (.failed "wrong arity")
      let ys ← ((routes j).zip xs).mapM fun (down,x) => do
        if down then return (← eliminate k routes arms n x [x] []).1
        return x
      arms j (n+1) original (ys ++ rest) bound
    else
      unless xs.isEmpty do throw (.failed "unexpected constructor")
      throw (.need name k)

private def replay (c : Construction) (env : Env) : BodyTerm → Result Branch
  | .result whole r => do
    let f ← compileExpr env (← decode c r (r.n-c.slots.length))
    return fun _ original todo bound => do
      unless todo.isEmpty do throw (.failed "unused fields")
      return (← f (if whole then [original] else bound),whole)
  | .bindField next => do
    let go ← replay c env next
    return fun n orig todo bound => do
      let x::xs := todo | throw (.failed "missing input")
      go n orig xs (x::bound)
  | .elim k routes arms => do
    let branches ← YutaRun.Direct.Elim.collect (n := k.root.decl.shape.rows.length)
      (B := fun _ => Branch) fun j => replay c env (arms j)
    return eliminate k routes branches

def forward (target : Op) : Op := fun x => do
  tick
  target x

-- An exact forwarding wrapper adds no new pattern binding. Preserve the
-- evidence of its target. Calls below a case do not change that case's mode.
def derive (c : Construction) (deps : Env) : Result Op := do
  if let .bindField (.result false r) := c.body then
    if let .call name (.field 0) ← decode c r 1 then
      let some target := deps.lookup name | throw "missing forwarding target"
      return forward target
  let go ← replay c deps c.body
  return fun x => do tick; go 256 x [x] []

end YutaLang.Equation
