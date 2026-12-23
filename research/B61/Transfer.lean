import research.B61.Shared
import research.B54.Differential

namespace B61
open YutaLang.Rows (Construction BodyTerm Node)
open B53 B53.Examples

-- One monomorphic family at a time. Enumeration ordinals are a test
-- encoding only, so never link operations from different source families.
abbrev Providers := List (String × YutaLang.Rows.Key × Term 0)

def encode (a : YutaLang.Rows.Key) (k : Key) (ops : Providers)
    (xs : List (Term n)) : Spine → Result (Term n)
  | .field i => do
    let some x := xs[i]? | throw "variable"
    return x
  | .call f x => do
    let some (dom,op) := ops.lookup f | throw "unsupported provider"
    unless dom = a do throw "different provider family"
    return .app (ren Fin.elim0 op) (← encode a k ops xs x)
  | .ctor name args => do
    if a.root.ctors.contains name then
      return ← node k (a.root.ctors.idxOf name) (← args.mapM (encode a k ops xs))
    let some p := a.arg | throw "unknown constructor"
    unless p.ctors.contains name && args.isEmpty do throw "payload"
    return ren Fin.elim0 (num (p.ctors.idxOf name) : Term 0)

def method (c : Construction) (k : Key) (ops : Providers) :
    Nat → Term n → List (Term n) → BodyTerm → Result (Term n)
  | 0,_,_,_ => throw "method depth"
  | m+1,.pi calls mode A B,xs,t => do
    let ys := xs.map wk
    if mode == .index then
      return .lam calls mode A (← method c k ops m B ys t)
    let .bindField next := t | throw "nested inspection"
    return .lam calls mode A (← method c k ops m B (.var 0::ys) next)
  | _+1,_,xs,.result false r => do
    encode c.stage.dom k ops xs (← decode c r xs.length)
  | _,_,_,_ => throw "unsupported branch"

def table (k : Key) := [natK.decl,k.decl]

def transfer (c : Construction) (ops : Providers) : Result (Term 0) := do
  let a := c.stage.dom
  unless a = c.stage.cod do throw "different endpoints"
  if a.root.envelope.isSome then throw "heterogeneous fields"
  if let some p := a.arg then
    unless p.decl.shape.rows.all List.isEmpty do throw "non-enumeration"
  let k : Key := ⟨1,a.root.decl⟩
  let t ← match c.body with
    | .bindField (.result false r) =>
      encode a k ops ([.var 0] : List (Term 1)) (← decode c r 1)
    | .elim root routes arms => do
      if h : root = a then
        let p := List.ofFn routes
        let M : Term 1 := constM k (.ref k)
        let bs ← YutaRun.Direct.Elim.collect (B := fun _ : YutaRun.Direct.Tag k.decl => Term 1)
          fun j => do
            let branch := arms (Fin.cast (by simp [h,k]) j)
            method c k ops (2*(YutaRun.Direct.row k.decl j).length+1) (methodTy k p M j) [] branch
        pure (.elim k p M bs (.var 0))
      else throw "domain"
    | _ => throw "unsupported body"
  let f : Term 0 := .lam .many lin (.ref k) t
  let info ← checked (table k) f
  same info.ty (.pi .many lin (.ref k) (.ref k))
  return f

def spine : Node → Spine
  | .call name xs => .ctor name (xs.map spine)

def differential (c : Construction) (op : Term 0) (x y : Node) : Result Unit := do
  let a := c.stage.dom
  let k : Key := ⟨1,a.root.decl⟩
  let read := fun v => encode a k [] ([] : List (Term 0)) (spine v)
  B54.Differential.compare (table k) (.app op (← read x)) (← read y)
end B61
