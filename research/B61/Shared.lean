import YutaLang.Laws

namespace B61
open YutaLang.Rows
abbrev Result := Except String

export YutaLang.Equation (Spine decode)

def safe : BodyTerm → Prop
  | .result _ r => YutaCore.HasType r.g r.term r.expected ∧
      YutaCore.Budget r.g r.plan.val.demand ∧ r.plan.val.noLeak
  | .bindField t => safe t
  | .elim _ _ arms => ∀ j, safe (arms j)

-- Local obligations, not correctness of the selection or the VM.
theorem everyLeaf (t : BodyTerm) : safe t := by
  induction t with
  | result _ r => exact ⟨r.plan.property.typed,r.plan.property.budget,r.plan.property.usage.noLeak⟩
  | bindField _ h => exact h
  | elim _ _ _ h => exact h

-- Independently interpret open constructor equations. Opaque symbols can
-- flow through fields, but we cannot split an unknown constructor.
abbrev Op := Node → Result Node
abbrev Env := List (String × Op)
abbrev Branch := Nat → Node → List Node → List Node → Result Node

def interpret (env : Env) (xs : List Node) : Spine → Result Node
  | .field i => do
    let some v := xs[i]? | throw "field"
    return v
  | .ctor k args => do return .call k (← args.mapM (interpret env xs))
  | .call f x => do
    let some op := env.lookup f | throw "missing provider"
    op (← interpret env xs x)

def eliminate (k : Key) (routes : YutaRun.Direct.Tag k.root.decl → List Bool)
    (arms : YutaRun.Direct.Tag k.root.decl → Branch) : Branch
  | 0,_,_,_ => throw "replay depth"
  | n+1,original,todo,bound => do
    let .call name xs::rest := todo | throw "missing scrutinee"
    let i := k.root.ctors.idxOf name
    if h : i < k.root.decl.shape.rows.length then
      let j := (⟨i,h⟩ : YutaRun.Direct.Tag k.root.decl)
      unless xs.length == (routes j).length do throw "arity"
      let ys ← ((routes j).zip xs).mapM fun (down,x) =>
        if down then eliminate k routes arms n x [x] [] else pure x
      arms j (n+1) original (ys ++ rest) bound
    else throw "need a constructor"

def replay (c : Construction) (env : Env) : BodyTerm → Result Branch
  | .result whole r => do
    let expr ← decode c r (r.n-c.slots.length)
    return fun _ original todo bound => do
      unless todo.isEmpty do throw "unused fields"
      interpret env (if whole then [original] else bound) expr
  | .bindField next => do
    let go ← replay c env next
    return fun n orig todo bound => do
      let x::xs := todo | throw "missing input"
      go n orig xs (x::bound)
  | .elim k routes arms => do
    let branches ← YutaRun.Direct.Elim.collect (n := k.root.decl.shape.rows.length)
      (B := fun _ => Branch) fun j => replay c env (arms j)
    return eliminate k routes branches

-- Seal names only after linking. Closures retain the exact earlier providers.
def link (cs : List Construction) (exports : List String) : Result Env := do
  let mut env : Env := []
  for c in cs do
    if (env.lookup c.name).isSome then throw "duplicate"
    let deps ← c.dependencies.mapM fun name => do
      let some f := env.lookup name | throw "out of order"
      return (name,f)
    let go ← replay c deps c.body
    env := (c.name,fun x => go 256 x [x] [])::env
  for name in exports do
    if (env.lookup name).isNone then throw "unknown export"
  return env.filter (fun x => exports.contains x.1)

theorem exportLookup (e : Env) (xs : List String) (name : String) :
    (e.filter (fun x => xs.contains x.1)).lookup name =
    if xs.contains name then e.lookup name else none := by
  induction e with
  | nil => simp
  | cons a tail ih =>
    rcases a with ⟨x,v⟩
    by_cases h : name = x
    · subst x
      rw [List.filter_cons]; cases hn : xs.contains name <;> simp only [hn, Bool.false_eq_true, ite_false, ite_true, ih, List.lookup, beq_self_eq_true]
    · have ne : (name == x) = false := by simp [h]
      rw [List.filter_cons]; cases hx : xs.contains x <;> simp only [Bool.false_eq_true, ite_false, ite_true, ih, List.lookup, ne]
end B61
