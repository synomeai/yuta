import research.UK25.Projection

/-! A small machine for checked functions, with function values. It reads the
binder modes only to leave out what must not exist at run time. Its results are
compared with the kernel's by the caller; it has no correctness proof yet. -/
namespace Surface.Machine
open UK2 UK2.Expr UK25

inductive Code where
  | slot (i : Nat)
  /-- A value that only types mention. Reading it is an error. -/
  | absent
  | node (key : String) (tag : Nat) (args : List Code)
  | pair (x y : Code)
  | split (x body : Code)
  | fn (body : Code)
  | call (f x : Code)
  /-- Each arm lists which fields are recursive. -/
  | elim (routes : List (List Bool)) (arms : List Code) (x : Code)
  deriving Repr, Inhabited

inductive Value where
  | absent
  | node (key : String) (tag : Nat) (args : List Value)
  | pair (x y : Value)
  | fn (frame : List Value) (body : Code)
  deriving Inhabited

private def strip : Nat → Expr → E Expr
  | 0,t => .ok t
  | n+1,.lam _ _ _ t => strip n t
  | _,_ => throw "expected an abstract branch"

/-- `live` says which slots hold a value. -/
partial def gen (d : Env) (live : List Bool) (t : Expr) : E Code := do
  let go := gen d live
  match t with
  | .var i => if live[i]? == some true then return .slot i else return .absent
  | .lam _ b _ t => return .fn (← gen d (b.live :: live) t)
  | .app f x => return .call (← go f) (← go x)
  | .pack (.sigma b c _ _) x y =>
    return .pair (← if b.live then go x else pure .absent) (← if c.live then go y else pure .absent)
  | .split x _ t => return .split (← go x) (← gen d (true::true::live) t)
  | .intro k j xs =>
    let some row := (← family d k).rows[j]? | throw "unknown constructor"
    unless row.fields.length == xs.length do throw "constructor arity"
    return .node k j (← (row.fields.zip xs).mapM fun (f,x) =>
      if (f.binding k).mode.live then go x else pure .absent)
  | .elim k routes _ bs x =>
    let f ← family d k
    unless routes.length == bs.length && f.rows.length == bs.length do throw "branch count"
    let arms ← ((f.rows.zip routes).zip bs).mapM fun ((row,bits),b) => do
      let slots := (row.fields.zip bits).foldl (fun g (f,r) =>
        let l := (f.binding k).mode.live
        if r then l::false::g else l::g) []
      gen d (slots ++ live) (← strip slots.length b)
    return .elim routes arms (← go x)
  | .fam .. | .pi .. | .sigma .. | .univ _ => return .absent
  | .global k => throw s!"{k} is still a name"
  | .pack .. => throw "pair without its type"

mutual
partial def eval (g : List Value) (c : Code) : E Value := do
  match c with
  | .slot i =>
    match g[i]? with
    | some .absent | none => throw "read a value that does not exist at run time"
    | some v => return v
  | .absent => return .absent
  | .node k j xs => return .node k j (← xs.mapM (eval g))
  | .pair x y => return .pair (← eval g x) (← eval g y)
  | .split x body =>
    let .pair a b ← eval g x | throw "expected a pair"
    eval (b::a::g) body
  | .fn body => return .fn g body
  | .call f x => apply (← eval g f) (← eval g x)
  | .elim routes arms x => dispatch g routes arms (← eval g x)

partial def apply (f x : Value) : E Value := do
  let .fn g body := f | throw "expected a function"
  eval (x::g) body

partial def dispatch (g : List Value) (routes : List (List Bool)) (arms : List Code) (v : Value) : E Value := do
  let .node _ j xs := v | throw "expected a constructor"
  let some bits := routes[j]? | throw "unknown constructor"
  let some arm := arms[j]? | throw "unknown constructor"
  let frame ← (xs.zip bits).foldlM (fun acc (x,r) => do
    if r then return (← dispatch g routes arms x)::.absent::acc else return x::acc) g
  eval frame arm
end

partial def load (d : Env) (t : Expr) : E Value := do eval [] (← gen d [] t)

/-- The visible part of a result. -/
partial def view (d : Env) : Value → E View
  | .node k j xs => do
    let some row := (← family d k).rows[j]? | throw "unknown constructor"
    let live := (row.fields.zip xs).filter fun (f,_) => (f.binding k).mode.live
    return .node k j (← live.mapM (view d ∘ Prod.snd))
  | .pair x y => do
    let shown := [x,y].filter fun | .absent => false | _ => true
    return .pair (← shown.mapM (view d))
  | .fn .. => throw "the result is a function"
  | .absent => throw "the result does not exist at run time"

end Surface.Machine
