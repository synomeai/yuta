import research.UK25.Payload
import research.UK2.Compute

/-! A small machine for checked functions, with function values. It reads the
binder modes only to leave out what must not exist at run time. A result it
shows is the kernel's (`Surface.Machine.agrees`). -/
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

def strip : Nat → Expr → E Expr
  | 0,t => .ok t
  | n+1,.lam _ _ _ t => strip n t
  | _,_ => throw "expected an abstract branch"

def Code.isAbsent : Code → Bool | .absent => true | _ => false
def Value.isAbsent : Value → Bool | .absent => true | _ => false

/-- What a pair keeps is read later without its type, so a part that should
exist must. -/
def kept (live : Bool) (code : E Code) : E Code := do
  if !live then return .absent
  let c ← code
  if c.isAbsent then throw "a part of a pair does not exist at run time"
  return c

/-- The slots that a constructor's fields add to the frame, newest first. A
recursive field adds its result, and stays if it may be used many times. -/
def slots (k : String) (fields : List (Field × Bool)) : List Bool :=
  fields.foldl (fun g (f,r) =>
    let l := (f.binding k).mode.live
    if r then l::(keep (f.binding k).mode).live::g else l::g) []

def tooDeep : String := "the machine ran too deep"

/-- `live` says which slots hold a value. The number bounds the depth. -/
def genAt (d : Env) : Nat → List Bool → Expr → E Code
  | 0,_,_ => throw tooDeep
  | n+1,live,t => do
  let go := genAt d n live
  match t with
  | .var i => if live[i]? == some true then return .slot i else return .absent
  | .lam _ b _ t => return .fn (← genAt d n (b.live :: live) t)
  | .app f x => return .call (← go f) (← go x)
  | .pack (.sigma b c _ _) x y =>
    return .pair (← kept b.live (go x)) (← kept c.live (go y))
  | .split x _ t => return .split (← go x) (← genAt d n (true::true::live) t)
  | .intro k j xs =>
    let some row := (← family d k).rows[j]? | throw "unknown constructor"
    unless row.fields.length == xs.length do throw "constructor arity"
    return .node k j (← (row.fields.zip xs).mapM fun (f,x) =>
      if (f.binding k).mode.live then go x else pure .absent)
  | .elim k routes _ bs x =>
    let f ← family d k
    unless routes.length == bs.length && f.rows.length == bs.length do throw "branch count"
    let arms ← ((f.rows.zip routes).zip bs).mapM fun ((row,bits),b) => do
      let s := slots k (row.fields.zip bits)
      genAt d n (s ++ live) (← strip s.length b)
    return .elim routes arms (← go x)
  | .fam .. | .pi .. | .sigma .. | .univ _ => return .absent
  | .global k => throw s!"{k} is still a name"
  | .pack .. => throw "pair without its type"

def gen (d : Env) := genAt d limit

/-- The frame of an arm: each field, a recursive one with its result. -/
def enter (again : Value → E Value) : List (Value × Bool) → List Value → E (List Value)
  | [],g => .ok g
  | (x,false)::xs,g => enter again xs (x::g)
  | (x,true)::xs,g => do enter again xs ((← again x)::x::g)

mutual
def evalAt : Nat → List Value → Code → E Value
  | 0,_,_ => throw tooDeep
  | n+1,g,c => do
    let part := fun c => do
      let v ← evalAt n g c
      if v.isAbsent && !c.isAbsent then throw "a part of a pair does not exist at run time"
      return v
    match c with
    | .slot i =>
      match g[i]? with
      | some .absent | none => throw "read a value that does not exist at run time"
      | some v => return v
    | .absent => return .absent
    | .node k j xs => return .node k j (← xs.mapM (evalAt n g))
    | .pair x y => return .pair (← part x) (← part y)
    | .split x body =>
      let .pair a b ← evalAt n g x | throw "expected a pair"
      evalAt n (b::a::g) body
    | .fn body => return .fn g body
    | .call f x =>
      let .fn h body ← evalAt n g f | throw "expected a function"
      evalAt n ((← evalAt n g x)::h) body
    | .elim routes arms x => dispatchAt n g routes arms (← evalAt n g x)

def dispatchAt : Nat → List Value → List (List Bool) → List Code → Value → E Value
  | 0,_,_,_,_ => throw tooDeep
  | n+1,g,routes,arms,v => do
    let .node _ j xs := v | throw "expected a constructor"
    let some bits := routes[j]? | throw "unknown constructor"
    let some arm := arms[j]? | throw "unknown constructor"
    evalAt n (← enter (dispatchAt n g routes arms) (xs.zip bits) g) arm
end

def load (d : Env) (t : Expr) : E Value := do evalAt limit [] (← gen d [] t)

/-- The visible part of a result. -/
def viewAt (d : Env) : Nat → Value → E View
  | 0,_ => throw tooDeep
  | n+1,v => match v with
    | .node k j xs => do
      let some row := (← family d k).rows[j]? | throw "unknown constructor"
      let live := (row.fields.zip xs).filter fun (f,_) => (f.binding k).mode.live
      return .node k j (← live.mapM fun (_,x) => viewAt d n x)
    | .pair x y => do
      return .pair (← ([x,y].filter fun v => !v.isAbsent).mapM (viewAt d n))
    | .fn .. => throw "the result is a function"
    | .absent => throw "the result does not exist at run time"

def view (d : Env) := viewAt d limit

end Surface.Machine
