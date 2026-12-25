import research.UK25.Payload
import research.UK2.Compute

/-! A small machine for checked functions, with function values. The binder
modes say what need not exist at run time. Such a part is `absent`, a type is
`absent` too, and every step on it gives `absent`, so the only failure is
running too deep. For every accepted term some depth is enough, and the result
shown is the kernel's (`Surface.Machine.runs`). -/
namespace Surface.Machine
open UK2 UK2.Expr UK25

inductive Code where
  | slot (i : Nat)
  | absent
  | node (key : String) (tag : Nat) (args : List Code)
  /-- `l` and `r` say which part exists at run time. -/
  | pair (l r : Bool) (x y : Code)
  | split (x body : Code)
  | fn (body : Code)
  | call (f x : Code)
  /-- For each constructor, which fields are recursive, and a function of them. -/
  | elim (routes : List (List Bool)) (arms : List Code) (x : Code)
  deriving Repr, Inhabited

inductive Value where
  | absent
  | node (key : String) (tag : Nat) (args : List Value)
  | pair (l r : Bool) (x y : Value)
  | fn (frame : List Value) (body : Code)
  deriving Inhabited

def tooDeep : String := "the machine ran too deep"

def only (live : Bool) (code : E Code) : E Code := if live then code else return .absent

/-- `live` says which slots may be read. The number bounds the depth. -/
def genAt (d : Env) : Nat → List Bool → Expr → E Code
  | 0,_,_ => throw tooDeep
  | n+1,live,t => do
  let go := genAt d n live
  match t with
  | .var i => return if live[i]? == some true then .slot i else .absent
  | .lam _ b _ t => return .fn (← genAt d n (b.live :: live) t)
  | .app f x => return .call (← go f) (← go x)
  | .pack s x y =>
    let part := fun (b c : YutaUsage.Mode) => do
      return .pair b.live c.live (← only b.live (go x)) (← only c.live (go y))
    match s with
    | .sigma b c _ _ => part b c
    | _ =>
      let .sigma b c _ _ ← computeAt n s | throw "expected the type of a pair"
      part b c
  | .split x _ t => return .split (← go x) (← genAt d n (true::true::live) t)
  | .intro k j xs =>
    let some row := (← family d k).rows[j]? | throw "unknown constructor"
    return .node k j (← (row.fields.zip xs).mapM fun (f,x) => only (f.binding k).mode.live (go x))
  | .elim _ routes _ bs x => return .elim routes (← bs.mapM go) (← go x)
  | .fam .. | .pi .. | .sigma .. | .univ _ => return .absent
  | .global k => throw s!"{k} is still a name"

def gen (d : Env) := genAt d limit

/-- Gives a function the fields, and after a recursive one its result. -/
def feed (call : Value → Value → E Value) (again : Value → E Value) : Value → List (Value × Bool) → E Value
  | f,[] => return f
  | f,(x,r)::xs => do
    let f ← call f x
    if r then feed call again (← call f (← again x)) xs else feed call again f xs

def enter (go : List Value → Code → E Value) : Value → Value → E Value
  | .fn g body,x => go (x::g) body
  | _,_ => return .absent

mutual
def evalAt : Nat → List Value → Code → E Value
  | 0,_,_ => throw tooDeep
  | n+1,g,c => do
    let go := evalAt n g
    match c with
    | .slot i => return g[i]?.getD .absent
    | .absent => return .absent
    | .node k j xs => return .node k j (← xs.mapM go)
    | .pair l r x y => return .pair l r (← go x) (← go y)
    | .split x body =>
      match ← go x with
      | .pair _ _ a b => evalAt n (b::a::g) body
      | _ => return .absent
    | .fn body => return .fn g body
    | .call f x => enter (evalAt n) (← go f) (← go x)
    | .elim routes arms x => dispatchAt n g routes arms (← go x)

def dispatchAt : Nat → List Value → List (List Bool) → List Code → Value → E Value
  | 0,_,_,_,_ => throw tooDeep
  | n+1,g,routes,arms,v =>
    match v with
    | .node _ j xs =>
      match routes[j]?,arms[j]? with
      | some bits,some arm => do
        feed (enter (evalAt n)) (dispatchAt n g routes arms) (← evalAt n g arm) (xs.zip bits)
      | _,_ => return .absent
    | _ => return .absent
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
    | .pair l r x y => return .pair (← ((if l then [x] else []) ++ if r then [y] else []).mapM (viewAt d n))
    | .fn .. => throw "the result is a function"
    | .absent => throw "the result does not exist at run time"

def view (d : Env) := viewAt d limit

end Surface.Machine
