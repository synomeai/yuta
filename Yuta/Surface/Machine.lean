import Yuta.Kernel.UK25.Payload
import Yuta.Kernel.UK2.Compute
import Yuta.Kernel.OneContext.Module

/-! A small machine for checked functions, with function values. The binder
modes say what need not exist at run time. Such a part is `absent`, a type is
`absent` too, and every step on it gives `absent`, so the only failure is
running too deep. For every accepted term some depth is enough, and the result
shown is the kernel's (`Surface.Machine.runs`). -/
namespace Surface.Machine
open UK2 UK2.Expr UK25
open UK3 (Sub up)
open OneContext (Item)

/-- The families of a table, as the machine looks them up. -/
def families (d : Param.Sig) : Env := {families := d.fams.map fun f => (f.name,f.share.isSome,f.shape)}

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

/-- The names under a visible redex. What `x` stands for is computed when a type asks. -/
def bound (s : Sub) (x : Expr) : Sub
  | 0 => OneContext.place s x
  | i+1 => s i

def either : List Bool → List Bool → List Bool
  | [],r => r
  | l,[] => l
  | x::l,y::r => (x || y)::either l r

mutual
/-- The names in `t`. What is bound by a visible redex counts when its name does. -/
def free : Expr → List Bool
  | .var i => List.replicate i false ++ [true]
  | .global _ | .univ _ => []
  | .lam _ _ a t | .pi _ _ a t | .sigma _ _ a t => either (free a) (free t).tail
  | .app (.lam _ _ _ t) x => let r := free t; if r.headD false then either (free x) r.tail else r.tail
  | .app f x => either (free f) (free x)
  | .pack a x y => either (free a) (either (free x) (free y))
  | .split x m t => either (free x) (either (free m).tail (free t).tail.tail)
  | .fam _ xs | .intro _ _ xs => freeAll xs
  | .elim _ _ m bs x => either (free x) (either (free m) (freeAll bs))
def freeAll : List Expr → List Bool
  | [] => []
  | x::xs => either (free x) (freeAll xs)
end

/-- `live` says which slots may be read, and `s` what the names stand for in
types. The number bounds the depth. -/
def genAt (d : Env) : Nat → Sub → List Bool → Expr → E Code
  | 0,_,_,_ => throw tooDeep
  | n+1,s,live,t => do
  let go := genAt d n s live
  match t with
  | .var i => return if live[i]? == some true then .slot i else .absent
  | .lam _ b _ t => return .fn (← genAt d n (up s) (b.live :: live) t)
  -- A type in the body may need to know what the name stands for, and a value
  -- that nobody asks for is not made.
  | .app (.lam _ b _ t) x =>
    return .call (.fn (← genAt d n (bound s x) (b.live :: live) t)) (← only ((free t).headD false) (go x))
  | .app f x => return .call (← go f) (← go x)
  | .pack a x y =>
    let part := fun (b c : YutaUsage.Mode) => do
      return .pair b.live c.live (← only b.live (go x)) (← only c.live (go y))
    match a with
    | .sigma b c _ _ => part b c
    | _ =>
      let .sigma b c _ _ ← computeAt n (OneContext.place s a) | throw "expected the type of a pair"
      part b c
  | .split x _ t => return .split (← go x) (← genAt d n (up (up s)) (true::true::live) t)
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

/-! ### The entries of a module -/

/-- One value for each entry, newest first. An entry whose name is not marked,
or that `want` leaves out, gets `none`. -/
def entries (none : α) (want : Item → Bool) (one : List Item → List α → Expr → E α) : List Item → List Bool → E (List α)
  | [],_ => return []
  | i::is,r => match i.body with
    | some t => if r.headD false && want i then do
        let g ← entries none want one is (either (free t) r.tail)
        return (← one is g t)::g
      else return none::(← entries none want one is r.tail)
    | _ => return none::(← entries none want one is r.tail)

/-- The value of a term over the entries `is`, made from the values of these. -/
def evalIn (d : Env) (n : Nat) (is : List Item) (g : List Value) (t : Expr) : E Value := do
  evalAt n g (← genAt d n (fun i => (OneContext.scope is).sub i) (is.map (·.mode.live)) t)

def loadAt (d : Env) (n : Nat) (is : List Item) (t : Expr) : E Value := do
  evalIn d n is (← entries .absent (·.mode.live) (evalIn d n) is (free t)) t

def load (d : Env) := loadAt d limit

/-- What the kernel computes for the same term. -/
def answerAt (n : Nat) (is : List Item) (t : Expr) : E Expr := do
  Val.readback n 0 (← Val.eval n (← entries (.global "") (fun _ => true) (fun _ g t => Val.eval n g t) is (free t)) t)

def answer := answerAt limit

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
