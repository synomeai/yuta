import Yuta.Surface.Link

/-! UK-H48. **One relation for numbers, arrays and what is outside.** The code
is the code of `Surface.Machine`. What this machine may choose is how it holds
the values of a type, and there is one condition on that choice.

A representation of a type (`Rep`) is a pair

    intro : the constructor and its fields → a value
    out   : a value → its constructor and its fields

`v` stands for the data `C(x, …)` when `out v = (C, y, …)` and `y, …` stand for
`x, …`; at a function type, when it takes what stands for `x` to what stands for
`f(x)`. The condition: what `intro` makes, `out` opens. The machine only ever
uses `intro` for a constructor and `out` for a match, so this is all it can see.

- a number in one word: `out` divides, `intro` multiplies and adds;
- a piece of an array: `out` reads at the place it has come to;
- a file: `out` reads the file. It is a list that is not here yet;
- a program that asks: `out` is `ask`, with `next` in the field that takes the reply.

A faster way for a function (`Op`) is not another notion. It is one more value
that stands for the function, by the relation at the function type. So the
machine below has no case for numbers, arrays or arithmetic. Those are the
tables that it is given (`Shape.rep`, `Way.op`). -/
namespace Surface.Fast
open UK2
deriving instance BEq for Machine.Code
abbrev Code := Machine.Code

/-- A constructor of a type with numbers: where it starts, and its digits, each
with the place of its type in the table and how many values that has. -/
structure Digits where
  least : Nat
  fields : List (Nat × Nat)

inductive Kind where
  | plain
  /-- `size` is 0 when there is no end. The constructors by their tags. -/
  | num (size : Nat) (cs : Array Digits)
  /-- `End` and `More(b, r)` with a byte `b`. -/
  | list (end_ more byte : Nat)
  deriving Inhabited

structure Shape where
  name : String
  kind : Kind
  deriving Inhabited

mutual
inductive Value where
  | absent
  /-- Of the type `t`, held as a word. -/
  | num (t n : Nat)
  /-- Of the type `t`, held as the rest of an array. -/
  | piece (t : Nat) (b : ByteArray) (from_ : Nat)
  | node (t j : Nat) (xs : List Value)
  | pair (x y : Value)
  | fn (g : List Value) (c : Term)
  /-- A function by its faster way, by its place in the table, with what it got
  so far (the last first) and the code. -/
  | op (o : Nat) (got : List Value) (slow : Value)
inductive Term where
  | slot (i : Nat)
  | known (v : Value)
  | node (t j : Nat) (xs : List Term)
  | pair (x y : Term)
  | split (x b : Term)
  | fn (b : Term)
  | call (f x : Term)
  /-- A faster way with all that it takes, the last first, and the code. -/
  | prim (o : Nat) (xs : List Term) (slow : Value)
  | elim (routes : List (List Bool)) (arms : List Term) (x : Term)
end
instance : Inhabited Value := ⟨.absent⟩
instance : Inhabited Term := ⟨.known .absent⟩

/-- How the values of a type are held. `none` from `intro` is an ordinary node. -/
structure Rep where
  intro : Nat → List Value → Option Value := fun _ _ => none
  out : Value → Option (Nat × List Value) := fun _ => none
  deriving Inhabited

/-- A faster way. It gets its arguments with the last first, and may decline. -/
structure Op where
  arity : Nat
  run : List Value → Option Value
instance : Inhabited Op := ⟨⟨0,fun _ => none⟩⟩

structure Tables where
  reps : Array Rep
  ops : Array Op := #[]

def Tables.intro (s : Tables) (t j : Nat) (xs : List Value) : Value :=
  ((s.reps.getD t default).intro j xs).getD (.node t j xs)

def Tables.out (s : Tables) (v : Value) : Option (Nat × List Value) := match v with
  | .node _ j xs => some (j,xs)
  | .num t _ | .piece t .. => (s.reps.getD t default).out v
  | _ => none

variable (s : Tables)

mutual
def enter : Nat → Value → Value → E Value
  | 0,_,_ => throw Machine.tooDeep
  | n+1,f,x => match f with
    | .fn g body => eval n (x::g) body
    | .op o got slow =>
      let got := x::got
      let way := s.ops.getD o default
      if got.length < way.arity then return .op o got slow
      else match way.run got with
        | some v => return v
        | none => slowly n slow got.reverse
    | _ => return .absent
  termination_by n => (n,0)
def slowly : Nat → Value → List Value → E Value
  | _,f,[] => return f
  | 0,_,_ => throw Machine.tooDeep
  | n+1,f,x::xs => do slowly n (← enter n f x) xs
  termination_by n => (n,1)
def eval : Nat → List Value → Term → E Value
  | 0,_,_ => throw Machine.tooDeep
  | n+1,g,c => match c with
    | .slot i => return g.getD i .absent
    | .known v => return v
    | .node t j xs => return s.intro t j (← evalAll n g xs)
    | .pair x y => return .pair (← eval n g x) (← eval n g y)
    | .split x b => do
      match ← eval n g x with
      | .pair u v => eval n (v::u::g) b
      | _ => return .absent
    | .fn b => return .fn g b
    | .call f x => do enter n (← eval n g f) (← eval n g x)
    | .prim o xs slow => do
      let got ← evalAll n g xs
      match (s.ops.getD o default).run got with
      | some v => return v
      | none => slowly n slow got.reverse
    | .elim routes arms x => do dispatch n g routes arms (← eval n g x)
  termination_by n => (n,0)
def evalAll : Nat → List Value → List Term → E (List Value)
  | _,_,[] => return []
  | 0,_,_ => throw Machine.tooDeep
  | n+1,g,c::cs => return (← eval n g c)::(← evalAll n g cs)
  termination_by n => (n,1)
def dispatch : Nat → List Value → List (List Bool) → List Term → Value → E Value
  | 0,_,_,_,_ => throw Machine.tooDeep
  | n+1,g,routes,arms,v => match s.out v with
    | none => return .absent
    | some (j,xs) => match routes[j]?,arms[j]? with
      | some bits,some arm => feed n g routes arms arm g xs bits
      | _,_ => return .absent
  termination_by n => (n,0)
/-- The code of a case takes the fields, and after a recursive one its result. -/
def feed : Nat → List Value → List (List Bool) → List Term → Term → List Value → List Value → List Bool → E Value
  | 0,_,_,_,_,_,_,_ => throw Machine.tooDeep
  | n+1,g,routes,arms,.fn body,h,x::xs,true::bits => do
    let r ← dispatch n g routes arms x
    match body with
    | .fn body => feed n g routes arms body (r::x::h) xs bits
    | _ => do rest n g routes arms (← enter n (← eval n (x::h) body) r) xs bits
  | n+1,g,routes,arms,.fn body,h,x::xs,false::bits => feed n g routes arms body (x::h) xs bits
  | n+1,g,routes,arms,c,h,xs,bits => do rest n g routes arms (← eval n h c) xs bits
  termination_by n => (n,0)
def rest : Nat → List Value → List (List Bool) → List Term → Value → List Value → List Bool → E Value
  | 0,_,_,_,_,_,_ => throw Machine.tooDeep
  | n+1,g,routes,arms,f,x::xs,r::bits => do
    let f ← enter n f x
    if r then rest n g routes arms (← enter n f (← dispatch n g routes arms x)) xs bits
    else rest n g routes arms f xs bits
  | _+1,_,_,_,f,_,_ => return f
  termination_by n => (n,1)
end

/-! ### Numbers and pieces of an array -/

/-- The last constructor that does not start after `n`. -/
def tagOf (cs : Array Digits) (n : Nat) : Nat := Id.run do
  let mut best := 0
  let mut top := 0
  for h : i in [0:cs.size] do
    let l := cs[i].least
    if l ≤ n && top ≤ l then best := i; top := l
  return best

/-- The number that the digits write. What is not a digit gives none, and the
constructor stays a node, so that nothing here depends on types. -/
def Digits.join (c : Digits) (xs : List Value) : Option Nat := go xs c.fields 0
where
  go : List Value → List (Nat × Nat) → Nat → Option Nat
    | [],[],n => some (c.least+n)
    | .num u x::ys,(t,size)::fs,n => if u == t && (size == 0 || x < size) then go ys fs (n*size+x) else none
    | _,_,_ => none

def Digits.split (c : Digits) (n : Nat) : List Value := go c.fields.reverse (n-c.least) []
where
  go : List (Nat × Nat) → Nat → List Value → List Value
    | [],_,out => out
    | [(t,_)],n,out => .num t n::out
    | (t,size)::fs,n,out => go fs (n / size) (.num t (n % size)::out)

def Kind.rep (t : Nat) : Kind → Rep
  | .plain => {}
  | .num _ cs => {
      intro := fun j xs => do return .num t (← (← cs[j]?).join xs)
      out := fun | .num _ n => let j := tagOf cs n; (cs[j]?).map fun c => (j,c.split n) | _ => none }
  | .list end_ more byte => {
      out := fun
        | .piece _ b i => some (if h : i < b.size then (more,[.num byte b[i].toNat,.piece t b (i+1)]) else (end_,[]))
        | _ => none }

abbrev Shapes := Array Shape

def Shapes.tables (s : Shapes) : Tables := {reps := s.mapIdx fun t x => x.kind.rep t}

/-- What a function of numbers computes. -/
inductive Way where
  /-- `x + y + c`, as the carry and the rest. -/
  | add (bit t size : Nat)
  /-- `x + y`, without the carry. -/
  | plus (t size : Nat)
  /-- `size - 1 - x`. -/
  | flip (t size : Nat)
  /-- `a * digit + x * d`, for a digit `d` of the type `u`. -/
  | step (t size u digit : Nat)
  deriving Inhabited, BEq

def Way.op : Way → Op
  | .add bit t size => ⟨3,fun
    | [.num b c,.num t2 y,.num t1 x] =>
      if b == bit && t1 == t && t2 == t then
        let n := x+y+c
        some (if n < size then .pair (.num bit 0) (.num t n) else .pair (.num bit 1) (.num t (n-size)))
      else none
    | _ => none⟩
  | .plus t size => ⟨2,fun
    | [.num t2 y,.num t1 x] => if t1 == t && t2 == t then some (.num t ((x+y) % size)) else none
    | _ => none⟩
  | .flip t size => ⟨1,fun
    | [.num t1 x] => if t1 == t then some (.num t (size-1-x)) else none
    | _ => none⟩
  | .step t size u digit => ⟨3,fun
    | [.num t3 d,.num t2 x,.num t1 a] =>
      if t1 == t && t2 == t && t3 == u then some (.num t ((a*digit+x*d) % size)) else none
    | _ => none⟩

/-- A function of a small number, by all that it gives. -/
def table (t : Nat) (all : Array Value) : Op := ⟨1,fun
  | [.num u i] => if u == t then all[i]? else none
  | _ => none⟩

/-! ### Which functions have a faster way

They are found by their code: at the bits by trying every input, and at a type
with digits when the code goes from digit to digit with the way that was found
for the digits. So one step of an induction covers every size. A function that is
not found runs by its code. -/

/-- `C(xₖ₋₁, …, x₀)` with the last field in slot `at_`. -/
private def fns (k : Nat) (c : Code) : Code := (List.range k).foldl (fun c _ => .fn c) c
private def opening (k : Nat) (body : Code) (i : Nat) : Code := .elim [List.replicate k false] [fns k body] (.slot i)

/-- `x, y, c ↦` the digits from the lowest, each adder with the carry of the one before. -/
def addCode (name : String) (k digit : Nat) : Code :=
  -- After both are open there are 2k digits over c, y, x.
  let rec go : Nat → Nat → Code
    | 0,_ => .pair true true (.slot 1) (.node name 0 ((List.range k).reverse.map fun i => .slot (2*(k-1-i))))
    | m+1,i => .split (.call (.call (.call (.slot (digit+3+2*k+2*i)) (.slot (k+i+2*i))) (.slot (i+2*i)))
        (.slot (if i == 0 then 2*k else 1))) (go m (i+1))
  fns 3 (opening k (opening k (go k 0) (k+1)) 2)

def flipCode (name : String) (k digit : Nat) : Code :=
  .fn (opening k (.node name 0 ((List.range k).reverse.map fun i => .call (.slot (digit+1+k)) (.slot i))) 0)

/-- `a, x, d ↦` one step for each digit of `d`, the highest first. -/
def stepCode (k digit : Nat) : Code :=
  let body := (List.range k).reverse.foldl (fun a i => .call (.call (.call (.slot (digit+3+k)) a) (.slot (k+1))) (.slot i)) (.slot (k+2))
  fns 3 (opening k body 0)

/-- `x, y ↦ x + y` from the adder. -/
def plusCode (bit : String) (zero adder : Nat) : Code :=
  fns 2 (.split (.call (.call (.call (.slot (adder+2)) (.slot 1)) (.slot 0)) (.node bit zero [])) (.slot 0))

/-- `a, x, d ↦ a + a` or `a + a + x`, for a digit that is 0 or 1. -/
def firstCode (plus : Nat) : Code :=
  let twice : Code := .call (.call (.slot (plus+3)) (.slot 2)) (.slot 2)
  fns 3 (.elim [[],[]] [twice,.call (.call (.slot (plus+3)) twice) (.slot 1)] (.slot 0))

/-! ### Loading -/

/-- What is known of an entry: its value, and which way it has. -/
structure Entry where
  value : Value
  way : Option Way := none
  deriving Inhabited

def Shapes.find (s : Shapes) (k : String) : E Nat := match s.findIdx? (·.name == k) with
  | some i => return i
  | none => throw s!"unknown type {k}"

def Tables.arity (m : Tables) (o : Nat) : Nat := (m.ops.getD o default).arity

/-- The code, with the entries `g` in their places and the types as numbers. -/
def term (s : Shapes) (m : Tables) (g : Array Value) : Nat → Code → E Term
  | n,.slot i => return if i < n then .slot i else .known (g.getD (i-n) .absent)
  | _,.absent => return .known .absent
  | n,.node k j xs => do
    let t ← s.find k
    let xs ← xs.attach.mapM fun ⟨x,_⟩ => term s m g n x
    -- What has no fields, or only known ones, is made once.
    let known := xs.filterMap fun | .known v => some v | _ => none
    return if known.length == xs.length then .known (m.intro t j known) else .node t j xs
  | n,.pair _ _ x y => return .pair (← term s m g n x) (← term s m g n y)
  | n,.split x b => return .split (← term s m g n x) (← term s m g (n+2) b)
  | n,.fn b => return .fn (← term s m g (n+1) b)
  | n,.call f x => do
    let (f,x) := (← term s m g n f,← term s m g n x)
    return match f with
      | .known (.op o got slow) => if got.length+1 == m.arity o then .prim o (x::got.map .known) slow else .call f x
      | .call (.known (.op o [] slow)) y => if m.arity o == 2 then .prim o [x,y] slow else .call f x
      | .call (.call (.known (.op o [] slow)) z) y => if m.arity o == 3 then .prim o [x,y,z] slow else .call f x
      | _ => .call f x
  | n,.elim r arms x => return .elim r (← arms.attach.mapM fun ⟨a,_⟩ => term s m g n a) (← term s m g n x)

/-- Give a function its arguments. -/
def applyAll (s : Tables) (f : Value) (xs : List Value) : E Value := xs.foldlM (enter s limit) f

mutual
def same : Value → Value → Bool
  | .num t n,.num u m => t == u && n == m
  | .pair a b,.pair c d => same a c && same b d
  | .node t j xs,.node u k ys => t == u && j == k && sameAll xs ys
  | _,_ => false
def sameAll : List Value → List Value → Bool
  | [],[] => true
  | x::xs,y::ys => same x y && sameAll xs ys
  | _,_ => false
end

/-- Whether `o` and the function agree for all numbers below these bounds. -/
def agrees (s : Tables) (o : Way) (f : Value) (sizes : List (Nat × Nat)) : Bool :=
  let all := sizes.foldr (fun (t,n) rest => (List.range n).flatMap fun i => rest.map (Value.num t i::·)) [[]]
  all.all fun xs => match o.op.run xs.reverse,applyAll s f xs with
    | some v,.ok w => same v w
    | _,_ => false

/-- A type of digits: how many, and the type of each. -/
def digitsOf (s : Shapes) (t : Nat) : Option (Nat × Nat × Nat) := do
  let .num _ cs := (s.getD t default).kind | none
  let [c] := cs.toList | none
  let (u,b)::_ := c.fields | none
  guard (c.least == 0 && c.fields.all (· == (u,b)))
  return (c.fields.length,u,b)

/-- The faster way of a function, from its code. `g` are the older entries. -/
def find (s : Shapes) (m : Tables) (g : Array Entry) (c : Code) (f : Value) : Option Way := do
  let types := (List.range s.size).filterMap fun t => match (s.getD t default).kind with
    | .num (n+1) cs => some (t,n+1,cs)
    | _ => none
  let ops := (List.range g.size).filterMap fun i => (g.getD i default).way.map fun o => (i,o)
  let bits := types.filter fun (_,n,cs) => n == 2 && cs.all (·.fields.isEmpty)
  let small := (bits.flatMap fun (b,_,_) => types.flatMap fun (t,n,cs) =>
    if n ≤ 16 && cs.all (·.fields.isEmpty) then [(Way.add b t n,[(t,n),(t,n),(b,2)]),(Way.flip t n,[(t,n)])] else [])
  let first := small.findSome? fun (o,sizes) => if agrees m o f sizes then some o else none
  let more := fun _ => (types.findSome? fun (t,n,_) => do
      let (k,u,b) ← digitsOf s t
      let name := (s.getD t default).name
      ops.findSome? fun (i,o) => match o with
        | .add bit u' _ => if u' == u && c == addCode name k i then some (Way.add bit t n) else none
        | .flip u' _ => if u' == u && c == flipCode name k i then some (Way.flip t n) else none
        | .step t' size u' _ => if u' == u && c == stepCode k i then some (Way.step t' size t (b^k)) else none
        | _ => none) <|>
    ops.findSome? fun (i,o) => match o with
      | .add bit t n => do
        let .num _ cs := (s.getD bit default).kind | none
        if c == plusCode (s.getD bit default).name (tagOf cs 0) i then some (.plus t n) else none
      | .plus t n => bits.findSome? fun (b,_,cs) => if c == firstCode i && tagOf cs 0 == 0 then some (.step t n b 2) else none
      | _ => none
  first <|> more ()

/-- A function of a small number, asked for all of them. -/
def tabled (s : Shapes) (m : Tables) (f : Value) (ty : Expr) : Option Op := do
  let .pi _ _ (.fam k []) b := ty | none
  if b matches .pi .. then none
  let t ← s.findIdx? (·.name == k)
  let .num (n+1) _ := (s.getD t default).kind | none
  guard (n < 256)
  let all ← (List.range (n+1)).mapM fun i => (enter m limit f (.num t i)).toOption
  guard (all.all fun v => !(v matches .fn .. | .op ..))
  return table t all.toArray

/-- The entries of a module, newest first, each made from the older ones, and
the faster ways that were found. -/
def entries (s : Shapes) (d : UK2.Env) : List OneContext.Item → E (Tables × Array Entry)
  | [] => return (s.tables,#[])
  | i::is => do
    let (m,g) ← entries s d is
    let some t := i.body | return (m,#[default] ++ g)
    if !i.mode.live then return (m,#[default] ++ g)
    let .ok c := Machine.genAt d limit (fun i => (OneContext.scope is).sub i) (is.map (·.mode.live)) t | return (m,#[default] ++ g)
    let v ← eval m limit [] (← term s m (g.map (·.value)) 0 c)
    let way := find s m g c v
    let some o := (way.map Way.op).or (tabled s m v i.ty) | return (m,#[⟨v,none⟩] ++ g)
    return ({m with ops := m.ops.push o},#[⟨.op m.ops.size [] v,way⟩] ++ g)

/-- The types of the world, as the machine keeps their values. -/
def shapes (w : World) : Shapes := Id.run do
  let d := w.env.kernel
  let name := fun (k : String) => match d.entry (.fam k []) with | .fam k _ => k | _ => k
  let all := d.families.families
  let at_ := fun k => (all.findIdx? fun (n,_) => n == name k).getD 0
  let numeral := fun (i : Inst) => do
    let (cs,size) ← w.numbers i
    let tags ← (List.range i.ctors.length).mapM fun j => do
      let (c,_) ← i.ctors.find? (·.2 == j)
      let c ← cs.find? (·.name == c)
      return Digits.mk c.least (c.fields.map fun (f,n) => (at_ f.family,n.getD 0))
    return Kind.num (size.getD 0) tags.toArray
  let mut out := #[]
  for (k,_,f) in all do
    let num := w.insts.findSome? fun i => if name i.family == k then numeral i else none
    let kind := num.getD <| match f.rows with
      | [⟨[],_⟩,⟨[.stored b,.child _ _],_⟩] => (match b.ty with
        | .fam e [] => (match w.insts.findSome? fun i => if name i.family == e then numeral i else none with
          | some (.num 256 _) => .list 0 1 (at_ e)
          | _ => .plain)
        | _ => .plain)
      | _ => .plain
    out := out.push ⟨k,kind⟩
  return out

/-! ### The two machines -/

/-- Data of the machine of `yuta --run`, as this machine keeps it. -/
partial def pack (s : Shapes) (m : Tables) : Machine.Value → E Value
  | .node k j xs => do return m.intro (← s.find k) j (← xs.mapM (pack s m))
  | .pair _ _ x y => return .pair (← pack s m x) (← pack s m y)
  | .absent => return .absent
  | .fn .. => throw "a function cannot be handed over"

/-- And back. -/
partial def unpack (s : Shapes) (m : Tables) (v : Value) : E Machine.Value := do
  match v with
  | .absent => return .absent
  | .pair x y => return .pair true true (← unpack s m x) (← unpack s m y)
  | .num t _ | .piece t .. | .node t .. =>
    let some (j,xs) := m.out v | throw "not data"
    return .node (s.getD t default).name j (← xs.mapM (unpack s m))
  | _ => throw "a function cannot be handed over"

end Surface.Fast
