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
  /-- `End` and `More(b, r)` with a byte `b`. `there` says which fields of `More`
  exist when the program runs: only `b` and `r`, in this order. -/
  | list (end_ more byte : Nat) (there : List Bool)
  deriving Inhabited

/-- All fields, from those that exist. -/
def spread (none_ : α) : List Bool → List α → List α
  | [],_ => []
  | true::bs,x::xs => x::spread none_ bs xs
  | _::bs,xs => none_::spread none_ bs xs

/-- The fields that exist. -/
def gather (there : List Bool) (xs : List α) : List α :=
  (there.zip xs).filterMap fun (b,x) => if b then some x else none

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
  /-- The result of a recursion on `x`, not computed yet. Only a slot holds one. -/
  | later (g : List Value) (routes : List (List Bool)) (arms : List Term) (x : Value)
inductive Term where
  | slot (i : Nat)
  | known (v : Value)
  | node (t j : Nat) (xs : List Term)
  | pair (x y : Term)
  | split (x b : Term)
  | fn (b : Term)
  /-- As `fn`, for the result of a recursion that is computed where it is used. -/
  | after (b : Term)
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
    | .slot i => match g.getD i .absent with
      | .later g routes arms x => dispatch n g routes arms x
      | v => return v
    | .known v => return v
    | .node t j xs => return s.intro t j (← evalAll n g xs)
    | .pair x y => return .pair (← eval n g x) (← eval n g y)
    | .split x b => do
      match ← eval n g x with
      | .pair u v => eval n (v::u::g) b
      | _ => return .absent
    | .fn b | .after b => return .fn g b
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
  | n+1,g,routes,arms,.fn (.after body),h,x::xs,true::bits => feed n g routes arms body (.later g routes arms x::x::h) xs bits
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
  | .list end_ more byte there => {
      out := fun
        | .piece _ b i => some (if h : i < b.size then (more,spread .absent there [.num byte b[i].toNat,.piece t b (i+1)]) else (end_,[]))
        | _ => none }

abbrev Shapes := Array Shape

def Shapes.tables (s : Shapes) : Tables := {reps := s.mapIdx fun t x => x.kind.rep t}

/-! ### What a function of numbers computes

One form for all of them: **the result, read as one number, is a polynomial in
the arguments, modulo how many results there are.** A pair is read like two
digits, the first one higher.

    add(x, y, c) = (c', r)     2^n·c' + r = x + y + c
    not(x) = r                 r = (2^n - 1) - x
    step(a, x, d) = r          r = 256·a + x·d
    ten(r, x) = (q, r')        10·q + r' = 256·r + x -/

/-- An unknown number: an argument, a field of an unknown number that was
opened as a constructor of the type `t`, or one that came up on the way. -/
inductive Var where
  | arg (i : Nat)
  | field (v : Var) (t i : Nat)
  | made (n : Nat)
  deriving BEq, DecidableEq, Inhabited

/-- A sum of products, each with its factor. -/
abbrev Poly := List (List Var × Int)
namespace Poly
def put (m : List Var) (c : Int) : Poly → Poly
  | [] => if c == 0 then [] else [(m,c)]
  | (n,d)::p => if m.isPerm n then (if c+d == 0 then p else (n,c+d)::p) else (n,d)::put m c p
def const (c : Int) : Poly := put [] c []
def var (v : Var) : Poly := [([v],1)]
def add (p q : Poly) : Poly := q.foldl (fun r (m,c) => r.put m c) p
def mul (p q : Poly) : Poly := p.foldl (fun r (m,c) => q.foldl (fun r (n,d) => r.put (m++n) (c*d)) r) []
/-- With a polynomial for each unknown. -/
def subst (f : Var → Poly) (p : Poly) : Poly :=
  p.foldl (fun r (m,c) => r.add (m.foldl (fun q v => q.mul (f v)) (const c))) []
def at_ (f : Var → Int) (p : Poly) : Int := p.foldl (fun r (m,c) => r + m.foldl (fun q v => q * f v) c) 0
def const? : Poly → Option Int
  | [] => some 0
  | [([],c)] => some c
  | _ => none
end Poly

/-- The numbers of a result. -/
inductive Out where
  | num (t size : Nat)
  | pair (a b : Out)
  deriving BEq, Inhabited
def Out.size : Out → Nat
  | .num _ n => n
  | .pair a b => a.size * b.size
def Out.value : Out → Nat → Value
  | .num t _,n => .num t n
  | .pair a b,n => .pair (a.value (n / b.size)) (b.value (n % b.size))

structure Way where
  /-- The types of the arguments, and how many values each has. -/
  args : List (Nat × Nat)
  out : Out
  poly : Poly
  deriving Inhabited

/-- As a person writes it. -/
def Way.show (w : Way) : String :=
  let names := fun | .arg i => (["x","y","z","u","v","w"][i]?).getD "?" | _ => "?"
  s!"{" + ".intercalate (w.poly.map fun (m,c) => "·".intercalate ((if c == 1 && !m.isEmpty then [] else [toString c]) ++ m.map names))} mod {w.out.size}"

/-- The product of the numbers at these places. -/
def product (xs : List Value) : List Nat → Nat → Nat
  | [],r => r
  | i::is,r => match xs.getD i .absent with
    | .num _ n => product xs is (r*n)
    | _ => 0
def total (xs : List Value) : List (Nat × List Nat) → Nat → Nat
  | [],r => r
  | (c,is)::p,r => total xs p (r + product xs is c)
def typed : List Nat → List Value → Bool
  | [],[] => true
  | t::ts,.num u _::xs => t == u && typed ts xs
  | _,_ => false

/-- The products with a factor of this sign, over the places of the arguments
when the last comes first. -/
def Way.part (w : Way) (sign : Int) : List (Nat × List Nat) :=
  w.poly.filterMap fun (m,c) =>
    if 0 < sign*c then some ((sign*c).toNat,m.map fun | .arg i => w.args.length-1-i | _ => w.args.length) else none

/-- The same with words. The arguments come with the last first. -/
def Way.op (w : Way) : Op :=
  let (plus,minus,size,types) := (w.part 1,w.part (-1),w.out.size,w.args.reverse.map (·.1))
  ⟨w.args.length,fun xs =>
    if typed types xs then
      let n := total xs plus 0
      let n := match minus with | [] => n | _ => n + (size - total xs minus 0 % size)
      some (w.out.value (if n < size then n else n % size))
    else none⟩

/-- A function of a small number, by all that it gives. -/
def table (t : Nat) (all : Array Value) : Op := ⟨1,fun
  | [.num u i] => if u == t then all[i]? else none
  | _ => none⟩

/-! ### Which functions have a faster way

The code is run with unknown numbers. A number is then a polynomial. A match
on an unknown number asks which constructor it is, and each is tried: the number
becomes `least + Σ field·place`. A call of a function that has a way gives new
unknowns for the higher parts of its result, and the equation gives the lowest.
What is left at the end is compared as polynomials. So there is no form that the
code must have, and one run covers every size. A function that is not found runs
by its code. -/

/-! ### Loading -/

/-- What is known of an entry: its value, and which way it has. -/
structure Entry where
  value : Value
  way : Option Way := none
  deriving Inhabited

def Shapes.find (s : Shapes) (k : String) : E Nat := match s.findIdx? (·.name == k) with
  | some i => return i
  | none => throw s!"unknown type {k}"

/-- How often a slot is used at most, on one way through the term. -/
partial def uses (i : Nat) : Term → Nat
  | .slot j => if i == j then 1 else 0
  | .known _ => 0
  | .node _ _ xs | .prim _ xs _ => (xs.map (uses i)).sum
  | .pair x y | .call x y => uses i x + uses i y
  | .split x b => uses i x + uses (i+2) b
  | .fn b | .after b => uses (i+1) b
  | .elim routes arms x =>
    let us := arms.map (uses i)
    uses i x + if routes.all (·.all (!·)) then us.foldl max 0 else 2*us.sum

/-- The recursive results of an arm that are used at most once wait for that use. -/
partial def waiting : List Bool → Term → Term
  | true::bits,.fn (.fn b) => .fn (if uses 0 b ≤ 1 then .after (waiting bits b) else .fn (waiting bits b))
  | false::bits,.fn b => .fn (waiting bits b)
  | _,t => t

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
  | n,.elim r arms x => return .elim r (List.zipWith waiting r (← arms.attach.mapM fun ⟨a,_⟩ => term s m g n a)) (← term s m g n x)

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

/-- A value with unknown numbers in it. -/
inductive Sym where
  | absent
  | num (t : Nat) (p : Poly)
  | node (t j : Nat) (xs : List Sym)
  | pair (x y : Sym)
  | fn (g : List Sym) (c : Term)
  | op (o : Nat) (got : List Sym) (slow : Value)
instance : Inhabited Sym := ⟨.absent⟩

/-- Why a run stops: an unknown number has to be opened, or it is not arithmetic. -/
inductive Stop where
  | opens (v : Var) (t : Nat)
  | no

/-- The unknown numbers that were opened: their type and constructor. -/
abbrev Path := List (Var × Nat × Nat)

/-- A run counts the unknowns that it has made. -/
abbrev Run := StateT Nat (Except Stop)

/-- What a run knows: the types, the machine, the ways by their places in the
table of the machine, and the path. -/
structure Known where
  shapes : Shapes
  tables : Tables
  ways : Array (Option Way)
  path : Path := []

def digitsAt (s : Shapes) (t j : Nat) : Option Digits := match (s.getD t default).kind with
  | .num _ cs => cs[j]?
  | _ => none

/-- `least + Σ field·place`. -/
def written (c : Digits) (xs : List Poly) : Poly :=
  ((xs.zip c.fields).foldl (fun (n : Poly) (x,_,size) => (n.mul (.const size)).add x) []).add (.const c.least)

/-- An unknown number by the fields that it was opened to. -/
def Known.expand (k : Known) : Nat → Var → Poly
  | 0,v => .var v
  | n+1,v => match k.path.find? (·.1 == v) with
    | some (_,t,j) => match digitsAt k.shapes t j with
      | some c => written c ((List.range c.fields.length).map fun i => k.expand n (.field v t i))
      | none => .var v
    | none => .var v

mutual
def Sym.of : Value → Option Sym
  | .absent => some .absent
  | .num t n => some (.num t (.const n))
  | .piece .. | .later .. => none
  | .node t j xs => return .node t j (← Sym.ofAll xs)
  | .pair x y => return .pair (← Sym.of x) (← Sym.of y)
  | .fn g c => return .fn (← Sym.ofAll g) c
  | .op o got slow => return .op o (← Sym.ofAll got) slow
def Sym.ofAll : List Value → Option (List Sym)
  | [] => some []
  | x::xs => return (← Sym.of x)::(← Sym.ofAll xs)
end

def here (x : Option α) : Run α := match x with | some x => return x | none => throw .no
def fresh : Run Poly := fun n => .ok (.var (.made n),n+1)

/-- The least and the greatest value of a way, each argument between bounds. A
polynomial that has each argument at most once in a product has them at corners. -/
def Way.bounds (w : Way) (sides : List (Int × Int)) : Int × Int :=
  let corners := sides.foldr (fun (a,b) r => r.flatMap fun xs => [a::xs,b::xs]) [[]]
  let all := corners.map fun xs => w.poly.at_ fun | .arg i => xs.getD i 0 | _ => 0
  (all.foldl min (all.headD 0),all.foldl max (all.headD 0))

/-- A number `p` as the parts of a result: the higher ones are new. -/
def Out.parts : Out → Poly → Run Sym
  | .num t _,p => return .num t p
  | .pair a b,p => do
    let (x,high) ← go a
    return .pair x (← b.parts (p.add (high.mul (.const (-b.size)))))
where
  go : Out → Run (Sym × Poly)
    | .num t _ => do let v ← fresh; return (.num t v,v)
    | .pair a b => do
      let (x,p) ← go a
      let (y,q) ← go b
      return (.pair x y,(p.mul (.const b.size)).add q)

/-- The result of a way for these arguments, the first one first. It is exact
when the polynomial stays within one multiple of the size, and otherwise that
multiple is one more unknown. -/
def Way.sym (w : Way) (ps : List Poly) : Run Sym := do
  let size : Int := w.out.size
  let (low,high) := w.bounds <| (ps.zip w.args).map fun (p,_,n) => match p.const? with
    | some c => (c,c)
    | none => (0,(n : Int)-1)
  let turns ← if low / size == high / size then pure (Poly.const (low / size)) else fresh
  let p := (w.poly.subst fun | .arg i => ps.getD i [] | v => .var v).add (turns.mul (.const (-size)))
  -- What a way computes is short, and a long sum takes long to work with.
  if p.length > 200 then throw .no
  w.out.parts p

mutual
def Known.enter (k : Known) : Nat → Sym → Sym → Run Sym
  | 0,_,_ => throw .no
  | n+1,f,x => match f with
    | .fn g body => k.eval n (x::g) body
    | .op o got slow =>
      let got := x::got
      if got.length < (k.tables.ops.getD o default).arity then return .op o got slow else k.fast n o got slow
    | _ => throw .no
/-- By the way when there is one, and by the code otherwise. -/
def Known.fast (k : Known) : Nat → Nat → List Sym → Value → Run Sym
  | 0,_,_,_ => throw .no
  | n+1,o,got,slow => do
    let nums := got.reverse.mapM fun | .num t p => some (t,p) | _ => none
    match k.ways.getD o none,nums with
    | some w,some nums =>
      if nums.map (·.1) == w.args.map (·.1) then w.sym (nums.map (·.2))
      else throw .no
    | _,_ => got.reverse.foldlM (k.enter n) (← here (Sym.of slow))
def Known.eval (k : Known) : Nat → List Sym → Term → Run Sym
  | 0,_,_ => throw .no
  | n+1,g,c => match c with
    | .slot i => here g[i]?
    | .known v => here (Sym.of v)
    | .node t j xs => do
      let xs ← xs.mapM (k.eval n g)
      match (k.shapes.getD t default).kind with
      | .num .. =>
        let c ← here (digitsAt k.shapes t j)
        let ps ← here (xs.mapM fun | .num u p => some (u,p) | _ => none)
        if ps.map (·.1) == c.fields.map (·.1) then return .num t (written c (ps.map (·.2))) else throw .no
      | _ => return .node t j xs
    | .pair x y => return .pair (← k.eval n g x) (← k.eval n g y)
    | .split x b => do
      match ← k.eval n g x with
      | .pair u v => k.eval n (v::u::g) b
      | _ => throw .no
    | .fn b => return .fn g b
    -- The result of a recursion.
    | .after _ => throw .no
    | .call f x => do k.enter n (← k.eval n g f) (← k.eval n g x)
    | .prim o xs slow => do k.fast n o (← xs.mapM (k.eval n g)) slow
    | .elim routes arms x => do
      let (j,xs) ← k.opened (← k.eval n g x)
      if (routes.getD j []).any id then throw .no
      xs.foldlM (k.enter n) (← k.eval n g (← here arms[j]?))
/-- The constructor and the fields. -/
def Known.opened (k : Known) : Sym → Run (Nat × List Sym)
  | .node _ j xs => return (j,xs)
  | .num t p => match p.const?,p with
    | some c,_ => do
      let (j,xs) ← here (k.tables.out (.num t c.toNat))
      return (j,← here (Sym.ofAll xs))
    | _,[([v],1)] => match k.path.find? (fun (u,a,_) => u == v && a == t) with
      | some (_,_,j) => do
        let c ← here (digitsAt k.shapes t j)
        return (j,(List.range c.fields.length).zip c.fields |>.map fun (i,u,_) => .num u (.var (.field v t i)))
      | none => throw (.opens v t)
    | _,_ => throw .no
  | _ => throw .no
end

/-- A result as one number. -/
def Sym.read (s : Shapes) : Sym → Option (Out × Poly)
  | .num t p => match (s.getD t default).kind with
    | .num (n+1) _ => some (.num t (n+1),p)
    | _ => none
  | .pair x y => do
    let (a,p) ← x.read s
    let (b,q) ← y.read s
    return (.pair a b,(p.mul (.const b.size)).add q)
  | _ => none

def Known.result (k : Known) (f : Value) (args : List (Nat × Nat)) : Except Stop (Out × Poly) := do
  let xs := (List.range args.length).zip args |>.map fun (i,t,_) => Sym.num t (.var (.arg i))
  let (r,_) ← (do xs.foldlM (k.enter 1000) (← here (Sym.of f)) : Run Sym) 0
  match r.read k.shapes with | some r => return r | none => throw .no

/-- Whether the code computes `w`, for every number on this path. -/
def Known.holds (k : Known) (f : Value) (w : Way) : Nat → Bool
  | 0 => false
  | n+1 => match k.result f w.args with
    | .ok (out,p) => out == w.out && ((p.add (w.poly.mul (.const (-1)))).subst (k.expand 100)).all fun (_,c) => c % (w.out.size : Int) == 0
    | .error (.opens v t) => match (k.shapes.getD t default).kind with
      | .num _ cs => (List.range cs.size).all fun j => holds {k with path := (v,t,j)::k.path} f w n
      | _ => false
    | .error .no => false

/-- The arguments of a function that takes only numbers. -/
def signature (s : Shapes) : Expr → List (Nat × Nat)
  | .pi _ _ (.fam k []) b => match s.findIdx? (·.name == k) with
    | some t => match (s.getD t default).kind with
      | .num (n+1) _ => (t,n+1)::signature s b
      | _ => []
    | none => []
  | _ => []

/-- The only polynomial that can do, from what the function gives at 0 and 1. -/
def guess (k : Known) (f : Value) (args : List (Nat × Nat)) : Option Way := do
  let rec go : Nat → List (Nat × Nat) → List Value → Option (Out × Poly)
    | _,[],xs => do
      let v ← (applyAll k.tables f xs.reverse).toOption
      (← Sym.of v).read k.shapes
    | i,(t,n)::rest,xs => do
      let (out,p) ← go (i+1) rest (.num t 0::xs)
      if n == 1 then return (out,p)
      let (_,q) ← go (i+1) rest (.num t 1::xs)
      return (out,p.add ((q.add (p.mul (.const (-1)))).mul (.var (.arg i))))
  let (out,p) ← go 0 args []
  let size : Int := out.size
  -- Of the factors that do the same modulo the size, the one nearest to 0.
  return ⟨args,out,p.filterMap fun (m,c) =>
    let c := if m.isEmpty || 2*c.natAbs ≤ size then c else c.bmod out.size
    if c == 0 then none else some (m,c)⟩

/-- The faster way of a function, from its code. -/
def find (k : Known) (f : Value) (ty : Expr) : Option Way := do
  let args := signature k.shapes ty
  guard (0 < args.length && args.length ≤ 6)
  if let .error .no := k.result f args then none
  let w ← guess k f args
  guard (k.holds f w 1000)
  return w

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

/-- The ways by their places in the table of the machine. -/
def ways (g : Array Entry) : Array (Option Way) :=
  g.toList.reverse.toArray.filterMap fun e => if e.value matches .op .. then some e.way else none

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
    let way := find ⟨s,m,ways g,[]⟩ v i.ty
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
  -- The byte of a list, and which fields exist. What does not exist can say how
  -- long the list is, or anything else that is a value.
  let list := fun (f : Family) => do
    let [⟨ends,_⟩,⟨fs,_⟩] := f.rows | none
    let live := fun | Field.stored b => b.mode.live | .child m _ => m.live
    let [.stored b,.child _ _] := fs.filter live | none
    let .fam e [] := b.ty | none
    let some (.num 256 _) := w.insts.findSome? fun i => if name i.family == e then numeral i else none | none
    guard (ends.isEmpty && f.indices.all (· matches .fam ..))
    return Kind.list 0 1 (at_ e) (fs.map live)
  let mut out := #[]
  for (k,_,f) in all do
    let num := w.insts.findSome? fun i => if name i.family == k then numeral i else none
    let kind := (num.or (list f)).getD .plain
    out := out.push ⟨k,kind⟩
  return out

/-! ### The two machines -/

/-- Data of the machine of `yuta run`, as this machine keeps it. -/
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
