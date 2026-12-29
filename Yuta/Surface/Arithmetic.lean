import Yuta.Surface.Demand
import Yuta.Surface.Link

/-! Numeric layouts, polynomial recognition and small lookup tables for compilation.
All concrete samples and table rows are evaluated by Surface.Machine. -/
namespace Surface.Arithmetic
open UK2
open Machine (Code Value)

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

abbrev Shapes := Array Shape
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

/-- The last constructor that does not start after `n`. -/
def tagOf (cs : Array Digits) (n : Nat) : Nat := Id.run do
  let mut best := 0
  let mut top := 0
  for h : i in [0:cs.size] do
    let l := cs[i].least
    if l ≤ n && top ≤ l then best := i; top := l
  return best

def digitsAt (s : Shapes) (t j : Nat) : Option Digits := match (s.getD t default).kind with
  | .num _ cs => cs[j]?
  | _ => none

/-- Mixed-radix digits in constructor order. -/
def Digits.split (c : Digits) (n : Nat) : List (Nat × Nat) :=
  (c.fields.foldr (fun (t,size) (q,xs) => (q / size,(t,q % size)::xs)) (n-c.least,[])).2

/-- Numeric inputs for sampling the original function. -/
def numeral (s : Shapes) : Nat → Nat → Nat → Option Value
  | 0,_,_ => none
  | fuel+1,t,n => do
    let shape ← s[t]?
    let .num size cs := shape.kind | none
    guard (size == 0 || n < size)
    let j := tagOf cs n
    let c ← cs[j]?
    return .node shape.name j (← (c.split n).mapM fun (u,x) => numeral s fuel u x)

/-- Read a numeric constructor tree, checking the type of each digit. -/
def number (s : Shapes) (t : Nat) : Value → Option Nat
  | .node key j xs => do
    guard ((← s[t]?).name == key)
    let c ← digitsAt s t j
    guard (xs.length == c.fields.length)
    let n ← (xs.attach.zip c.fields).foldlM (fun n (⟨x,_⟩,u,size) => do
      let digit ← number s u x
      guard (size == 0 || digit < size)
      return n*size+digit) 0
    return c.least+n
  | _ => none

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

/-- A concrete answer, with its full result shape. -/
def answer (s : Shapes) : Value → Option (Out × Nat)
  | .node k j xs => do
    let t ← s.findIdx? (·.name == k)
    let .num (n+1) _ := (s.getD t default).kind | none
    return (.num t (n+1),← number s t (.node k j xs))
  | .pair _ _ x y => do
    let (a,p) ← answer s x
    let (b,q) ← answer s y
    return (.pair a b,p*b.size+q)
  | _ => none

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
  table : Option (Array Value) := none
  deriving Inhabited

/-- A value with unknown numbers in it. -/
inductive Sym where
  | absent
  | num (t : Nat) (p : Poly)
  | node (t j : Nat) (xs : List Sym)
  | pair (x y : Sym)
  | fn (g : List Sym) (c : Code)
  | way (w : Way) (got : List Poly)
instance : Inhabited Sym := ⟨.absent⟩

/-- Why a run stops: an unknown number has to be opened, or it is not arithmetic. -/
inductive Stop where
  | opens (v : Var) (t : Nat)
  | no

/-- The unknown numbers that were opened: their type and constructor. -/
abbrev Path := List (Var × Nat × Nat)

/-- A run counts the unknowns that it has made. -/
abbrev Run := StateT Nat (Except Stop)

/-- Numeric layouts and case assumptions for one symbolic path. -/
structure Known where
  shapes : Shapes
  path : Path := []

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
    | .way w got => do
      let .num t p := x | throw .no
      let some (u,_) := w.args[got.length]? | throw .no
      if t != u then throw .no
      let ps := p::got
      if ps.length < w.args.length then return .way w ps else w.sym ps.reverse
    | _ => throw .no
def Known.eval (k : Known) : Nat → List Sym → Code → Run Sym
  | 0,_,_ => throw .no
  | n+1,g,c => match c with
    | .slot i => here g[i]?
    | .absent => return .absent
    | .node key j xs => do
      let t ← here (k.shapes.findIdx? (·.name == key))
      let xs ← xs.mapM (k.eval n g)
      match (k.shapes.getD t default).kind with
      | .num .. =>
        let c ← here (digitsAt k.shapes t j)
        let ps ← here (xs.mapM fun | .num u p => some (u,p) | _ => none)
        if ps.map (·.1) == c.fields.map (·.1) then return .num t (written c (ps.map (·.2))) else throw .no
      | _ => return .node t j xs
    | .pair _ _ x y => return .pair (← k.eval n g x) (← k.eval n g y)
    | .split x b => do
      match ← k.eval n g x with
      | .pair u v => k.eval n (v::u::g) b
      | _ => throw .no
    | .fn b => return .fn g b
    | .call f x => do k.enter n (← k.eval n g f) (← k.eval n g x)
    | .elim routes arms x => do
      let (j,xs) ← k.opened (← k.eval n g x)
      if (routes.getD j []).any id then throw .no
      xs.foldlM (k.enter n) (← k.eval n g (← here arms[j]?))
/-- The constructor and the fields. -/
def Known.opened (k : Known) : Sym → Run (Nat × List Sym)
  | .node _ j xs => return (j,xs)
  | .num t p => match p.const?,p with
    | some c,_ => do
      let .num _ cs := (k.shapes.getD t default).kind | throw .no
      let j := tagOf cs c.toNat
      let d ← here cs[j]?
      return (j,(d.split c.toNat).map fun (u,n) => .num u (.const n))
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

def Known.result (k : Known) (f : Sym) (args : List (Nat × Nat)) : Except Stop (Out × Poly) := do
  let xs := (List.range args.length).zip args |>.map fun (i,t,_) => Sym.num t (.var (.arg i))
  let (r,_) ← (xs.foldlM (k.enter 1000) f : Run Sym) 0
  match r.read k.shapes with | some r => return r | none => throw .no

/-- Whether the code computes `w`, for every number on this path. -/
def Known.holds (k : Known) (f : Sym) (w : Way) : Nat → Bool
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
  -- Reuse each partial application for all suffixes of its input vector.
  let rec go : Nat → List (Nat × Nat) → Value → Option (Out × Poly)
    | _,[],v => do
      let (out,n) ← answer k.shapes v
      return (out,.const n)
    | i,(t,n)::rest,g => do
      let sample : Nat → Option (Out × Poly) := fun x => do
        let v ← numeral k.shapes limit t x
        let h ← (Machine.enter (Machine.evalAt limit) g v).toOption
        go (i+1) rest h
      let (out,p) ← sample 0
      if n == 1 then return (out,p)
      let (_,q) ← sample 1
      return (out,p.add ((q.add (p.mul (.const (-1)))).mul (.var (.arg i))))
  let (out,p) ← go 0 args f
  let size : Int := out.size
  -- Of the factors that do the same modulo the size, the one nearest to 0.
  return ⟨args,out,p.filterMap fun (m,c) =>
    let c := if m.isEmpty || 2*c.natAbs ≤ size then c else c.bmod out.size
    if c == 0 then none else some (m,c)⟩

/-- The faster way of a function, from its code. -/
def find (k : Known) (v : Value) (f : Sym) (ty : Expr) : Option Way := do
  let args := signature k.shapes ty
  guard (0 < args.length && args.length ≤ 6)
  if let .error .no := k.result f args then none
  let w ← guess k v args
  guard (k.holds f w 1000)
  return w

/-- Sample every argument of a small unary function once. -/
def tabled (s : Shapes) (f : Value) (ty : Expr) : Option (Array Value) := do
  let .pi _ _ (.fam k []) b := ty | none
  if b matches .pi .. then none
  let t ← s.findIdx? (·.name == k)
  let .num (n+1) _ := (s.getD t default).kind | none
  guard (n < 256)
  let all ← (Array.range (n+1)).mapM fun i => do
    let x ← numeral s limit t i
    (Machine.enter (Machine.evalAt limit) f x).toOption
  guard (all.all fun v => !(v matches .fn ..))
  return all

/-- Keep symbolic bindings alongside the concrete frame, sharing both tails. -/
def entriesWithDemands (s : Shapes) (d : UK2.Env) (items : List OneContext.Item) : E (List Entry × Machine.Demands) := do
  let mut demands := default
  let mut values := []
  let mut symbols := []
  let mut result := []
  let mut older : List OneContext.Item := []
  for i in items.reverse do
    let (code,next) := match i.mode.live,i.body with
      | true,some t =>
        let (r,ds) := Machine.prepareCode demands d limit (fun j => (OneContext.scope older).sub j)
          (older.map (fun (item : OneContext.Item) => item.mode.live)) t
        (r.toOption,ds)
      | _,_ => (none,demands)
    demands := next
    let c := code.getD .absent
    let v ← Machine.evalAt limit values c
    let k : Known := {shapes := s}
    -- Bind aliases and structured constants in the same symbolic environment.
    let sym := match k.eval 1000 symbols c 0 with
      | .ok (x,0) => x
      | _ => match answer s v with
        | some (.num t _,n) => .num t (.const n)
        | _ => .absent
    let way := find k v sym i.ty
    let table := if way.isSome || code.isNone then none else tabled s v i.ty
    result := {value := v, way, table : Entry}::result
    older := i::older
    values := v::values
    symbols := (match way with | some w => .way w [] | none => sym)::symbols
  return (result,demands)

def entries (s : Shapes) (d : UK2.Env) (items : List OneContext.Item) : E (List Entry) :=
  Prod.fst <$> entriesWithDemands s d items

end Surface.Arithmetic
