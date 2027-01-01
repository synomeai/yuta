/-! Code on words of 64 bits, and its WebAssembly. A function only computes: what
it reads never changes, and nothing can tell whether it ran. So the same
expression is the same value, what nobody uses goes away, and a call at the end
is a jump (`Fn.tidy`). -/
namespace Surface.Wasm

inductive Operand where
  | var (i : Nat)
  | const (n : Nat)
  deriving BEq, Inhabited, Repr

inductive Op where
  | add | sub | mul | div | rem | shl | shr | and | lt | ge | ne
  /-- Stops when the sum is more than a word. -/
  | addTrap
  /-- The next byte of a row whose bytes nothing else has: the one before is free now. -/
  | step
  deriving BEq, Repr

def wordSize := 2^64

/-- What two words give; nothing when it stops. -/
def Op.run : Op → Nat → Nat → Option Nat
  | .add,x,y | .step,x,y => some ((x+y) % wordSize)
  | .addTrap,x,y => if x+y < wordSize then some (x+y) else none
  | .sub,x,y => some ((x+wordSize-y%wordSize) % wordSize)
  | .mul,x,y => some (x*y % wordSize)
  | .div,x,y => if y == 0 then none else some (x/y)
  | .rem,x,y => if y == 0 then none else some (x%y)
  | .shl,x,y => some (x <<< (y % 64) % wordSize)
  | .shr,x,y => some (x >>> (y % 64))
  | .and,x,y => some (x &&& y)
  | .lt,x,y => some (if x < y then 1 else 0)
  | .ge,x,y => some (if x ≥ y then 1 else 0)
  | .ne,x,y => some (if x != y then 1 else 0)

/-- A source radix may exceed one word. Only in-range shifts implement
division directly, since Wasm reduces the shift distance modulo 64. -/
theorem Op.div_pow_two {x : Nat} (hx : x < wordSize) (k : Nat) :
    Op.div.run x (2^k) = if k < 64 then Op.shr.run x k else some 0 := by
  have pos := Nat.two_pow_pos k
  simp only [Op.run, beq_iff_eq, Nat.ne_of_gt pos, ite_false]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
  · rename_i h
    exact congrArg some (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))))

/-- The static tables together with their address. Smaller words can encode
constructors without fields. The heap begins after the tables. -/
structure Tables where
  start : Nat
  bytes : ByteArray

def dataStart (count : Nat) := (max 1 count + 7) / 8 * 8

def Tables.empty : Tables := ⟨dataStart 0,.empty⟩

inductive Exp where
  | bin (o : Op) (x y : Operand)
  | load (p : Operand) (off : Nat)
  | load8 (p : Operand) (off : Nat)
  /-- Which constructor: the word itself, or the first word at the place. -/
  | tag (p : Operand)
  /-- Equality of the words alone does not justify sharing a cell. The
  constructor layout participates in shareOne, but emits no extra words.
  A closure or continuation has a unique layout per function number. -/
  | make (xs : List Operand) (layout : Option String)
  deriving BEq, Repr

namespace IR

inductive Kind where
  | byte | num
  | data (key : String) (linear : Bool)
  | clo (key : String)
  | beginRow (exclusive : Bool) | endRow
  deriving Repr, BEq, Inhabited

def arithmeticKind (o : Op) (y : Operand) : Kind :=
  match o,y with
  | .lt,_ | .ge,_ | .ne,_ => .byte
  | .and,.const m => if m < 256 then .byte else .num
  | .rem,.const m => if 0 < m && m ≤ 256 then .byte else .num
  | .shr,.const n => if n % 64 ≥ 56 then .byte else .num
  | _,_ => .num

abbrev Kinds := List (Nat × Kind)

namespace Check

/-- One rule for the translator and every lowering that introduces a
numeric local. The operands themselves are still full i64 words. -/
def arithmetic (k : Kind) (o : Op) (y : Operand) : Bool :=
  k == arithmeticKind o y

end Check
end IR

inductive Ins where
  | set (v : Nat) (e : Exp)
  | call (ds : List Nat) (id : Nat) (xs : List Operand)
  /-- A closure: its first word says which function, and it is the first argument. -/
  | callPtr (ds : List Nat) (p : Operand) (xs : List Operand)
  | switch (which : Operand) (cases : List (List Ins × List Operand)) (ds : List Nat)
  deriving Repr, Inhabited

/-- The declaration travels with the instruction that justifies it.
The check reduces at definition time for fixed operations such as ne. -/
structure IR.Binding where
  dest : Nat
  kind : IR.Kind
  op : Op
  lhs : Operand
  rhs : Operand
  valid : IR.Check.arithmetic kind op rhs = true

def IR.Binding.ins (b : IR.Binding) := Ins.set b.dest (.bin b.op b.lhs b.rhs)
def IR.Binding.decl (b : IR.Binding) := (b.dest,b.kind)

def IR.nonzero (v : Nat) (x : Operand) : IR.Binding :=
  ⟨v,.byte,.ne,x,.const 0,rfl⟩

/-- How a function ends. -/
inductive Last where
  | give (xs : List Operand)
  | call (id : Nat) (xs : List Operand)
  | callPtr (p : Operand) (xs : List Operand)
  /-- The function itself again: a loop. -/
  | again (xs : List Operand)
  | switch (which : Operand) (cases : List (List Ins × Last))
  deriving Repr, Inhabited

structure Fn where
  params : Nat
  results : Nat
  locals : Nat
  code : List Ins
  rets : List Operand
  deriving Inhabited, Repr

structure Body where
  params : Nat
  results : Nat
  locals : Nat
  code : List Ins
  last : Last
  deriving Inhabited, Repr

/-! ### The same expression is the same value -/

abbrev Names := List (Nat × Operand)

def Operand.under (s : Names) : Operand → Operand
  | .var i => (s.lookup i).getD (.var i)
  | x => x

def Exp.under (s : Names) : Exp → Exp
  | .bin o x y => .bin o (x.under s) (y.under s)
  | .load p k => .load (p.under s) k
  | .load8 p k => .load8 (p.under s) k
  | .tag p => .tag (p.under s)
  | .make xs layout => .make (xs.map (·.under s)) layout

structure Seen where
  names : Names := []
  exps : List (Exp × Nat) := []
  calls : List (Nat × List Operand × List Nat) := []

/-! `fresh`: a call of this function gives a row that is written in place, so two calls
give two rows. -/
mutual
def share (fresh : Nat → Bool) (s : Seen) : List Ins → List Ins × Seen
  | [] => ([],s)
  | i::is =>
    let (here,s) := shareOne fresh s i
    let (more,s) := share fresh s is
    (here ++ more,s)
def shareOne (fresh : Nat → Bool) (s : Seen) : Ins → List Ins × Seen
  | .set v e =>
    let e := e.under s.names
    -- Sharing runs before pruning. A use inside an impossible arm must
    -- not keep an otherwise dead trapping addition alive outside it.
    if e matches .bin .addTrap .. then ([.set v e],s) else
    match s.exps.lookup e with
    | some w => ([],{s with names := (v,.var w)::s.names})
    | none => ([.set v e],{s with exps := (e,v)::s.exps})
  | .call ds id xs =>
    let xs := xs.map (·.under s.names)
    match s.calls.find? fun (j,ys,_) => j == id && ys == xs with
    | some (_,_,es) => ([],{s with names := ds.zip (es.map .var) ++ s.names})
    | none => ([.call ds id xs],if fresh id then s else {s with calls := (id,xs,ds)::s.calls})
  | .callPtr ds p xs => ([.callPtr ds (p.under s.names) (xs.map (·.under s.names))],s)
  | .switch w cs ds => ([.switch (w.under s.names) (shareCases fresh s cs) ds],s)
/-- What a case computes is not there after it. -/
def shareCases (fresh : Nat → Bool) (s : Seen) : List (List Ins × List Operand) → List (List Ins × List Operand)
  | [] => []
  | (code,xs)::cs =>
    let (code,t) := share fresh s code
    (code,xs.map (·.under t.names))::shareCases fresh s cs
end

/-! ### The end of a function -/

/-- Reserved direct calls must stay in the instruction stream. They use
their own ABI and do not take a recursion budget or continuation. -/
def Helper.first := 2^32

def putFor (ds : List Nat) (ys : List Operand) : Operand → Operand
  | .var i => ((ds.zip ys).lookup i).getD (.var i)
  | x => x

/-- Calls and matches at the end. `id` is the function itself. -/
def ending (depth id : Nat) (code : List Ins) (rets : List Operand) : List Ins × Last :=
  match depth with
  | 0 => (code,.give rets)
  | depth+1 => match code.getLast? with
    | some (.call ds j xs) =>
      if j < Helper.first ∧ rets == ds.map .var then
        (code.dropLast,if j == id then .again xs else .call j xs)
      else (code,.give rets)
    | some (.callPtr ds p xs) => if rets == ds.map .var then (code.dropLast,.callPtr p xs) else (code,.give rets)
    | some (.switch w cs ds) => (code.dropLast,.switch w (cs.map fun (c,ys) => ending depth id c (rets.map (putFor ds ys))))
    | _ => (code,.give rets)

/-! ### What nobody uses -/

abbrev Live := List Nat

def Operand.live (l : Live) : Operand → Live
  | .var i => if l.contains i then l else i::l
  | _ => l
def lives (xs : List Operand) (l : Live) : Live := xs.foldl Operand.live l
def Exp.operands : Exp → List Operand
  | .bin _ x y => [x,y]
  | .load p _ | .load8 p _ | .tag p => [p]
  | .make xs _ => xs

def kept (keep : List Bool) (xs : List α) : List α := (xs.zip keep).filterMap fun (x,k) => if k then some x else none

mutual
/-- The code that `l` needs after it, and what is needed before it. -/
def prune : List Ins → Live → List Ins × Live
  | [],l => ([],l)
  | i::is,l =>
    let (is,l) := prune is l
    match i with
    | .set v e => if l.contains v then (.set v e::is,lives e.operands l) else (is,l)
    | .call ds id xs => if ds.any l.contains then (.call ds id xs::is,lives xs l) else (is,l)
    | .callPtr ds p xs => if ds.any l.contains then (.callPtr ds p xs::is,lives (p::xs) l) else (is,l)
    | .switch w cs ds =>
      if !ds.any l.contains then (is,l) else
      let keep := ds.map l.contains
      let (cs,m) := pruneCases keep cs l
      (.switch w cs (kept keep ds)::is,w.live m)
def pruneCases (keep : List Bool) : List (List Ins × List Operand) → Live → List (List Ins × List Operand) × Live
  | [],l => ([],l)
  | (c,xs)::cs,l =>
    let (cs,m) := pruneCases keep cs l
    let xs := kept keep xs
    let (c,n) := prune c (lives xs l)
    ((c,xs)::cs,lives (n.map .var) m)
end

mutual
def Last.prune : Last → Live × Last
  | .give xs => (lives xs [],.give xs)
  | .call id xs => (lives xs [],.call id xs)
  | .again xs => (lives xs [],.again xs)
  | .callPtr p xs => (lives (p::xs) [],.callPtr p xs)
  | .switch w cs => let (l,cs) := Last.pruneCases cs; (w.live l,.switch w cs)
def Last.pruneCases : List (List Ins × Last) → Live × List (List Ins × Last)
  | [] => ([],[])
  | (c,e)::cs =>
    let (l,cs) := Last.pruneCases cs
    let (m,e) := e.prune
    let (c,m) := Wasm.prune c m
    (lives (m.map .var) l,(c,e)::cs)
end

def Fn.tidy (id : Nat) (f : Fn) (fresh : Nat → Bool := fun _ => false) : Body :=
  let (code,s) := share fresh {} f.code
  let (code,last) := ending 1000 id code (f.rets.map (·.under s.names))
  let (l,last) := last.prune
  ⟨f.params,f.results,f.locals,(prune code l).1,last⟩

/-! ### What code computes

A word is a number, a place with words that never change, or a place in an array
that never changes. No code can tell where a place is, so nothing is said of it.
Between this and the bytes of the memory there is only `binary`.

The machine stops where a word is `stopped` here, so what it answers has no such
word in it. Here the code goes on, and it matters only where the word is used:
so to leave out what nothing uses does not change what code computes. -/

/-- An array in the memory. Two of them can have the same bytes and are not at the
same place, so a word says which one it is in. -/
structure Block where
  id : Nat
  data : ByteArray
  deriving Inhabited, DecidableEq
abbrev Block.size (b : Block) := b.data.size
abbrev Block.get! (b : Block) (i : Nat) := b.data.get! i

inductive Word where
  /-- What there is when the code does not come to it: too deep, or no value. -/
  | stopped
  | num (n : Nat)
  | cell (xs : List Word)
  | byte (b : Block) (i : Nat)
  deriving Inhabited

/-- The words of the variables, the last written first. -/
abbrev Env := List (Nat × Word)
def Env.get (r : Env) (i : Nat) : Word := (r.lookup i).getD .stopped
/-- The first of `ds` is the first of `xs`. -/
def Env.put (r : Env) (ds : List Nat) (xs : List Word) : Env :=
  ds.zipIdx.map (fun (d,k) => (d,xs.getD k .stopped)) ++ r
/-- The parameters. -/
def Env.start (xs : List Word) : Env := Env.put [] (List.range xs.length) xs

def Operand.word (r : Env) : Operand → Word
  | .var i => r.get i
  | .const n => .num n

/-- Read a word or byte at its absolute address in the tables. -/
def table (data : Tables) (p size : Nat) : Word :=
  if data.start ≤ p && p-data.start+size ≤ data.bytes.size then
    .num ((List.range size).foldr (fun i n => (data.bytes.get! (p-data.start+i)).toNat + 256*n) 0)
  else .stopped

def Op.word : Op → Word → Word → Word
  | o,.num x,.num y => (o.run x y).elim .stopped .num
  -- In an array: the next place, and whether two places are the same.
  | .add,.byte b i,.num k | .step,.byte b i,.num k => if i+k ≤ b.size then .byte b (i+k) else .stopped
  | .ne,.byte b i,.byte c j => if b == c then .num (if i == j then 0 else 1) else .stopped
  -- A place is not the number 0.
  | .ne,.num 0,.byte .. | .ne,.byte ..,.num 0 | .ne,.num 0,.cell _ | .ne,.cell _,.num 0 => .num 1
  | _,_,_ => .stopped

def Exp.word (data : Tables) (r : Env) : Exp → Word
  | .bin o x y => o.word (x.word r) (y.word r)
  | .load p off => match p.word r with
    | .cell xs => if off % 8 == 0 then xs.getD (off/8) .stopped else .stopped
    | .num p => table data (p+off) 8
    | _ => .stopped
  | .load8 p off => match p.word r with
    | .byte b i => if i+off < b.size then .num (b.get! (i+off)).toNat else .stopped
    | .num p => table data (p+off) 1
    | _ => .stopped
  | .tag p => match p.word r with
    | .num j => if j < data.start then .num j else .stopped
    | .cell (.num j::_) => .num j
    | _ => .stopped
  | .make xs _ => .cell (xs.map (·.word r))

/-! ### Rows of bytes, many at a time

What these give is said by lists alone. How they do it is below, in `Helper.code`. -/

/-- `cons x a e`: the row with `x` before it. `near x a e p`: the same, where the byte
at `p` is free if the row starts after it. `scan a e x y`: how many bytes at the start
are neither. `rest a e`: how many bytes there are, without a
cell. `before s n a e`: the `n` bytes at `s` before the row; `beforeNew` never
uses the bytes at `s` again. `min`. -/
inductive Helper where
  | cons | near | scan | rest | before | beforeNew | min
  deriving BEq, Repr

namespace Helper
def all : List Helper := [cons,near,scan,rest,before,beforeNew,min]
def id (h : Helper) : Nat := first + all.idxOf h
def at? (i : Nat) : Option Helper := if first ≤ i then all[i-first]? else none
/-- How many words it takes and gives. -/
def type : Helper → Nat × Nat
  | cons => (3,2) | near => (4,2) | scan => (4,1) | rest => (2,1) | before | beforeNew => (4,2) | min => (2,1)

/-- The bytes `l` before a row. -/
def onto (l : ByteArray) : Word → Word → List Word
  | .num 0,.num 0 => [.byte ⟨0,l⟩ 0,.byte ⟨0,l⟩ l.size]
  | .byte b i,.byte c j => if b == c && i ≤ j then let d := l ++ b.data.extract i j; [.byte ⟨0,d⟩ 0,.byte ⟨0,d⟩ d.size] else [.stopped,.stopped]
  | a@(.cell _),.num 0 => l.toList.reverse.foldl (fun r x => [.cell (.num x.toNat::r),.num 0]) [a,.num 0]
  | _,_ => [.stopped,.stopped]

def word : Helper → List Word → List Word
  | cons,.num x::a::e::_ | near,.num x::a::e::_ => onto ⟨#[UInt8.ofNat x]⟩ a e
  | scan,.byte b i::.byte c j::.num x::.num y::_ =>
    if b == c && i ≤ j then [.num (((b.data.extract i j).toList.takeWhile fun z => z.toNat != x && z.toNat != y).length)] else [.stopped]
  | scan,_::.num 0::_ | rest,_::.num 0::_ => [.num 0]
  | rest,.byte b i::.byte c j::_ => if b == c && i ≤ j then [.num (j-i)] else [.stopped]
  | before,.byte b i::.num n::a::e::_ | beforeNew,.byte b i::.num n::a::e::_ => if i+n ≤ b.size then onto (b.data.extract i (i+n)) a e else [.stopped,.stopped]
  | min,[.num x,.num y] => [.num (Min.min x y)]
  | h,_ => List.replicate h.type.2 .stopped
end Helper

/-- The results of a function that does not come to its end. -/
def nothing (fns : Array Body) (id : Nat) : List Word := .replicate ((fns[id]?.map (·.results)).getD 0) .stopped

/-- Numeric constructors can have an unbounded final range. An empty
table still has no entry at the computed index. -/
def branch (n j : Nat) := min j (n-1)

/-- The final arm contains every selector at or above its index. -/
def inArm (n i value : Nat) : Bool := branch n value == i

mutual
/-- The results of the function `id`. Those that need more than `depth` are `stopped`. -/
def run (fns : Array Body) (data : Tables) (depth id : Nat) (xs : List Word) : List Word :=
  match depth,fns[id]? with
  | depth+1,some f =>
    if xs.length != f.params then nothing fns id
    else runLast fns data depth id (runAll fns data depth (Env.start xs) f.code) f.last
  | _,_ => nothing fns id
def runAll (fns : Array Body) (data : Tables) (depth : Nat) (r : Env) (code : List Ins) : Env :=
  match depth,code with
  | _,[] => r
  | 0,_ => []
  | depth+1,i::is => runAll fns data depth (match i with
    | .set v e => r.put [v] [e.word data r]
    | .call ds id xs => r.put ds (match Helper.at? id with
      | some h => h.word (xs.map (·.word r))
      | none => run fns data depth id (xs.map (·.word r)))
    | .callPtr ds p xs => match p.word r with
      | .cell (.num id::ys) => r.put ds (run fns data depth id (.cell (.num id::ys)::xs.map (·.word r)))
      | _ => r.put ds []
    | .switch w cs ds => match w.word r with
      | .num j => match cs[branch cs.length j]? with
        | some (c,xs) => let t := runAll fns data depth r c; r.put ds (xs.map (·.word t))
        | none => r.put ds []
      | _ => r.put ds []) is
def runLast (fns : Array Body) (data : Tables) (depth id : Nat) (r : Env) (e : Last) : List Word :=
  match depth with
  | 0 => nothing fns id
  | depth+1 => match e with
    | .give xs => xs.map (·.word r)
    | .call id xs => run fns data depth id (xs.map (·.word r))
    | .again xs => run fns data depth id (xs.map (·.word r))
    | .callPtr p xs => match p.word r with
      | .cell (.num id::ys) => run fns data depth id (.cell (.num id::ys)::xs.map (·.word r))
      | _ => nothing fns id
    | .switch w cs => match w.word r with
      | .num j => match cs[branch cs.length j]? with
        | some (c,e) => runLast fns data depth id (runAll fns data depth r c) e
        | none => nothing fns id
      | _ => nothing fns id
end

namespace Audit
def word : Operand → Bool
  | .const n => n < wordSize
  | .var _ => true

def earlier (v : Nat) (e : Exp) : Bool :=
  e.operands.all fun | .const _ => true | .var i => i < v

variable (operand : Operand → Bool) (assign : Nat → Exp → Bool)

mutual
def code : List Ins → Bool
  | [] => true
  | i::is => (match i with
    | .set v e => assign v e && e.operands.all operand
    | .call _ _ xs => xs.all operand
    | .callPtr _ p xs => (p::xs).all operand
    | .switch w cs _ => operand w && branches cs) && code is
def branches : List (List Ins × List Operand) → Bool
  | [] => true
  | (c,xs)::cs => code c && xs.all operand && branches cs
end

mutual
def exit : Last → Bool
  | .give xs | .call _ xs | .again xs => xs.all operand
  | .callPtr p xs => (p::xs).all operand
  | .switch w cs => operand w && tails cs
def tails : List (List Ins × Last) → Bool
  | [] => true
  | (c,e)::cs => code operand assign c && exit e && tails cs
end

def bodies (fs : Array Body) :=
  fs.all fun f => code operand assign f.code && exit operand assign f.last

def small := bodies word (fun _ _ => true)
def fresh := bodies (fun _ => true) earlier
end Audit

/-- A function as it was written. -/
def Fn.plain (f : Fn) : Body := ⟨f.params,f.results,f.locals,f.code,.give f.rets⟩

/-! ### Bytes -/

abbrev Bytes := ByteArray

partial def uleb (n : Nat) (out : Bytes) : Bytes :=
  if n < 128 then out.push (UInt8.ofNat n) else uleb (n/128) (out.push (UInt8.ofNat (n%128+128)))
partial def sleb (n : Int) (out : Bytes) : Bytes :=
  let low := (n % 128).toNat
  let rest := n / 128
  if (rest == 0 && low < 64) || (rest == -1 && low ≥ 64) then out.push (UInt8.ofNat low)
  else sleb rest (out.push (UInt8.ofNat (low+128)))

abbrev W := StateM Bytes
def b (n : Nat) : W Unit := modify (·.push (UInt8.ofNat n))
def u (n : Nat) : W Unit := modify (uleb n)
def i64 (n : Nat) : W Unit := do b 0x42; modify (sleb (if n < 2^63 then (n : Int) else (n : Int) - 2^64))
def get (i : Nat) : W Unit := do b 0x20; u i
def set (i : Nat) : W Unit := do b 0x21; u i
def push : Operand → W Unit
  | .var i => get i
  | .const n => i64 n
def address (p : Operand) : W Unit := do push p; b 0xa7

structure ParkSite where
  tag : Nat
  root : Nat
  /-- Indexed by constructor number. Zero means immediate. -/
  widths : List Nat
  deriving Inhabited, Repr, DecidableEq

structure PoolPlan where
  sites : List ParkSite
  deriving Inhabited, Repr

def PoolPlan.sizes (p : PoolPlan) : List Nat :=
  p.sites.flatMap fun s => s.widths.filter (· > 0)

structure Layout where
  types : List (Nat × Nat)
  /-- The function that gives new memory. -/
  alloc : Nat
  /-- How many results the function has that is being written. -/
  results : Nat := 0
  /-- One private free list for each size of continuation. -/
  sizes : List Nat := []
  slot : Option Nat := none
  hints : List ((Nat × Nat) × Nat) := []
  direct : Option Nat := none
  pool : Option PoolPlan := none
  deep : Bool := false
  kinds : IR.Kinds := []

/-- The six mutable allocator globals precede the immutable tag boundary.
Both generated code and the host read the same global. -/
private def boundaryGlobal := 6

def Layout.headOf (l : Layout) (n : Nat) := boundaryGlobal + 1 + l.sizes.idxOf n

/-- Link a private block by its first word. Continuations use the same
heads and the same park/spend pair as ordinary constructors. -/
def park (l : Layout) (words p : Nat) : W Unit := do
  let head := l.headOf words
  address (.var p); b 0x23; u head; b 0x37; u 3; u 0
  get p; b 0x24; u head

def spend (l : Layout) (words v : Nat) : W Unit := do
  let head := l.headOf words
  b 0x23; u head; b 0x22; u v; b 0x50; b 0x04; b 0x40
  i64 (8*words); b 0x10; u l.alloc; set v
  b 0x05
  address (.var v); b 0x29; u 3; u 0; b 0x24; u head
  b 0x0b

/-- The number of a function in the module. -/
def Layout.fn (l : Layout) (id : Nat) : Nat := if id < Helper.first then id else l.alloc + 1 + (id - Helper.first)

def Layout.type (l : Layout) (params results : Nat) : Nat := l.types.idxOf (params,results)

def exp (l : Layout) (v : Nat) : Exp → W Unit
  | .bin .addTrap x y => do
    push x; push y; b 0x7c; b 0x22; u v; push y; b 0x54; b 0x04; b 0x40; b 0x00; b 0x0b
  | .bin o x y => do
    push x; push y
    match o with
    | .add | .addTrap | .step => b 0x7c
    | .sub => b 0x7d
    | .mul => b 0x7e
    | .div => b 0x80
    | .rem => b 0x82
    | .and => b 0x83
    | .shl => b 0x86
    | .shr => b 0x88
    | .lt => b 0x54; b 0xad
    | .ge => b 0x5a; b 0xad
    | .ne => b 0x52; b 0xad
    set v
  | .load p off => do address p; b 0x29; u 3; u off; set v
  | .load8 p off => do address p; b 0x31; u 0; u off; set v
  | .tag p => do
    push p; b 0x23; u boundaryGlobal; b 0x54; b 0x04; b 0x7e; push p; b 0x05; address p; b 0x29; u 3; u 0; b 0x0b; set v
    if let some plan := l.pool then
      if let some site := plan.sites.find? (fun s => s.tag == v && p == .var s.root) then
        -- External nodes (including all their descendants) stay borrowed.
        get site.root; b 0x23; u 3; b 0x5a; b 0x04; b 0x40
        match (site.widths.filter (· > 0)).eraseDups with
        | [n] => park l n site.root
        | _ =>
          for (n,j) in site.widths.zipIdx do
            if n > 0 then
              get v; i64 j; b 0x51; b 0x04; b 0x40
              park l n site.root
              b 0x0b
        b 0x0b
  | .make xs key => do
    let allocate := do i64 (8*xs.length); b 0x10; u l.alloc
    match (if key.isSome then l.direct else none) with
    | none =>
      if (l.slot == some v || l.deep || l.pool.isSome) && l.sizes.contains xs.length then
        spend l xs.length v
      else allocate; set v
    | some s =>
      get s; b 0x50; b 0x04; b 0x40 -- if slot == 0
      allocate; set s; b 0x0b
      get s; set v
    for (x,i) in xs.zipIdx do address (.var v); push x; b 0x37; u 3; u (8*i)

/-- `n` cases in a row. Inside the one numbered `i`, `depth i` blocks are around. -/
def cases (w : Operand) (cs : List (Nat → W Unit)) (depth : Nat) (kinds : IR.Kinds := []) : W Unit := do
  let small : Bool := match w with
    | .const n => decide (n < 2^32)
    | .var v => kinds.lookup v == some .byte
  match cs with
  | [] => b 0x00
  | [c] => c depth
  | [x,y] =>
    push w
    if small then b 0xa7 else i64 0; b 0x52
    b 0x04; b 0x40; y (depth+1); b 0x05; x (depth+1); b 0x0b
  | _ =>
    let n := cs.length
    for _ in List.range n do b 0x02; b 0x40
    -- Compute branch n w before wrapping to the i32 consumed by br_table.
    let last := branch n n
    match w with
    | .const j => i64 (branch n j)
    | .var _ =>
      push w
      -- For bytes, br_table's default is already min(w,last).
      unless small do i64 last; push w; i64 last; b 0x54; b 0x1b
    b 0xa7; b 0x0e; u last
    for i in List.range n do u i
    -- The table is inside all the blocks, and case `i` follows the end of block `i`.
    for (c,i) in cs.zipIdx do
      b 0x0b
      c (depth+n-1-i)

mutual
partial def ins (l : Layout) (depth : Nat) : Ins → W Unit
  | .set v e => exp l v e
  | .call ds id xs => do xs.forM push; b 0x10; u (l.fn id); ds.reverse.forM set
  | .callPtr ds p xs => do
    let key := (xs.length+1,ds.length)
    let header := do address p; b 0x29; u 3; u 0
    let fallback := do
      push p; xs.forM push; header; b 0xa7
      b 0x11; u (l.type key.1 key.2); u 0; ds.reverse.forM set
    if let some j := l.hints.lookup key then
      header; i64 j; b 0x51; b 0x04; b 0x40
      push p; xs.forM push; b 0x10; u j; ds.reverse.forM set
      b 0x05; fallback; b 0x0b
    else fallback
    if let (some plan,.var i,d::_) := (l.pool,p,ds) then
      if let some site := plan.sites.find? (fun s => s.root == i && s.tag == d) then
        if let [n] := site.widths then
          get i; b 0x23; u 3; b 0x5a; b 0x04; b 0x40
          park l n i
          b 0x0b
  | .switch w cs ds => do
    -- One more block, to leave from every case but the last.
    b 0x02; b 0x40
    let many := cs.length > 2
    cases w (cs.map fun (code,xs) d => do
      code.forM (ins l d)
      xs.forM push; ds.reverse.forM set
      if many && d > depth+1 then b 0x0c; u (d-depth-1)) (depth+1) l.kinds
    b 0x0b
partial def ending' (l : Layout) (depth : Nat) : Last → W Unit
  | .give xs => do xs.forM push; b 0x0f
  | .call id xs => do xs.forM push; b 0x12; u (l.fn id)
  | .callPtr p xs => do
    push p; xs.forM push; address p; b 0x29; u 3; u 0; b 0xa7; b 0x13
    u (l.type (xs.length+1) l.results); u 0
  | .again xs => do
    let moves := xs.zipIdx.filter fun (x,i) => x != .var i
    moves.forM fun (x,_) => push x
    moves.reverse.forM fun (_,i) => set i
    b 0x0c; u (depth-1)
  | .switch w cs => do
    cases w (cs.map fun (code,e) d => do code.forM (ins l d); ending' l d e) depth l.kinds
end

def made (w : W Unit) : Bytes := (w.run ByteArray.empty).2
def bytes (x : Bytes) : W Unit := modify (· ++ x)
def section_ (id : Nat) (w : W Unit) : W Unit := do let x := made w; b id; u x.size; bytes x
def name (s : String) : W Unit := do u s.utf8ByteSize; bytes s.toUTF8

partial def callTypes : List Ins → List (Nat × Nat)
  | [] => []
  | .callPtr ds _ xs::is => (xs.length+1,ds.length)::callTypes is
  | .switch _ cs _::is => cs.flatMap (fun (c,_) => callTypes c) ++ callTypes is
  | _::is => callTypes is
partial def Last.callTypes (results : Nat) : Last → List (Nat × Nat)
  | .callPtr _ xs => [(xs.length+1,results)]
  | .switch _ cs => cs.flatMap fun (c,e) => Wasm.callTypes c ++ e.callTypes results
  | _ => []

partial def Last.loops : Last → Bool
  | .again _ => true
  | .switch _ cs => cs.any fun (_,e) => e.loops
  | _ => false

/-- The outside calls: what is free now is what this call can write. -/
def enter : W Unit := do for (now,then_) in [(0,3),(2,4),(1,5)] do b 0x23; u now; b 0x24; u then_

def func (l : Layout) (f : Body) (outside : Bool) (resume : Option Nat := none) : W Unit := do
  let l := {l with results := f.results}
  let code := made do
    let locals := f.locals + (if l.direct.isSome then 1 else 0)
    if locals > f.params then u 1; u (locals-f.params); b 0x7e else u 0
    -- Keep recycled frames between calls. Only reset can invalidate them.
    if outside then enter
    if let some n := resume then
      park l n 0
    let loop := f.last.loops
    let depth := if loop then 1 else 0
    if loop then b 0x03; b 0x40
    f.code.forM (ins l depth)
    ending' l depth f.last
    if loop then b 0x0b
    b 0x00; b 0x0b
  u code.size; bytes code

/-- Try to grow by an extra quarter, then retry with just the pages needed.
On failure top exceeds memory.size, so the host can diagnose the trap. -/
def allocCode : Bytes := made do
  u 2; u 1; b 0x7e; u 1; b 0x7f
  b 0x23; u 0; b 0x22; u 1; get 0; b 0x7c; b 0x24; u 0
  -- When the end is after the memory:
  b 0x23; u 0; b 0x3f; b 0; b 0xad; i64 16; b 0x86; b 0x56
  b 0x04; b 0x40
  b 0x23; u 0; i64 (2^32); b 0x56; b 0x04; b 0x40; b 0x00; b 0x0b
  b 0x23; u 0; i64 65535; b 0x7c; i64 16; b 0x88; b 0xa7
  b 0x3f; b 0; b 0x6b; b 0x22; u 2
  b 0x3f; b 0; b 0x41; u 2; b 0x76; b 0x6a
  let failed := do b 0x40; b 0; b 0x41; modify (sleb (-1)); b 0x46
  failed; b 0x04; b 0x40
  get 2; failed; b 0x04; b 0x40; b 0x00; b 0x0b
  b 0x0b
  b 0x0b
  get 1; b 0x0b

/-! ### How the helpers do it

Bytes are written only in the free part of a piece, from `floor` to `low`, or at the
byte that `near` was told is free, if this call from the outside made it. -/
namespace Helper
def g := get
def i (n : Int) : W Unit := do b 0x41; modify (sleb n)
def low (put : Bool := false) : W Unit := do b (if put then 0x24 else 0x23); u 1
def floor (put : Bool := false) : W Unit := do b (if put then 0x24 else 0x23); u 2
/-- Whether the byte at `p` was free when the outside called: it is behind `top` of then,
or between `floor` and `low` of then. What the outside has can be used by it again. -/
def ours (p : Nat) : W Unit := do
  let was := fun k => do b 0x23; u k
  g p; was 3; b 0x5a
  g p; was 4; b 0x7d; was 5; was 4; b 0x7d; b 0x54; b 0x72
def eq := b 0x51
def ne := b 0x52
def le := b 0x58
def add := b 0x7c
def sub := b 0x7d
def wrap := b 0xa7
def and := b 0x71
def or := b 0x72
def if_ (x : W Unit) : W Unit := do b 0x04; b 0x40; x; b 0x0b
def block_ (x : W Unit) : W Unit := do b 0x02; b 0x40; x; b 0x0b
def loop_ (x : W Unit) : W Unit := do b 0x03; b 0x40; x; b 0x0b
def return_ := b 0x0f
def store8 := do b 0x3a; u 0; u 0
/-- A word of the cell in a local variable. -/
def load (cell off : Nat) := do g cell; wrap; b 0x29; u 3; u off
/-- From the second to the first, as many as the third says. -/
def copy := do b 0xfc; u 10; b 0; b 0
def simd (n : Nat) := do b 0xfd; u n

/-- `room a n k`: the row of `n` bytes at `a` again at the end of a new piece, with `k`
free bytes before it and more. -/
def room (alloc : Nat) : W Unit := do
  u 1; u 2; b 0x7e
  -- 3: how many are free; 4: where
  g 2; i64 4096; add; g 1; i64 1; b 0x86; add; set 3
  g 3; g 1; add; i64 7; add; i64 (2^64-8); b 0x83; b 0x10; u alloc; set 4
  g 4; g 3; add; wrap; g 0; wrap; g 1; wrap; copy
  g 4; floor true
  g 4; g 3; add; low true
  low; b 0x0b

def code (alloc : Nat) (at_ : Helper → Nat) (roomAt : Nat) : Helper → W Unit
  | cons => do
    u 1; u 1; b 0x7e
    g 1; g 2; eq; if_ do low; set 1; low; set 2
    -- A short piece goes where the free part ends: a cell would need as much.
    g 2; g 1; sub; set 3
    g 2; i64 0; ne; g 1; low; ne; and; g 3; i64 24; b 0x54; and; low; floor; sub; g 3; b 0x56; and; if_ do
      low; g 3; sub; low true
      low; wrap; g 1; wrap; g 3; wrap; copy
      low; set 1; g 1; g 3; add; set 2
    g 1; low; eq; g 2; i64 0; ne; g 1; g 2; eq; or; and; if_ do
      low; floor; eq; if_ do
        g 2; g 1; sub; set 3
        g 1; g 3; i64 1; b 0x10; u roomAt; set 1
        g 1; g 3; add; set 2
      low; i64 1; sub; b 0x22; u 1; low true
      g 1; wrap; g 0; wrap; store8
      g 1; g 2; return_
    i64 24; b 0x10; u alloc; set 3
    for k in [0,1,2] do g 3; wrap; g k; b 0x37; u 3; u (8*k)
    g 3; i64 0; b 0x0b
  | near => do
    u 0
    g 1; g 3; i64 1; add; eq; g 2; i64 0; ne; and; ours 3; and; if_ do
      g 3; wrap; g 0; wrap; store8
      g 3; g 2; return_
    g 0; g 1; g 2; b 0x12; u (at_ cons); b 0x0b
  | scan => do
    -- 4, 5: the two bytes 16 times; 6: what is here; 7: which match; 8: where; 9: one byte
    u 3; u 3; b 0x7b; u 1; b 0x7f; u 2; b 0x7e
    g 1; b 0x50; if_ do i64 0; return_
    g 0; set 8
    g 2; wrap; simd 0x0f; set 4
    g 3; wrap; simd 0x0f; set 5
    block_ do loop_ do
      g 8; i64 16; add; g 1; b 0x56; b 0x0d; u 1
      g 8; wrap; simd 0; u 0; u 0; b 0x22; u 6
      g 4; simd 0x23; g 6; g 5; simd 0x23; simd 0x50; simd 0x64; b 0x22; u 7
      if_ do g 8; g 7; b 0x68; b 0xad; add; g 0; sub; return_
      g 8; i64 16; add; set 8; b 0x0c; u 0
    block_ do loop_ do
      g 8; g 1; eq; b 0x0d; u 1
      g 8; wrap; b 0x31; u 0; u 0; b 0x22; u 9; g 2; eq; b 0x0d; u 1
      g 9; g 3; eq; b 0x0d; u 1
      g 8; i64 1; add; set 8; b 0x0c; u 0
    g 8; g 0; sub; b 0x0b
  | rest => do u 0; i64 0; g 1; g 0; sub; g 1; b 0x50; b 0x1b; b 0x0b
  | h@before | h@beforeNew => do
    -- 4: how many bytes the last piece of the row has; 5: how many cells are before it;
    -- 6, 7: that piece; 8: where the next byte goes
    u 1; u 5; b 0x7e
    g 1; b 0x50; if_ do g 2; g 3; return_
    if h == before then do
      g 2; g 3; eq; if_ do g 0; g 0; g 1; add; return_
      g 0; g 1; add; g 2; eq; g 3; i64 0; ne; and; if_ do g 0; g 3; return_
    g 2; set 6; g 3; set 7
    block_ do loop_ do
      g 7; i64 0; ne; g 6; b 0x50; or; g 5; g 1; eq; or; b 0x0d; u 1
      g 5; i64 1; add; set 5
      g 6; set 8
      load 8 8; set 6; load 8 16; set 7; b 0x0c; u 0
    g 6; g 7; eq; if_ do low; set 6; low; set 7
    g 7; g 6; sub; set 4
    -- One piece, when that needs no more memory than a cell for each of the `n` bytes.
    g 7; i64 0; ne; g 6; g 7; eq; or; g 6; low; eq; g 4; g 1; i64 24; b 0x7e; le; or; and; if_ do
      -- The last piece has to be where the free part ends.
      low; floor; sub; g 1; g 5; add; g 6; low; eq; b 0xad; b 0x50; b 0xad; g 4; b 0x7e; add; b 0x54; if_ do
        g 6; g 4; g 1; g 5; add; b 0x10; u roomAt; set 6
      g 6; low; ne; if_ do
        low; g 4; sub; low true
        low; wrap; g 6; wrap; g 4; wrap; copy
      low; g 4; add; set 7
      low; g 1; sub; g 5; sub; b 0x22; u 8; low true
      g 8; wrap; g 0; wrap; g 1; wrap; copy
      g 8; g 1; add; set 8
      block_ do loop_ do
        g 5; b 0x50; b 0x0d; u 1
        g 8; wrap; load 2 0; wrap; store8
        load 2 8; set 2
        g 8; i64 1; add; set 8; g 5; i64 1; sub; set 5; b 0x0c; u 0
      low; g 7; return_
    loop_ do
      g 1; i64 1; sub; set 1
      g 0; g 1; add; wrap; b 0x31; u 0; u 0; g 2; g 3; b 0x10; u (at_ cons); set 3; set 2
      g 1; i64 0; ne; b 0x0d; u 0
    g 2; g 3; b 0x0b
  | min => do u 0; g 0; g 1; g 0; g 1; b 0x54; b 0x1b; b 0x0b
end Helper

/-- A module. The host can put words behind `top`, which it then has to move. -/
def binary (fns : Array Body) (exports : List (String × Nat)) (data : Tables)
    (frames : List (Nat × Nat) := []) (reuse : Nat → Bool := fun _ => false)
    (pools : Array (Option PoolPlan) := #[]) (deepFrom : Nat := Helper.first)
    (likely : List Nat := []) (ordinaryCount : Nat := fns.size)
    (kinds : Array IR.Kinds := #[]) : Bytes := made do
  let fs := fns.toList
  let types := ((0,0)::(1,1)::(3,1)::Helper.all.map (·.type) ++ fs.flatMap fun f => (f.params,f.results)::callTypes f.code ++ f.last.callTypes f.results).eraseDups
  let sizes := (frames.map Prod.snd ++ (pools.toList.filterMap id).flatMap PoolPlan.sizes).eraseDups
  let hints := likely.filterMap fun j => fns[j]?.map fun f => ((f.params,f.results),j)
  let l : Layout := {types, alloc := fs.length, sizes, hints}
  let top := (data.start + data.bytes.size + 7) / 8 * 8
  -- Instantiation and a host rewind use the very same allocator state.
  let initial := List.replicate boundaryGlobal top ++ [data.start] ++ List.replicate l.sizes.length 0
  for x in [0x00,0x61,0x73,0x6d,1,0,0,0] do b x
  section_ 1 do
    u types.length
    for (p,r) in types do
      b 0x60; u p; for _ in List.range p do b 0x7e
      u r; for _ in List.range r do b 0x7e
  section_ 3 do
    u (fs.length+3+Helper.all.length)
    for f in fs do u (l.type f.params f.results)
    u (l.type 1 1)
    for h in Helper.all do u (l.type h.type.1 h.type.2)
    u (l.type 3 1)
    u (l.type 0 0)
  section_ 4 do u 1; b 0x70; b 0; u fs.length
  section_ 5 do u 1; b 0; u (top / 65536 + 2)
  section_ 6 do
    -- No byte is free at first: `low` and `floor` are where the memory starts.
    u initial.length
    for (value,i) in initial.zipIdx do
      b 0x7e; b (if i == boundaryGlobal then 0 else 1); i64 value; b 0x0b
  section_ 7 do
    u (exports.length+6)
    name "reset"; b 0; u (l.alloc+2+Helper.all.length)
    name "memory"; b 2; u 0
    name "top"; b 3; u 0
    name "low"; b 3; u 1
    name "floor"; b 3; u 2
    name "dataStart"; b 3; u boundaryGlobal
    for (n,i) in exports do name n; b 0; u i
  section_ 9 do
    -- The ordinary prefix and the continuation entries retain their indices.
    -- Neither the owned suffix nor any deep body is an indirect entry.
    let first := min ordinaryCount fs.length
    let resume := min fs.length (2*deepFrom)
    let segment := fun (start len : Nat) => do
      u 0; b 0x41; modify (sleb start); b 0x0b; u len
      for j in [:len] do u (start+j)
    u (if first < resume && resume < fs.length then 2 else 1)
    segment 0 first
    if first < resume && resume < fs.length then segment resume (fs.length-resume)
  section_ 10 do
    u (fs.length+3+Helper.all.length)
    for (f,i) in fs.zipIdx do
      -- Deep.transform reserves the last local for frame allocation
      -- wherever it emits a make of a continuation (including halt).
      let slot := if frames.isEmpty then none else some (f.locals-1)
      let deep := decide (i ≥ deepFrom)
      let direct := if !deep && reuse i then some f.locals else none
      let pool := if direct.isSome then none else pools[i]?.join
      func {l with slot,direct,pool,deep,kinds := kinds.getD i []} f (exports.any (·.2 == i)) (frames.lookup i)
    u allocCode.size; bytes allocCode
    let room := l.alloc+1+Helper.all.length
    for x in Helper.all.map (·.code l.alloc (fun h => l.fn h.id) room) ++ [Helper.room l.alloc] do
      let x := made x
      u x.size; bytes x
    let reset := made do
      u 0
      for (value,i) in initial.zipIdx do
        if i != boundaryGlobal then
          i64 value; b 0x24; u i
      b 0x0b
    u reset.size; bytes reset
  section_ 11 do
    u 1; u 0; b 0x41; modify (sleb data.start); b 0x0b; u data.bytes.size; bytes data.bytes

end Surface.Wasm
