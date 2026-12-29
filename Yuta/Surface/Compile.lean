import Yuta.Surface.IRCheck
import Yuta.Surface.Approval
import Yuta.Surface.Arithmetic
import Yuta.Surface.Rows
import Yuta.Surface.DeepCheck
import Yuta.Surface.Pool

/-! UK-H54 (an experiment, nothing is proved). **The compiler is the machine, run
with values that are not known yet.** A value is known as far as the program
shows it: a constructor with its fields, a function with what it caught, a type.
What is not known is a row of words (`Sym.dyn`). So a match on a known
constructor and a call of a known function leave no code, and a type is a value
like any other, which gives the layout of every row of words.

What comes out has only three kinds of code:

- `Known.eval` meets a match on unknown words: a branch for each constructor;
- it meets a recursion: a function, one for each shape of what it catches. The
  result of the recursion is a call where it is used, so a loop with a state
  becomes a tail call;
- a function has to be kept in words: a closure.

`Arithmetic.Digits` describes the numeric layouts used by these instructions. -/
namespace Surface.Compile
open UK2 Wasm
open Arithmetic (Shapes Digits Way Out Poly)

/-- Closed constructor indices refine a motive, never the layout or its key. -/
abbrev Indices := List (Option (String × Nat))

/-- Nullary constructors are independent of the context that supplied the indices. -/
def closedIndices (ix : List Expr) : Indices :=
  if ix.any (· matches .intro _ _ []) then
    ix.map fun | .intro d j [] => some (d,j) | _ => none
  else []

/-- How a value is laid out in words. Its size follows from it (`words`). -/
inductive Ty where
  /-- What does not exist when the program runs: types, proofs, indices. -/
  | unit
  /-- A type with one value, which needs no words. -/
  | only (k : String)
  | num (t : Nat)
  /-- A list of bytes. Two words `(a, e)`: the bytes from `a` to `e`, or with `e = 0`
  a cell at `a`, or nothing. -/
  | bytes (t : Nat)
  | data (k : String) (args : List Ty) (indices : Indices := [])
  | pair (a b : Ty)
  | fn (a b : Ty)
  /-- `t`, or a value that need not exist: the type depends on an unknown value.
  The words are those of `t`, and mean nothing in the second case. -/
  | opt (t : Ty)
  /-- The type of types. -/
  | univ
  /-- The type goes on for as long as an unknown value does. What has it is not
  computed before it is clear which part is asked for. -/
  | open_
  deriving Inhabited, Repr

/- Compare trees and their argument lists structurally. Keeping this
   transparent lets the proof of closure lookup recover both types. -/
mutual
def Ty.beq (precise : Bool) : Ty → Ty → Bool
  | .unit,.unit | .univ,.univ | .open_,.open_ => true
  | .only a,.only b => a == b
  | .num a,.num b | .bytes a,.bytes b => a == b
  | .data a xs i,.data b ys j => a == b && (!precise || i == j) && Ty.beqList precise xs ys
  | .pair a b,.pair c d | .fn a b,.fn c d => a.beq precise c && b.beq precise d
  | .opt a,.opt b => a.beq precise b
  | _,_ => false
def Ty.beqList (precise : Bool) : List Ty → List Ty → Bool
  | [],[] => true
  | a::as_,b::bs => a.beq precise b && Ty.beqList precise as_ bs
  | _,_ => false
end
instance : BEq Ty := ⟨Ty.beq false⟩

def Ty.key : Ty → String
  | .unit => "unit"
  | .only k => "only " ++ k
  | .univ => "type"
  | .open_ => "?"
  | .opt t => "opt " ++ t.key
  | .num t => s!"num {t}"
  | .bytes t => s!"bytes {t}"
  | .data k args _ => s!"{k}[{", ".intercalate (args.map key)}]"
  | .pair a b => s!"({a.key}, {b.key})"
  | .fn a b => s!"({a.key} -> {b.key})"

def Ty.bare : Ty → Ty
  | .opt t => t.bare
  | .pair a b => .pair a.bare b.bare
  | .fn a b => .fn a.bare b.bare
  | t => t

/-- Equal layouts may describe different indices, even inside type arguments. -/
def Ty.forgetIndices : Ty → Ty
  | .data k args _ => .data k (args.map forgetIndices)
  | .pair a b => .pair a.forgetIndices b.forgetIndices
  | .fn a b => .fn a.forgetIndices b.forgetIndices
  | .opt t => .opt t.forgetIndices
  | t => t

/-- One layout for both types. -/
def Ty.join : Ty → Ty → Option Ty
  | .open_,_ | _,.open_ => some .open_
  | .opt a,.opt b | .opt a,b | a,.opt b => do return match ← a.join b with | .opt t => .opt t | t => .opt t
  | .unit,.unit => some .unit
  | .unit,t | t,.unit => some (.opt t)
  | .only a,.only b => if a == b then some (.only a) else some (.opt (.only a))
  | .only _,t | t,.only _ => some (.opt t)
  | .pair a b,.pair c d => do return .pair (← a.join c) (← b.join d)
  | .fn a b,.fn c d => do return .fn (← a.join c) (← b.join d)
  | a,b => if a.beq true b then some a else if a == b then some a.forgetIndices else none

mutual
/-- A value, as far as it is known. -/
inductive Sym where
  | absent
  | type (t : Ty)
  | dyn (t : Ty) (xs : List Operand)
  | node (t : Ty) (j : Nat) (xs : List Sym)
  | pair (x y : Sym)
  /-- `base` counts the entries that the body sees. -/
  | fn (g : List Sym) (base : Nat) (live : Bool) (body : Expr)
  | global (i : Nat) (got : List Sym)
  | recur (r : Rec) (x : Sym) (got : List Sym)
  /-- In a row of arguments: the first or the second part is asked for. -/
  | left
  | right
  /-- An argument that nobody has asked for. -/
  | later (g : List Sym) (base : Nat) (e : Expr)
/-- A recursion with what it catches, and how many arguments follow the subject. -/
inductive Rec where
  | mk (g : List Sym) (base : Nat) (key : String) (routes : List (List Bool)) (motive : Expr) (arms : List Expr) (arity : Nat)
end
instance : Inhabited Sym := ⟨.absent⟩

partial def Sym.show : Sym → String
  | .absent => "nothing" | .type _ => "a type" | .dyn t _ => s!"words of {repr t}"
  | .node _ j xs => s!"constructor {j}({", ".intercalate (xs.map Sym.show)})"
  | .pair x y => s!"({x.show}, {y.show})"
  | .fn .. => "a function" | .global i _ => s!"entry {i}"
  | .recur _ x got => s!"a recursion on {x.show} for {got.map Sym.show}"
  | .left => "left" | .right => "right" | .later .. => "an argument"

mutual
def Sym.beq : Sym → Sym → Bool
  | .absent,.absent | .left,.left | .right,.right => true
  | .type a,.type b => a.beq true b
  | .dyn a xs,.dyn b ys => a.beq true b && xs == ys
  | .node a j xs,.node b k ys => a.beq true b && j == k && beqs xs ys
  | .pair x y,.pair u v => x.beq u && y.beq v
  | .fn g b l e,.fn h c m f => b == c && l == m && beqs g h && e == f
  | .global i xs,.global j ys => i == j && beqs xs ys
  | .recur r x xs,.recur s y ys => r.beq s && x.beq y && beqs xs ys
  | _,_ => false
def beqs : List Sym → List Sym → Bool
  | [],[] => true
  | x::xs,y::ys => x.beq y && beqs xs ys
  | _,_ => false
def Rec.beq : Rec → Rec → Bool
  | .mk g b k r p arms n,.mk h c l s q brms m => b == c && k == l && n == m && r == s && p == q && arms == brms && beqs g h
end
instance : BEq Sym := ⟨Sym.beq⟩
instance : BEq Rec := ⟨Rec.beq⟩

structure Entry where
  name : String
  live : Bool := true
  /-- A live polymorphic domain can also have layout `unit` before specialization. -/
  parameters : List Bool := []
  ty : Ty := .unit
  body : Option Expr := none
  way : Option Way := none
  /-- What it gives for each value of its only argument. -/
  table : Option (Array Machine.Value) := none
  size : Nat := 0
  deriving Inhabited

structure World where
  shapes : Shapes
  env : UK2.Env
  dataStart : Nat
  /-- The oldest first. -/
  entries : Array Entry
  names : List (String × Nat)

/-- Only the demand bit needs to survive the traversal of a let body. -/
private abbrev demanded (t : Expr) := (Machine.free t).headD false
private abbrev Demands := Shared.Table (β := fun _ => Bool) demanded

open Shared in
private def demandOf (t : Expr) (scan : StateM Demands (Result (Machine.free t))) :
    StateM Demands (Result (demanded t)) :=
  memo (f := demanded) t 0 t exprEq do
    let r ← scan
    return ⟨r.val.headD false,by rw [r.property]⟩

open Machine Shared in
/-- One traversal of the body on a miss also supplies the decisions for nested
direct applications. Only visit an argument when its binder is used. -/
private def collectFree : Nat → (t : Expr) → StateM Demands (Result (Machine.free t))
  | 0,t => pure ⟨Machine.free t,rfl⟩
  | n+1,t =>
    let visit := fun x => Subtype.val <$> collectFree n x
    let walk : StateM Demands (List Bool) := do
      match t with
      | .var i => return Machine.free (.var i)
      | .global _ | .univ _ => return []
      | .lam _ _ a t | .pi _ _ a t | .sigma _ _ a t => return either (← visit a) (← visit t).tail
      | .app (.lam _ _ _ b) x =>
        let r ← collectFree n b
        let used ← demandOf b (pure r)
        if used.val then return either (← visit x) r.val.tail else return r.val.tail
      | .app f x => return either (← visit f) (← visit x)
      | .pack a x y => return either (← visit a) (either (← visit x) (← visit y))
      | .split x m t => return either (← visit x) (either (← visit m).tail (← visit t).tail.tail)
      | .fam _ xs | .intro _ _ xs => return (← xs.mapM visit).foldr either []
      | .elim _ _ m bs x => return either (← visit x) (either (← visit m) ((← bs.mapM visit).foldr either []))
    have ok : value walk = Machine.free t := by
      have all (xs : List Expr) : (xs.map Machine.free).foldr either [] = freeAll xs := by
        induction xs <;> simp [freeAll, *]
      have read (x) : value (visit x) = Machine.free x := by simp only [visit,valMap,resultEq]
      unfold walk
      cases t
      case' app f x => cases f
      all_goals simp only [valBind,valPure,valList,resultEq,demanded,read,all,Machine.free]
      split <;> simp only [valBind,valPure,read]
    fun s =>
      let v := walk s
      (⟨v.1,by change (walk s).1 = _; rw [Subsingleton.elim s default]; exact ok⟩,v.2)

structure State where
  demands : Demands := default
  /-- The code of the block that is being written, the last first. -/
  code : List Ins := []
  next : Nat := 0
  fns : Array Fn := #[]
  infos : Array IR.Info := #[]
  current : IR.Info := {}
  layouts : List (String × List (List IR.Kind)) := []
  globals : List (Nat × Nat) := []
  -- Shared across blocks and exports. none selects the original translation.
  inlineLeft : Option Nat := some 512
  shared : List (Nat × List Sym × Sym × List IR.Kind × Nat) := []
  recs : List (Rec × Ty × List Sym × Nat) := []
  /-- With the types: `fn(x) { x }` is the same term at every type, but the words differ. -/
  closures : List ((Ty × Ty × Sym) × Nat) := []
  tables : List (Nat × List Nat) := []
  data : ByteArray := ByteArray.empty

def tooDeep : String := "the program is too deep to compile"
/-- How deep the compiler goes. -/
def limit := 1000000

abbrev M := ReaderT World (StateT State (Except String))

/-- StateT rolls back the code on error. The amount spent is then unknown,
so retire the remaining budget instead of paying for the same work again. -/
def attempt (act : M α) (fallback : α) : M α := do
  try act catch _ =>
    modify fun s => {s with inlineLeft := s.inlineLeft.map fun _ => 0}
    return fallback

private def usesArgument (t : Expr) : M Bool := modifyGet fun s =>
  let (used,ds) := demandOf t (collectFree limit t) s.demands
  (used.val,{s with demands := ds})

def put (i : Ins) : M Unit := modify fun s => {s with code := i::s.code}
def fresh : M Nat := modifyGet fun s => (s.next,{s with next := s.next+1})
def note (ds : List Nat) (ks : List IR.Kind) : M Unit := do
  unless ds.length == ks.length do throw "Check: binding width"
  modify fun s => {s with current := {s.current with locals := ds.zip ks ++ s.current.locals}}

def emitAs (k : IR.Kind) (e : Exp) : M Operand := do
  let v ← fresh
  note [v] [k]
  put (.set v e)
  return .var v

def emit (e : Exp) : M Operand := do
  let .bin o x y := e | return ← emitAs .num e
  let s ← get
  let input := fun x => match x with
    | .var v => if s.current.locals.lookup v == some .byte then IR.Input.widen x else .word x
    | _ => IR.Input.word x
  modify fun t => {t with current := {t.current with arithmetic := (s.next,input x,input y)::t.current.arithmetic}}
  emitAs (IR.arithmeticKind o y) e
def freshes (n : Nat) : M (List Nat) := (List.range n).mapM fun _ => fresh

def isPower (n : Nat) : Bool := n != 0 && 2^n.log2 == n

/-- Arithmetic of words, without code when both sides are known. -/
def bin (o : Op) (x y : Operand) : M Operand := match o,x,y with
  | _,.const a,.const b => match o.run a b with | some c => return .const c | none => emit (.bin o x y)
  | .add,.const 0,y => return y
  | .add,x,.const 0 | .sub,x,.const 0 | .div,x,.const 1 | .mul,x,.const 1 => return x
  | .mul,.const 1,y => return y
  | .mul,.const 0,_ | .mul,_,.const 0 | .rem,_,.const 1 => return .const 0
  -- A word is below `wordSize`, and a shift by 64 is a shift by 0.
  | .mul,x,.const b | .mul,.const b,x =>
    let b := b % wordSize
    if b == 0 then return .const 0
    else if b == 1 then return x
    else if isPower b then emit (.bin .shl x (.const b.log2)) else emit (.bin .mul x (.const b))
  | .div,x,.const b =>
    if b ≥ wordSize then return .const 0
    else if isPower b then emit (.bin .shr x (.const b.log2)) else emit (.bin o x y)
  | .rem,x,.const b =>
    if b ≥ wordSize then return x
    else if isPower b then emit (.bin .and x (.const (b-1))) else emit (.bin o x y)
  | _,_,_ => emit (.bin o x y)

/-- Words that are never needed: the case that gives them cannot be. Whoever asks
for them stops, so a mistake here is not a wrong answer. -/
def never (n : Nat) : M (List Operand) := do
  let v ← emit (.bin .addTrap (.const (Wasm.wordSize-1)) (.const 1))
  return List.replicate n v

def nowhere : M Operand := do return (← never 1).headD (.const 0)

/-- A block on its own, with what it gives. -/
def block (x : M α) : M (List Ins × α) := do
  let old := (← get).code
  modify ({· with code := []})
  let a ← x
  let code := (← get).code.reverse
  modify ({· with code := old})
  return (code,a)

/-! ### Types -/

def kindOf (k : String) : M (Nat × Arithmetic.Kind) := do
  let s := (← read).shapes
  match s.findIdx? (·.name == k) with
  | some t => return (t,(s.getD t default).kind)
  | none => throw s!"unknown type {k}"

def dataTy (k : String) (args : List Ty) (ix : List Expr) : M Ty := do
  let rows := (← ofExcept (family (← read).env k)).rows
  let empty := rows.length == 1 && rows.all (·.fields.all fun f => !(f.binding k).mode.live)
  return match ← kindOf k with
    | (_,.num 1 _) => .only k
    | (t,.num ..) => .num t
    | (t,.list ..) => .bytes t
    | _ => if empty then .only k else .data k args (closedIndices ix)

def Ty.known : Ty → Bool
  | .open_ => false
  | .opt t => t.known
  | .pair a b | .fn a b => a.known && b.known
  | _ => true

/-- Unknown words of a type. -/
def row (t : Ty) (xs : List Operand) : Sym := match t with
  | .unit | .univ => .absent
  | .opt t => row t xs
  | t => .dyn t xs

def Sym.toTy : Sym → Ty
  | .type t => t
  | _ => .unit


/-- How many values something of this type takes before it is a type. -/
def typeAfter : Expr → Option Nat
  | .univ _ => some 0
  -- Its result could need the layout of what it takes.
  | .pi _ _ a t => if (typeAfter a).isSome then none else (· + 1) <$> typeAfter t
  | _ => none

/-- The arguments of a type. For a type that depends on values, the one layout
for all of them, which `f` gives. An argument that is a value is `unit`. -/
def argsOf (k : String) (f : Nat → Expr → M Ty) (xs : List Expr) : M (List Ty) := do
  let fam ← ofExcept (family (← read).env k)
  (xs.zip fam.indices).mapM fun (x,i) => match typeAfter i with
    | some n => f n x
    | none => pure (if i matches .pi .. then .open_ else .unit)

/-- The type that `e` names. A part that is a value is `unit`. -/
def typeAt (depth : Nat) (g : List Sym) (e : Expr) : M Ty := do
  let deep+1 := depth | throw tooDeep
  match e with
  | .fam k xs => do dataTy k (← argsOf k (fun _ => typeAt deep g) xs) xs
  | .app f _ => typeAt deep g f
  | .var i => return (g.getD i .absent).toTy
  | .pi _ b a t => do return .fn (← if b.live then typeAt deep g a else pure .unit) (← typeAt deep (.absent::g) t)
  | .sigma b c a t => do
    return .pair (← if b.live then typeAt deep g a else pure .unit) (← if c.live then typeAt deep (.absent::g) t else pure .unit)
  | _ => return .unit

/-- The fields of a constructor: what is known without the value (a type), or the
type of the field. -/
def fieldsOf (k : String) (args : List Ty) (j : Nat) : M (List (Sum Sym Ty)) := do
  let some row := (← ofExcept (family (← read).env k)).rows[j]? | throw "unknown constructor"
  let n := row.fields.length
  let mut g := []
  let mut out := []
  for (f,i) in row.fields.zipIdx do
    let b := f.binding k
    if b.mode.live then
      out := .inr (← typeAt limit g b.ty)::out
      g := .absent::g
    else
      let given := (row.result.zip args).findSome? fun (r,t) => match r with
        | .var v => if v+i+1 == n then some t else none
        | _ => none
      let v := match given with | some t => Sym.type t | none => .absent
      out := .inl v::out
      g := v::g
  return out.reverse

/-- Nothing else has the bytes of such a value: its type is a `type`. -/
def alone : Ty → M Bool
  | .bytes t => do return ((← read).env.families.lookup ((← read).shapes.getD t default).name).any (!·.1)
  | _ => return false

def rowsOf (k : String) : M Nat := do return (← ofExcept (family (← read).env k)).rows.length

/-- One constructor, and no value of the type inside a value of the type: its
fields side by side. Anything else is a word: a number for a constructor
without fields, or where the fields are. -/
def isRecord (k : String) (args : List Ty) : M Bool := do
  if (← rowsOf k) != 1 then return false
  return !(← inside limit [] (.data k args)).contains (.data k args)
where
  /-- With the types of data inside `t`, and inside those. -/
  inside (depth : Nat) (seen : List Ty) (t : Ty) : M (List Ty) := do
    let deep+1 := depth | throw tooDeep
    match t with
    | .pair a b => inside deep (← inside deep seen a) b
    | .opt t => inside deep seen t
    | .data k args _ =>
      let rows ← (List.range (← rowsOf k)).mapM (fieldsOf k args)
      let parts := rows.flatten.flatMap fun | .inr u => parts u | .inl _ => []
      parts.foldlM (fun seen u => if seen.contains u then pure seen else inside deep (u::seen) u) seen
    | _ => return seen
  parts : Ty → List Ty
    | .pair a b => parts a ++ parts b
    | .opt t => parts t
    | t@(.data ..) => [t]
    | _ => []

def wordsIn (depth : Nat) (t : Ty) : M Nat := do
  let deep+1 := depth | throw tooDeep
  match t with
  | .unit | .univ | .only _ => return 0
  | .opt t => wordsIn deep t
  | .open_ => throw "a type without a layout"
  | .num _ | .fn .. => return 1
  | .bytes _ => return 2
  | .pair a b => return (← wordsIn deep a) + (← wordsIn deep b)
  | .data k args _ => do
    if !(← isRecord k args) then return 1
    return (← (← fieldsOf k args 0).mapM fun | .inl _ => pure 0 | .inr t => wordsIn deep t).sum
def words (t : Ty) : M Nat := wordsIn limit t
def fieldWords (k : String) (args : List Ty) (j : Nat) : M (List Nat) := do
  (← fieldsOf k args j).mapM fun | .inl _ => pure 0 | .inr t => words t

def cut : List Nat → List α → List (List α)
  | [],_ => []
  | n::ns,xs => xs.take n::cut ns (xs.drop n)

/-! ### Numbers -/

def digitsAt (t j : Nat) : M Digits := do
  match ((← read).shapes.getD t default).kind with
  | .num _ cs => match cs[j]? with | some c => return c | none => throw "unknown constructor"
  | _ => throw "not a number"

def sizeOf (t : Nat) : M Nat := do
  match ((← read).shapes.getD t default).kind with | .num n _ => return n | _ => throw "not a number"

def introNum (t j : Nat) (xs : List Operand) : M Operand := do
  let c ← digitsAt t j
  let mut n := Operand.const 0
  for (x,(_,size)) in xs.zip c.fields do n ← bin .add (← bin .mul n (.const size)) x
  -- A type without an end has more numbers than a word; then there is no answer.
  bin (if (← sizeOf t) == 0 then .addTrap else .add) n (.const c.least)

/-- The fields of a number that is the constructor `c`. -/
def outNum (c : Digits) (x : Operand) : M (List Sym) := do
  let mut n ← bin .sub x (.const c.least)
  let mut out := []
  for ((t,size),i) in c.fields.zipIdx.reverse do
    if i == 0 then out := .dyn (.num t) [n]::out
    else
      out := .dyn (.num t) [← bin .rem n (.const size)]::out
      n ← bin .div n (.const size)
  return out

def outTy : Out → Ty
  | .num t _ => .num t
  | .pair a b => .pair (outTy a) (outTy b)

def outWords : Out → Operand → M (List Operand)
  | .num .., n => return [n]
  | .pair a b,n => do return (← outWords a (← bin .div n (.const b.size))) ++ (← outWords b (← bin .rem n (.const b.size)))

/-- A polynomial modulo how many results there are, in words. -/
def callWay (w : Way) (xs : List (Option Operand)) : M Sym := do
  let size := w.out.size
  -- Bounds may use the whole domain of an erased argument. Evaluation
  -- must fall back to the body if a monomial actually needs its value.
  let product := fun (m : List Arithmetic.Var) => m.foldlM (fun r v => match v with
    | .arg i => match xs.getD i none with
      | some x => bin .mul r x
      | none => throw "missing arithmetic argument"
    | _ => throw "a way with an unknown") (Operand.const 1)
  let sum := do
    let mut n := Operand.const 0
    -- What is added first, so that nothing is below 0 when the whole is exact.
    for (m,c) in w.poly do if c > 0 then n ← bin .add n (← bin .mul (← product m) (.const c.toNat))
    for (m,c) in w.poly do if c < 0 then n ← bin .sub n (← bin .mul (← product m) (.const (-c).toNat))
    return n
  let (low,high) := w.bounds ((xs.zip w.args).map fun (x,_,n) => match x with | some (.const c) => ((c : Int),(c : Int)) | _ => (0,(n : Int)-1))
  if wordSize % size == 0 then
    let n ← sum
    return .dyn (outTy w.out) (← outWords w.out (← if size == wordSize then pure n else bin .rem n (.const size)))
  if 0 ≤ low && high < wordSize then
    let n ← sum
    return .dyn (outTy w.out) (← outWords w.out (← if high < size then pure n else bin .rem n (.const size)))
  -- The low word, and in the high one what was carried.
  if let .pair a (.num _ b) := w.out then
    if b == wordSize && w.poly.all (fun (_,c) => c.natAbs < wordSize) then
      let mut (lo,hi) := (Operand.const 0,Operand.const 0)
      for (m,c) in w.poly do
        unless m.isEmpty || (m.length == 1 && c.natAbs == 1) do throw "a product of two words"
        let x ← bin .mul (← product m) (.const c.natAbs)
        if c > 0 then
          lo ← bin .add lo x
          hi ← bin .add hi (← bin .lt lo x)
        else
          hi ← bin .sub hi (← bin .lt lo x)
          lo ← bin .sub lo x
      let high ← if wordSize % a.size == 0 then bin .rem hi (.const a.size) else throw "a carry of this size"
      return .dyn (outTy w.out) ((← outWords a high) ++ [lo])
  throw "arithmetic on more than two words"

/-! ### An equation that cannot hold -/

def underLams : Expr → Nat × Expr
  | .lam _ _ _ t => let (n,t) := underLams t; (n+1,t)
  | t => (0,t)

def parameters : Expr → List Bool
  | .pi _ b _ t => b.live :: parameters t
  | _ => []

/-- What an empty equality match becomes in the kernel: the identity, moved along an equation between
two constructors. It starts as `goal -> goal`, the type at one constructor, and ends
as `goal`, the type at every other one. No value has both layouts, and none is
needed: the equation does not hold, so this is never reached. -/
def impossible (rows : Nat) (motive : Expr) (arms : List Expr) : Bool :=
  match (underLams motive).2,arms.map (underLams · |>.2) with
  | .pi _ _ (.elim d _ _ as (.var _)) (.elim e _ _ bs (.var _)),[.var 0] =>
    let sides := as.map underLams
    rows == 1 && d == e && as.length == bs.length && sides.any fun (n,a) => match a with
      | .pi _ _ goal same => same == lift 1 goal &&
        (sides.filter fun (m,b) => lift n b == lift m goal).length + 1 == sides.length
      | _ => false
  | _,_ => false

/-! ### Size and use of terms -/

def sizeE : Expr → Nat
  | .lam _ _ _ t => 1 + sizeE t
  | .app f x => 1 + sizeE f + sizeE x
  | .pack _ x y => 1 + sizeE x + sizeE y
  | .split x _ t => 1 + sizeE x + sizeE t
  | .intro _ _ xs => 1 + (xs.map sizeE).sum
  | .elim _ _ _ bs x => 2 + sizeE x + (bs.map sizeE).sum
  | _ => 1

/-- How often a name is used at most, on one way through the term. -/
def usesE (i : Nat) : Expr → Nat
  | .var j => if i == j then 1 else 0
  | .lam _ _ _ t => usesE (i+1) t
  | .app f x => usesE i f + usesE i x
  | .pack _ x y => usesE i x + usesE i y
  | .split x _ t => usesE i x + usesE (i+2) t
  | .intro _ _ xs => (xs.map (usesE i)).sum
  | .elim _ routes _ bs x =>
    let us := bs.map (usesE i)
    usesE i x + if routes.all (·.all (!·)) then us.foldl max 0 else 2*us.sum
  | _ => 0

/-- What the body does not use is not caught. A type stays: it costs nothing. -/
def trim (used : List Bool) (g : List Sym) : List Sym :=
  g.zipIdx.map fun (x,i) => match x with | .type _ => x | _ => if used.getD i false then x else .absent

/-! ### Running with unknown values -/

def mapDyn (f : Nat → Operand) : Operand → Operand
  | .var i => f i
  | x => x

/-- The types of the unknown words, in the order of `shape` and `place`. -/
def rowsIn : Sym → List Ty
  | .dyn t _ => [t]
  | .node _ _ xs | .fn xs .. | .global _ xs => xs.flatMap rowsIn
  | .pair a b => rowsIn a ++ rowsIn b
  | .recur (.mk g ..) y got => g.flatMap rowsIn ++ rowsIn y ++ got.flatMap rowsIn
  | _ => []

def Ty.arity : Ty → Nat | .fn _ b => b.arity + 1 | _ => 0
def Ty.domains : Ty → List Ty | .fn a b => a::b.domains | _ => []
def Ty.result : Ty → Ty | .fn _ b => b.result | t => t
/-- A function that takes functions. -/
def Ty.higher : Ty → Bool
  | .fn a b => (a matches .fn ..) || b.higher
  | _ => false

/-- A closure can use its declared signature only if no layout depends on
specialization. In particular a polymorphic argument may still be unit. -/
def Ty.concrete : Ty → Bool
  | .only _ | .num _ | .bytes _ | .data _ [] _ => true
  | .pair a b | .fn a b => a.concrete && b.concrete
  | _ => false

/-- The fields of a constructor from their words. -/
def fieldsFrom (k : String) (args : List Ty) (j : Nat) (xs : List Operand) : M (List Sym) := do
  let fs ← fieldsOf k args j
  return (fs.zip (cut (← fieldWords k args j) xs)).map fun
    | (.inl s,_) => s
    | (.inr t,ys) => row t ys

/-- Compile layouts with the same erasure and flattening rules as wordsAs. -/
def kinds : Nat → Ty → M (List IR.Kind)
  | 0,_ => throw tooDeep
  | d+1,t => do
    match t with
    | .unit | .univ | .only _ => return []
    | .open_ => throw "a type without a layout"
    | .opt u => kinds d u
    | .num i =>
      let n ← sizeOf i
      return [if 0 < n && n ≤ 256 then .byte else .num]
    | .bytes _ => return [.beginRow (← alone t),.endRow]
    | .fn .. => return [.clo t.key]
    | .pair a b => return (← kinds d a) ++ (← kinds d b)
    | .data k args _ =>
      let fields : Nat → M (List IR.Kind) := fun j => do
        let fs ← fieldsOf k args j
        return (← fs.mapM fun | .inl _ => pure [] | .inr u => kinds d u).flatten
      if ← isRecord k args then return ← fields 0
      if ((← get).layouts.lookup t.key).isNone then
        modify fun s => {s with layouts := (t.key,[])::s.layouts}
        let rows ← (List.range (← rowsOf k)).mapM fields
        modify fun s => {s with layouts := (t.key,rows)::s.layouts.filter (·.1 != t.key)}
      return [.data t.key (((← read).env.families.lookup k).any (!·.1))]

def signature (role : IR.Role) (args : List Ty) (r : Ty) (captures : List Ty := []) : M IR.Sig := do
  let ins := (← args.mapM (kinds 256)).flatten
  let ins := if role == .closure then IR.Kind.clo (Ty.fn (args.headD .unit) r).key :: ins else ins
  return ⟨ins,← kinds 256 r,role,(← captures.mapM (kinds 256)).flatten⟩

/-- The value of a byte is unchanged on widening. Other conversions into a
byte make the remainder explicit at the point where the source requires it. -/
def asWords (t : Ty) (xs : List Operand) : M (List Operand) := do
  let ks ← kinds 256 t
  unless ks.length == xs.length do throw "word annotation width"
  (ks.zip xs).mapM fun (k,x) => do
    let .var v := x | return x
    let some given := (← get).current.locals.lookup v | throw "missing operand"
    match k,given with
    | .byte,.num => bin .rem x (.const 256)
    | .num,.byte =>
      modify fun s => {s with current := {s.current with widened := v::s.current.widened}}
      return x
    | _,_ => return x

def omitted : Ty → Sym → M (List Bool)
  | .opt u,.absent => return List.replicate (← words u) true
  | .opt u,x => omitted u x
  | .pair a b,.pair x y => return (← omitted a x) ++ (← omitted b y)
  | t,_ => return List.replicate (← words t) false

def writeResult (id : Nat) (sig : IR.Sig) (body : M (α × List Operand)) : M α := do
  let s ← get
  let params := sig.args.length
  modify ({· with code := [], next := params, current := {sig, locals := (List.range params).zip sig.args}})
  let (result,xs) ← body
  unless xs.length == (← get).current.sig.result.length do throw s!"Check: result width in {id}"
  modify fun t => {t with
    code := s.code, next := s.next, current := s.current,
    infos := t.infos.setIfInBounds id t.current,
    fns := t.fns.setIfInBounds id ⟨params,xs.length,t.next,t.code.reverse,xs⟩}
  return result

def write (id : Nat) (sig : IR.Sig) (body : M (List Operand)) : M Unit :=
  writeResult id sig do return ((),← body)

/-- A value that is known, as one that may not be. -/
def constant : Nat → Ty → Machine.Value → M Sym
  | 0,_,_ => throw tooDeep
  | _+1,.num t,v => do
    let some n := Arithmetic.number (← read).shapes t v | throw "not a number"
    return .dyn (.num t) [.const n]
  | n+1,.pair a b,.pair _ _ x y => return .pair (← constant n a x) (← constant n b y)
  | n+1,t@(.data k args _),.node _ j xs => do
    let fs ← fieldsOf k args j
    return .node t j (← (fs.zip xs).mapM fun | (.inl s,_) => pure s | (.inr t,x) => constant n t x)
  | _+1,_,_ => throw "not a constant"

/-- The shape `x` with these words in it. -/
def place (ops : List Operand) (x : Sym) : Sym :=
  match x with
  | .dyn t xs => .dyn t (xs.map (mapDyn fun i => ops.getD i (.const 0)))
  | .node t j xs => .node t j (xs.map (place ops))
  | .pair a b => .pair (place ops a) (place ops b)
  | .fn g base live t => .fn (g.map (place ops)) base live t
  | .global i got => .global i (got.map (place ops))
  | .recur (.mk g base k routes m bs n) y got => .recur (.mk (g.map (place ops)) base k routes m bs n) (place ops y) (got.map (place ops))
  | x => x

mutual
def eval (depth : Nat) (g : List Sym) (base : Nat) (e : Expr) (st : List Sym := []) : M Sym := do
  let deep+1 := depth | throw tooDeep
  match e with
  | .var i =>
    if h : i < g.length then apply deep g[i] st
    else apply deep (.global (base-1-(i-g.length)) []) st
  | .lam _ b _ t => match st with
    | [] => return .fn g base b.live t
    | x::st => do eval deep ((← force deep b.live x)::g) base t st
  | .app f x =>
    -- As in Machine.genAt, an unused let has no argument to evaluate.
    -- Machine.free may already have dropped its free variables from a closure.
    if let .lam _ _ _ t := f then
      unless ← usesArgument t do return ← eval deep (.absent::g) base t st
    eval deep g base f (.later g base x::st)
  | .pack s x y =>
    if let .left::st := st then return ← eval deep g base x st
    if let .right::st := st then return ← eval deep g base y st
    let (l,r) ← match s with
      | .sigma b c _ _ => pure (b.live,c.live)
      | _ => throw "expected the type of a pair"
    return .pair (← force deep l (.later g base x)) (← force deep r (.later g base y))
  | .split x _ t => do
    let (a,b) ← unpair deep (← eval deep g base x)
    eval deep (b::a::g) base t st
  | .intro k j xs =>
    -- Asked for a part that this case does not have: it is never reached.
    unless st.isEmpty do return .absent
    let row ← match (← ofExcept (family (← read).env k)).rows[j]? with | some r => pure r | none => throw "unknown constructor"
    let ys ← (row.fields.zip xs).mapM fun (f,x) => force deep (f.binding k).mode.live (.later g base x)
    let args := row.result.map fun r => match r with | .var v => (ys.reverse.getD v .absent).toTy | _ => .unit
    match ← dataTy k args row.result with
    | .num t =>
      let ns ← ys.mapM fun | .dyn (.num _) [n] => pure n | .dyn (.only _) [] => pure (.const 0) | .absent => nowhere | _ => throw "not a digit"
      return .dyn (.num t) [← introNum t j ns]
    | t@(.only _) => return .dyn t []
    | t => return .node t j ys
  | .elim k routes m bs x => do
    if !st.isEmpty && impossible (← rowsOf k) m bs then return .absent
    let x ← eval deep g base x
    elim deep g base k routes m bs x st
  | .fam .. | .pi .. | .sigma .. => return .type (← typeOf deep g base e)
  | .univ _ => return .type .univ
  | .global k => throw s!"{k} is still a name"

/-- The type that `e` names. A part that is a value is `unit`. -/
def typeOf (depth : Nat) (g : List Sym) (base : Nat) (e : Expr) : M Ty := do
  let deep+1 := depth | throw tooDeep
  return (← typeAlong deep 30 g base e []).2

/-- The type of a value of type `e` after `st`, and which arguments have to be
there. A match on an unknown value gives one layout for all its cases. -/
def typeAlong (depth : Nat) (steps : Nat) (g : List Sym) (base : Nat) (e : Expr) (st : List Sym) : M (List Bool × Ty) := do
  let deep+1 := depth | throw tooDeep
  let done := fun t => pure (st.map fun _ => true,t)
  match e,st with
  | .pi _ b a t,x::st => do
    let live := b.live && (← typeOf deep g base a) != .unit
    let (more,r) ← typeAlong deep steps (x::g) base t st
    return (live::more,r)
  | .pi _ b a t,[] => return ([],.fn (← if b.live then typeOf deep g base a else pure .unit) (← typeOf deep (.absent::g) base t))
  | .sigma _ _ a t,x::st => do
    let (more,r) ← if x matches .left then typeAlong deep steps g base a st else typeAlong deep steps (.absent::g) base t st
    return (true::more,r)
  | .sigma b c a t,[] => return ([],.pair (← if b.live then typeOf deep g base a else pure .unit) (← if c.live then typeOf deep (.absent::g) base t else pure .unit))
  | .lam _ _ _ t,x::st => typeAlong deep steps (x::g) base t st
  | .app f x,_ => typeAlong deep steps g base f (.later g base x::st)
  | .fam k xs,[] => return ([],← dataTy k (← argsOf k (fun n x => do return (← typeAlong deep steps g base x (List.replicate n .absent)).2) xs) xs)
  | .univ _,[] => done .univ
  | .var i,_ => if h : i < g.length then typeHead deep steps g[i] st else typeHead deep steps (.global (base-1-(i-g.length)) []) st
  | .elim k routes m bs x,_ => do
    -- No code comes from a type.
    let s ← get
    let x ← attempt (eval deep g base x) .absent
    set {s with inlineLeft := (← get).inlineLeft}
    typeMatch deep steps (.mk g base k routes m bs 0) x st
  | _,_ => done .unit

def typeHead (depth : Nat) (steps : Nat) (f : Sym) (st : List Sym) : M (List Bool × Ty) := do
  let deep+1 := depth | throw tooDeep
  match f,st with
  -- The layout is the same for all values that a type takes.
  | .type t,_ => return (st.map fun _ => true,t)
  | .later g base e,_ => typeAlong deep steps g base e st
  | .fn g base _ e,x::st => typeAlong deep steps (x::g) base e st
  | .recur r x got,_ => typeMatch deep steps r x (got ++ st)
  | .global i got,_ => match ((← read).entries.getD i default).body with
    | some e => typeAlong deep steps [] i e (got ++ st)
    | none => return (st.map fun _ => true,.unit)
  | _,_ => return (st.map fun _ => true,.unit)

def typeMatch (depth : Nat) (steps : Nat) (r : Rec) (x : Sym) (st : List Sym) : M (List Bool × Ty) := do
  let deep+1 := depth | throw tooDeep
  let .mk g base k routes _ bs _ := r
  let again := routes.any (·.any id)
  let steps+1 := steps | return (st.map fun _ => true,.open_)
  let arm := fun (j : Nat) (xs : List Sym) => do
    let (some arm,some bits) := (bs[j]?,routes[j]?) | throw "unknown constructor"
    let given := (xs.zip bits).flatMap fun (y,again) => if again then [y,.recur r y []] else [y]
    let (used,t) ← typeAlong deep steps g base arm (given ++ st)
    return (used.drop (used.length-st.length),t)
  match x with
  | .node _ j xs => arm j xs
  | _ =>
    if again && st.isEmpty then return ([],.open_)
    let args := match x with | .dyn (.data _ args _) _ => args | _ => []
    let all ← (List.range bs.length).mapM fun j => do
      let xs ← match ← kindOf k with
        | (_,.num ..) | (_,.list ..) => pure ((routes.getD j []).map fun _ => .absent)
        | _ => return ← arm j ((← fieldsOf k args j).map fun
          | .inl s => s
          -- Its type is all that can matter here.
          | .inr t => if t == .unit then .absent else .dyn t [])
      arm j xs
    let (_,t)::ts := all | return (st.map fun _ => true,.unit)
    let some t := ts.foldlM (fun t u => t.join u.2) t | throw "types with two layouts"
    return ((List.range st.length).map fun i => all.any (·.1.getD i true),t)

/-- An argument when it is bound. What need not exist is kept when it is a type. -/
def force (depth : Nat) (live : Bool) (x : Sym) : M Sym := do
  let deep+1 := depth | throw tooDeep
  match x with
  | .later g base e =>
    if live then eval deep g base e
    else match e with
      | .fam .. | .pi .. | .sigma .. => return .type (← typeOf deep g base e)
      | _ => do
        let rec head : Expr → Expr | .app f _ => head f | e => e
        let .var i := head e | return .absent
        -- A name for a type, here or among the entries.
        let known ← if h : i < g.length then pure (g[i] matches .type _)
          else do pure (((← read).entries.getD (base-1-(i-g.length)) default).live == false)
        if known then return .type (← typeOf deep g base e) else return .absent
  | x => return x

/-- A partial application can be stored in a closure before its lambdas
bind the arguments. Only live arguments may remain suspended for shape. -/
def pending (depth : Nat) (live : List Bool) (st : List Sym) : M (List Sym) := do
  let deep+1 := depth | throw tooDeep
  st.zipIdx.mapM fun (x,i) => if live.getD i true then pure x else force deep false x

def forceAll (depth : Nat) (t : Ty) (st : List Sym) : M (List Sym × Ty) := do
  let deep+1 := depth | throw tooDeep
  match st,t with
  | [],.opt t => return ([],t)
  | [],_ => return ([],t)
  | st,.opt t => forceAll deep t st
  | x::st,.fn a b =>
    let x ← force deep (a != .unit) x
    let (xs,r) ← forceAll deep b st
    return (x::xs,r)
  | st,_ => return (← st.mapM (force deep true),.unit)

def apply (depth : Nat) (f : Sym) (st : List Sym) : M Sym := do
  let deep+1 := depth | throw tooDeep
  match f with
  | .global i got => global deep i (got++st)
  | .recur r x got =>
    let .mk g base k routes m bs n := r
    let all := got++st
    if all.any fun x => x matches .left | .right then return ← elim deep g base k routes m bs x all
    if all.length < n then return .recur r x (← pending deep (parameters (underLams m).2) all)
    let v ← elim deep g base k routes m bs x (all.take n)
    if all.length == n then return v
    -- What waits for more is asked again with all of it.
    if v matches .recur .. then elim deep g base k routes m bs x all else apply deep v (all.drop n)
  | .later .. => apply deep (← force deep true f) st
  | _ => match st with
    | [] => return f
    | .left::st => do apply deep (← unpair deep f).1 st
    | .right::st => do apply deep (← unpair deep f).2 st
    | x::st => match f with
      | .fn g base live t => eval deep ((← force deep live x)::g) base t st
      | .dyn (.fn a b) [p] =>
        let xs ← wordsAs deep a (← force deep (a != .unit) x)
        let ds ← freshes (← words b)
        let sig ← signature .closure [a] b
        note ds sig.result
        modify fun s => {s with current := {s.current with calls := (p,sig)::s.current.calls}}
        put (.callPtr ds p xs)
        apply deep (row b (ds.map .var)) st
      | _ => return .absent

/-- An entry with the arguments that it has so far. -/
def global (depth : Nat) (i : Nat) (st : List Sym) : M Sym := do
  let deep+1 := depth | throw tooDeep
  let e := (← read).entries.getD i default
  let some body := e.body | throw s!"{e.name} has no code"
  let arity := e.ty.arity
  if st.length < arity then return .global i (← pending deep e.parameters st)
  let (mine,more) := (st.take arity,st.drop arity)
  if let some w := e.way then
    let (xs,_) ← forceAll deep e.ty mine
    -- Arithmetic.signature includes erased numeric binders. Keep argument
    -- positions, but never emit a trap for a missing polynomial input.
    let ns := xs.map fun
      | .dyn (.num _) [n] => some n
      | .dyn (.only _) [] => some (.const 0)
      | _ => none
    if let some r ← (try some <$> callWay w ns catch _ => pure none) then return ← apply deep r more
  if let (some all,.fn (.num _) r) := (e.table,e.ty) then
    if let some rows ← constants deep r all then
      let (xs,_) ← forceAll deep e.ty mine
      if let [.dyn _ [n]] := xs then return ← apply deep (← look deep i r rows n) more
  if e.size ≤ 60 || e.ty.higher then
    match (← get).inlineLeft with
    | some 0 =>
      if e.parameters.length == arity then
        let xs ← (mine.zip (e.parameters.zip e.ty.domains)).mapM fun (x,live,a) => do
          let x ← force deep live x
          -- Otherwise two different wrappers at each level give 2^n static environments.
          if (a matches .fn ..) && a.concrete then return row a (← wordsAs deep a x)
          return x
        return ← apply deep (← sharedCall deep i body xs) more
    | some (n+1) => modify ({· with inlineLeft := some n})
    | none => pure ()
    return ← eval deep [] i body st
  let (xs,r) ← forceAll deep e.ty mine
  let ops := (← (xs.zip e.ty.domains).mapM fun (x,a) => wordsAs deep a x).flatten
  let id ← match (← get).globals.lookup i with
    | some id => pure id
    | none =>
      let id := (← get).fns.size
      modify fun s => {s with fns := s.fns.push default, infos := s.infos.push {}, globals := (i,id)::s.globals}
      let doms := e.ty.domains
      let ns ← doms.mapM words
      write id (← signature .internal doms r) do
        let vars := cut ns ((List.range ns.sum).map .var)
        wordsAs deep r (← eval deep [] i body (doms.zip vars |>.map fun (a,v) => row a v))
      pure id
  let ds ← freshes (← words r)
  note ds (← kinds 256 r)
  put (.call ds id ops)
  apply deep (row r (ds.map .var)) more

/-- All results in words, when these are numbers that are known. -/
def constants (depth : Nat) (r : Ty) (all : Array Machine.Value) : M (Option (Array (List Nat))) := do
  let deep+1 := depth | throw tooDeep
  let mut out := #[]
  for v in all do
    -- Constant trees contain no suspended calls, so this probe cannot spend inline credit.
    let (code,xs) ← block (do try some <$> wordsAs deep r (← constant deep r v) catch _ => pure none)
    let some xs := xs | return none
    let ns := xs.filterMap fun | .const n => some n | _ => none
    if !code.isEmpty || ns.length != xs.length then return none
    out := out.push ns
  return some out

/-- A row of a table. -/
def look (depth : Nat) (i : Nat) (r : Ty) (rows : Array (List Nat)) (n : Operand) : M Sym := do
  let deep+1 := depth | throw tooDeep
  if let .const n := n then return row r ((rows.getD n []).map .const)
  let width := (rows.getD 0 []).length
  let place ← match (← get).tables.lookup i with
    | some [p] => pure p
    | _ =>
      let s ← get
      let small := rows.all (·.all (· < 256))
      let bytes := rows.foldl (fun b row => row.foldl (fun b n =>
        if small then b.push (UInt8.ofNat n) else (List.range 8).foldl (fun b k => b.push (UInt8.ofNat (n >>> (8*k)))) b) b) ByteArray.empty
      let p := 2 * s.data.size + if small then 1 else 0
      modify ({· with data := s.data ++ bytes, tables := (i,[p])::s.tables})
      pure p
  let (at_,unit) := ((← read).dataStart + place/2,if place % 2 == 1 then 1 else 8)
  let q ← bin .mul n (.const (width*unit))
  let ks ← kinds 256 r
  return row r (← (List.range width).mapM fun k => do
    let offset := at_+unit*k
    let kind := ks.getD k .num
    -- A mixed table has an eight-byte stride even for its byte fields.
    if kind == .byte && unit == 8 then
      unless rows.all (fun xs => xs[k]?.any (· < 256)) do throw "Check: table byte out of range"
    let readSize := if kind == .byte then 1 else unit
    modify fun s => {s with current := {s.current with tables := (s.next,offset,readSize)::s.current.tables}}
    emitAs kind (if readSize == 1 then .load8 q offset else .load q offset))

def unpair (depth : Nat) (x : Sym) : M (Sym × Sym) := do
  let deep+1 := depth | throw tooDeep
  match x with
  | .pair x y => return (x,y)
  | .dyn (.pair a b) xs => do
    let n ← words a
    return (row a (xs.take n),row b (xs.drop n))
  | .absent => return (.absent,.absent)
  | x@(.recur ..) => return (← apply deep x [.left],← apply deep x [.right])
  | _ => throw "not a pair"

/-- A match. -/
def elim (depth : Nat) (g : List Sym) (base : Nat) (k : String) (routes : List (List Bool)) (m : Expr) (bs : List Expr) (x : Sym) (st : List Sym) : M Sym := do
  let deep+1 := depth | throw tooDeep
  let fam ← ofExcept (family (← read).env k)
  let again := routes.any (·.any id)
  -- A recursive motive must work at every constructor, including recursive calls.
  let (ix,known) := match x with
    | .dyn (.data d args is_) _ | .node (.data d args is_) .. =>
      (args.map Sym.type, if again || d != k then [] else is_)
    | _ => (fam.indices.map fun _ => Sym.absent,[])
  let any := match x with | .node t .. => if again then .dyn t [] else x | _ => x
  let motive := fun indices => typeAlong deep 30 g base m (indices ++ any::st)
  let refine := fun () =>
    let exact := (known.zip ix).map fun (e,v) => match e with
      | some (d,i) => Sym.node (.data d []) i []
      | none => v
    motive exact
  let (live,r,indices) ← try
    let (live,r) ← motive ix
    if known.isEmpty then pure (live,r,[]) else
      -- Joining equal layouts can still lose an index needed by the next match.
      -- Preserve the original calling convention and code for these branches.
      let (_,t) ← attempt (refine ()) (live,r)
      pure (live,if t == r then t else r,[])
  catch err =>
    if known.isEmpty || err != "types with two layouts" then throw err
    let (live,r) ← refine ()
    pure (live,r,known)
  -- The index and the subject belong to the motive.
  let st ← (st.zip (live.drop (live.length-st.length))).mapM fun (x,live) => force deep live x
  if r == .univ then return .type (← typeMatch deep 30 (.mk g base k routes m bs 0) x st).2
  let marks := st.any fun x => x matches .left | .right
  if !r.known || (again && marks && r matches .fn ..) then
    let rec_ := Rec.mk g base k routes m bs 0
    return ← if let .node _ j xs := x then inArm deep rec_ st j xs else pure (.recur rec_ x st)
  if again && marks then return ← recursion deep (.mk g base k routes m bs 1000) x st r
  if again then recursion deep (.mk g base k routes m bs st.length) x st r
  else branches deep x r fun j xs => do
    -- Other indices can have a different result layout. Their arms are unreachable.
    unless indices.isEmpty do
      let some ctor := fam.rows[j]? | throw "unknown constructor"
      if (indices.zip ctor.result).any (fun (v,e) => match v,e with
        | some (d,i),.intro d' i' _ => d == d' && i != i'
        | _,_ => false) then return row r (← never (← words r))
    let some arm := bs[j]? | throw "unknown constructor"
    eval deep g base arm (xs ++ st)

/-- One case for each constructor, or only one when it is known. -/
def branches (depth : Nat) (x : Sym) (r : Ty) (arm : Nat → List Sym → M Sym) : M Sym := do
  let deep+1 := depth | throw tooDeep
  let several := fun (which : Operand) (arms : List (M Sym)) => do
    let arms ← arms.mapM fun a => block do
      let x ← a
      return (← wordsAs deep r x, ← omitted r x)
    let bs := arms.map fun (c,ys,_) => (c,ys)
    let ds ← freshes (← words r)
    let result ← kinds 256 r
    let pads := arms.zipIdx.flatMap fun ((_,_,flags),j) =>
      (ds.zip flags).filterMap fun (d,pad) => if pad then some (d,j) else none
    modify fun s => {s with current := {s.current with
      joins := ds.zip result ++ s.current.joins, padding := pads ++ s.current.padding}}
    note ds result
    put (.switch which bs ds)
    return row r (ds.map .var)
  match x with
  | .node _ j xs => arm j xs
  | .dyn (.num t) [n] =>
    let .num _ cs := ((← read).shapes.getD t default).kind | throw "not a number"
    if let .const v := n then
      let j := Arithmetic.tagOf cs v
      return ← arm j (← outNum (← digitsAt t j) n)
    if cs.size == 1 then return ← arm 0 (← outNum (← digitsAt t 0) n)
    -- Which constructor: how many start at or below the number.
    let order := (cs.toList.zipIdx.toArray.qsort fun a b => a.1.least < b.1.least).toList
    let which ← if order.zipIdx.all fun ((c,_),i) => c.least == i then pure n
      else (order.drop 1).foldlM (fun s (c,_) => do bin .add s (← bin .ge n (.const c.least))) (.const 0)
    several which (order.map fun (c,j) => do arm j (← outNum c n))
  | .dyn (.bytes t) [a,e] =>
    let .list end_ more byte there := ((← read).shapes.getD t default).kind | throw "not a list"
    let fields := fun (n : Operand) (r : List Operand) => Arithmetic.spread Sym.absent there [.dyn (.num byte) [n],.dyn (.bytes t) r]
    let exclusive ← alone (.bytes t)
    if a == .const 0 && e == .const 0 then return ← arm end_ []
    let first := (← get).next
    let some which := (← (IR.selectorCode first a e).mapM emit).getLast? | throw "empty row selector"
    let cell : M Sym := do
      let v := (← get).next
      modify fun s => {s with current := {s.current with rows := ⟨first,which,a,e,exclusive,v,0⟩::s.current.rows}}
      arm more (fields (← emitAs .byte (.load a 0)) [← emitAs (.beginRow exclusive) (.load a 8),← emitAs .endRow (.load a 16)])
    let piece : M Sym := do
      -- The cell arm may itself open rows. Identify this match by its first load.
      let v := (← get).next
      modify fun s => {s with current := {s.current with rows := s.current.rows.map fun r =>
        if r.selector == which && r.piece == 0 then {r with piece := v} else r}}
      arm more (fields (← emitAs .byte (.load8 a 0))
        [← emitAs (.beginRow exclusive) (.bin (if exclusive then .step else .add) a (.const 1)),e])
    several which [arm end_ [],cell,piece]
  | .dyn (.data k args _) xs =>
    if ← isRecord k args then return ← arm 0 (← fieldsFrom k args 0 xs)
    let [p] := xs | throw "not a place"
    if let .const j := p then return ← arm j (← fieldsFrom k args j [])
    let tag := (← get).next
    let which ← emit (.tag p)
    let key := (Ty.data k args).key
    let _ ← kinds 256 (.data k args)
    modify fun s => {s with current := {s.current with matchesData := (tag,key)::s.current.matchesData}}
    several which (← (List.range (← rowsOf k)).mapM fun j => pure do
      let n := (← fieldWords k args j).sum
      let ks := (((← get).layouts.lookup key).bind (·[j]?)).getD []
      let ys ← (List.range n).mapM fun i => do
        let v := (← get).next
        modify fun s => {s with current := {s.current with fields := (v,tag,j,i)::s.current.fields}}
        emitAs (ks.getD i .num) (.load p (8*(i+1)))
      arm j (← fieldsFrom k args j ys))
  | .dyn (.only k) _ => match ← kindOf k with
    | (t,.num ..) => do
      let shapes := (← read).shapes
      arm 0 ((← digitsAt t 0).fields.map fun (u,_) => .dyn (.only (shapes.getD u default).name) [])
    | _ => do arm 0 ((← fieldsOf k [] 0).map fun | .inl s => s | .inr _ => .absent)
  | .absent => return row r (← never (← words r))
  | _ => throw "a match on a function"

/-- A value with its unknown words replaced by parameters, from `n` on. -/
def shape (depth : Nat) (x : Sym) : StateT (Nat × List Operand) M Sym := do
  let deep+1 := depth | throw tooDeep
  let row := fun (t : Ty) (xs : List Operand) => do
    let (n,old) ← get
    set (n+xs.length,old ++ xs)
    return Sym.dyn t ((List.range xs.length).map fun i => .var (n+i))
  match x with
  | .absent | .type _ | .left | .right => return x
  | .dyn t xs => row t (← liftM (asWords t xs))
  | .node t .. => row t (← wordsAs deep t x)
  | .pair a b => return .pair (← shape deep a) (← shape deep b)
  | .fn g base live t => return .fn (← (trim ((Machine.free t).tail) g).mapM (shape deep)) base live t
  | .global i got => return .global i (← got.mapM (shape deep))
  | .recur (.mk g base k routes m bs n) y got => return .recur (.mk (← (trim (Machine.freeAll bs) g).mapM (shape deep)) base k routes m bs n) (← shape deep y) (← got.mapM (shape deep))
  | .later .. => shape deep (← force deep true x)

/-- As for recursion, specialize on the static part of the arguments. Infer
the result shape from the body, since a polymorphic result may have no
layout until then. Only dynamic words cross the call boundary. -/
def sharedCall (depth i : Nat) (body : Expr) (xs : List Sym) : M Sym := do
  let deep+1 := depth | throw tooDeep
  let (args,(_,ops)) ← (xs.mapM (shape deep)) (0,[])
  let (out,ks,id) ← match (← get).shared.find? fun (j,ys,_) => i == j && beqs args ys with
    | some (_,_,out,ks,id) => pure (out,ks,id)
    | none =>
      let id := (← get).fns.size
      modify fun s => {s with fns := s.fns.push default, infos := s.infos.push {}}
      let (out,ks) ← writeResult id (← signature .internal (args.flatMap rowsIn) .unit) do
        let (out,(_,ws)) ← shape deep (← eval deep [] i body args) (0,[])
        let ks := (← (rowsIn out).mapM (kinds 256)).flatten
        modify fun s => {s with current := {s.current with sig := {s.current.sig with result := ks}}}
        return ((out,ks),ws)
      modify fun s => {s with shared := (i,args,out,ks,id)::s.shared}
      pure (out,ks,id)
  let ds ← freshes ks.length
  note ds ks
  put (.call ds id ops)
  return place (ds.map .var) out

/-- The arm for a constructor, with its fields and the results for them. A result is
called where it is used, or once before when one way through the code uses it
more often. -/
def inArm (depth : Nat) (rec_ : Rec) (st : List Sym) (j : Nat) (xs : List Sym) : M Sym := do
  let deep+1 := depth | throw tooDeep
  let .mk g base _ routes _ bs arity := rec_
  let (some arm,some bits) := (bs[j]?,routes[j]?) | throw "unknown constructor"
  let mut (body,out) := (arm,[])
  for a in (xs.zip bits).flatMap fun (y,again) => if again then [y,.recur rec_ y []] else [y] do
    let (used,rest) := match body with | .lam _ _ _ t => (usesE 0 t,t) | t => (2,t)
    body := rest
    out := out ++ [← if arity == 0 && (a matches .recur ..) && used ≥ 2 then apply deep a [] else pure a]
  eval deep g base arm (out ++ st)

/-- A recursion is a function of the subject, what it catches, and the arguments. -/
def recursion (depth : Nat) (rec_ : Rec) (x : Sym) (st : List Sym) (r : Ty) : M Sym := do
  let deep+1 := depth | throw tooDeep
  let .mk g base k routes m bs arity := rec_
  let ((x',g',st'),(_params,ops)) ← (do
    return (← shape deep x,← (trim (Machine.freeAll bs) g).mapM (shape deep),← st.mapM (shape deep)) : StateT (Nat × List Operand) M _) (0,[])
  -- The recursive subject ranges over every sort. Its outer index must
  -- neither specialize the function nor split the recursion cache.
  let x' := match x' with
    | .dyn (.data d args _) ops => Sym.dyn (.data d args) ops
    | _ => x'
  let key := Rec.mk g' base k routes m bs arity
  let id ← match (← get).recs.find? fun (q,t,ys,_) => q == key && t.beq true r && beqs ys (x'::st') with
    | some (_,_,_,id) => pure id
    | none =>
      let id := (← get).fns.size
      modify fun s => {s with fns := s.fns.push default, infos := s.infos.push {}, recs := (key,r,x'::st',id)::s.recs}
      write id (← signature .recursive ((x'::(g' ++ st')).flatMap rowsIn) r) do
        wordsAs deep r (← branches deep x' r (inArm deep key st'))
      pure id
  let ds ← freshes (← words r)
  note ds (← kinds 256 r)
  put (.call ds id ops)
  return row r (ds.map .var)

/-- A value in the words of its type. -/
def wordsAs (depth : Nat) (t : Ty) (x : Sym) : M (List Operand) := do
  let deep+1 := depth | throw tooDeep
  match t,x with
  | .unit,_ | .only _,_ => return []
  | _,.later .. => wordsAs deep t (← apply deep x [])
  -- Here the type is clear, also when the recursion alone does not say it.
  | .fn .., .recur (.mk _ _ _ _ _ _ 0) _ [] => wordsAs deep t (← apply deep x [])
  | .opt t,.recur .. => wordsAs deep t x
  | .pair .., .recur (.mk _ _ _ _ _ _ 0) _ [] => wordsAs deep t (← apply deep x [])
  | .opt u,_ => if x matches .absent then return (List.replicate (← words u) (.const 0)) else wordsAs deep u x
  | .pair a b,.dyn (.pair c d) xs => if t == .pair c d then asWords t xs else
    let (x,y) ← unpair deep x
    return (← wordsAs deep a x) ++ (← wordsAs deep b y)
  | _,.dyn u xs => if t.bare == u.bare then asWords t xs else throw s!"{repr u} where {repr t} is expected"
  | .pair a b,.pair x y => return (← wordsAs deep a x) ++ (← wordsAs deep b y)
  | .bytes i,.node _ j xs => do
    let .list end_ _ byte there := ((← read).shapes.getD i default).kind | throw "not a list"
    if j == end_ then return [.const 0,.const 0]
    let [b,rest] := Arithmetic.gather there xs | throw "not a list"
    let ws ← wordsAs deep t rest
    let b ← wordsAs deep (.num byte) b
    let ds ← freshes 2
    note ds (← kinds 256 t)
    put (if ← alone t then .call ds Helper.near.id (b ++ ws ++ [.const 0]) else .call ds Helper.cons.id (b ++ ws))
    return ds.map .var
  | .data k args _,.node _ j xs => do
    let fs ← fieldsOf k args j
    let ws := (← (fs.zip xs).mapM fun | (.inl _,_) => pure [] | (.inr t,x) => wordsAs deep t x).flatten
    if ← isRecord k args then return ws
    if ws.isEmpty then return [.const j]
    let [kind] ← kinds 256 t | throw "invalid cell width"
    modify fun s => {s with current := {s.current with cells := (s.next,t.key,j,ws.length+1)::s.current.cells}}
    return [← emitAs kind (.make (.const j::ws) (some t.key))]
  | .fn a b,.fn .. | .fn a b,.global .. | .fn a b,.recur .. => do
    let (x',(n,ops)) ← shape deep x (0,[])
    let id ← match (← get).closures.find? fun ((c,d,y),_) => a.beq true c && b.beq true d && x' == y with
      | some (_,id) => pure id
      | none =>
        let id := (← get).fns.size
        modify fun s => {s with fns := s.fns.push default, infos := s.infos.push {}, closures := ((a,b,x'),id)::s.closures}
        let k ← words a
        write id (← signature .closure [a] b (rowsIn x')) do
          -- The first parameter is the closure, with what it caught.
          let ks := (← get).current.sig.captures
          let caught ← (List.range n).mapM fun i => emitAs (ks.getD i .num) (.load (.var 0) (8*(i+1)))
          let f := place caught x'
          let out ← wordsAs deep b (← apply deep f [row a ((List.range k).map fun i => .var (i+1))])
          if out == caught && !caught.isEmpty && (← get).next == k+1+n then
            modify fun s => {s with current := {s.current with unpack := true}}
          return out
        pure id
    modify fun s => {s with current := {s.current with closures := (s.next,id)::s.current.closures}}
    return [← emitAs (.clo (Ty.fn a b).key) (.make (.const id::ops) none)]
  | _,.absent => never (← words t)
  | _,_ => throw s!"{x.show} where {repr t} is expected"
end

/-! ### A module -/

/-- The entries, the oldest first. -/
def world (w : Surface.World) : Except String World := do
  let k := w.env.kernel
  let s := Arithmetic.shapes w
  let items := k.module.items
  let es ← Arithmetic.entries s k.families items
  let level := k.level.toList
  -- Constructor numbers are local to a family, starting at zero. Reserve zero
  -- even for an empty program (it also marks the end of a list of cells).
  let count := k.families.families.foldl (fun n (_,_,f) => max n f.rows.length) 0
  let dataStart := Wasm.dataStart count
  let empty : World := ⟨s,k.families,dataStart,#[],level⟩
  let mut out := #[]
  for ((i,e),j) in (items.zip es).reverse.zipIdx do
    -- What fills a hole can have no name.
    let n := ((level.find? (·.2 == j)).map (·.1)).getD s!"entry {j}"
    if !i.mode.live then out := out.push {name := n, live := false, body := i.body}; continue
    let (ty,_) ← (typeOf limit [] out.size i.ty).run {empty with entries := out} |>.run {}
    out := out.push {name := n, ty, parameters := parameters i.ty, body := i.body, way := e.way, table := e.table, size := (i.body.map sizeE).getD 0}
  return {empty with entries := out}

/-- Information needed for text input and output, in addition to the words.
The host must reject an out-of-range input before it reaches the code. -/
private def commandFields (names : String → Nat → String) (t : Ty) : M String := do
  let maker := fun k j => do
    let n := names k j
    if n == "?" then throw "a constructor has no name for the command"
    return reprStr n
  match t with
  | .num i =>
    let .num n _ := ((← read).shapes.getD i default).kind | throw "unknown number type"
    let bound := if n == 0 then Wasm.wordSize else min n Wasm.wordSize
    return s!", \"below\": \"{bound}\""
  | .bytes i =>
    let s := (← read).shapes.getD i default
    let .list e m _ live := s.kind | throw "unknown byte list"
    unless live.all id do throw "the command cannot check an erased field"
    return s!", \"bytes\": [{← maker s.name e}, {← maker s.name m}]"
  | .only k =>
    unless (← fieldsOf k [] 0).isEmpty do throw "the command cannot check an erased field"
    return s!", \"record\": true, \"makers\": [[{← maker k 0}, []]]"
  | .fn .. => throw "the command cannot read or print a function"
  | _ => throw "the command needs data for each input and the result"

/-- What the host has to know to read and write a value: as JSON, each type of
data with its constructors and where their fields are. -/
partial def layouts (text : Bool) (names : String → Nat → String) (todo : List Ty) (done : List (String × String)) : M (List (String × String)) := do
  match todo with
  | [] => return done
  | t::todo => if (done.lookup t.key).isSome then layouts text names todo done else
    match t with
    | .pair a b => layouts text names (a::b::todo) ((t.key,s!"\{\"pair\": [{repr a.key}, {repr b.key}], \"words\": {← words t}}")::done)
    | .data k args _ => do
      let rows ← (List.range (← rowsOf k)).mapM fun j => do return (names k j,← fieldsOf k args j)
      if text then
        if args.contains .unit then throw "the command cannot check an index of a value"
        if rows.any fun (_,fs) => fs.any (· matches .inl .absent) then
          throw "the command cannot check an erased field"
        if rows.any (·.1 == "?") then throw "a constructor has no name for the command"
      let fields := rows.flatMap fun (_,fs) => fs.filterMap fun | .inr t => some t | .inl _ => none
      let show_ := rows.map fun (n,fs) => s!"[{repr n}, [{", ".intercalate (fs.map fun | .inr t => reprStr t.key | .inl _ => "null")}]]"
      layouts text names (fields ++ todo) ((t.key,s!"\{\"record\": {← isRecord k args}, \"words\": {← words t}, \"makers\": [{", ".intercalate show_}]}")::done)
    | .opt u => if text then throw "the command cannot read a dependent value" else layouts text names (u::todo) ((t.key,s!"\{\"opt\": {repr u.key}, \"words\": {← words t}}")::done)
    | _ => do
      let extra ← if text then commandFields names t else pure ""
      layouts text names todo ((t.key,s!"\{\"words\": {← words t}{extra}}")::done)

/-- The functions for the outside, by their numbers. -/
def emitExports (names : List String) : M (List (String × Nat)) := names.mapM fun name => do
  let some i := (← read).names.lookup name | throw s!"no function {name}"
  let ty := ((← read).entries.getD i default).ty
  let id := (← get).fns.size
  modify fun s => {s with fns := s.fns.push default, infos := s.infos.push {}}
  let ns ← ty.domains.mapM words
  write id (← signature .entry ty.domains ty.result) do
    let vars := cut ns ((List.range ns.sum).map .var)
    wordsAs limit ty.result (← global limit i (ty.domains.zip vars |>.map fun (a,v) => row a v))
  return (name,id)

/-- A plain sum uses an unboxed number for an empty payload. A live
    recursive field in a sum occupies at least one word. For other fields
    (including erased and zero-width fields) take the conservative bound.
    Check even families supplied solely by a caller. -/
def tagsBelow (start : Nat) (w : World) : Bool :=
  start > 0 && w.env.families.all fun (_,_,fam) =>
    (fam.rows.drop start).all fun row =>
      row.fields.any fun | .child mode _ => mode.live | _ => false

/-- Check the numbers before constant folding as well as the emitted literals. -/
def numbersFit (w : World) : Bool :=
  w.shapes.all fun shape => match shape.kind with
    | .num size cs => size ≤ wordSize && cs.all (fun c => c.least < wordSize)
    | _ => true

def validateOutput (start : Nat) (w : World) (s : State) : Except String Unit := do
  unless tagsBelow start w do throw "constructor tag overlaps memory addresses"
  let plain := s.fns.map Fn.plain
  let fresh := Rows.fresh s.infos s.layouts
  let tidy := s.fns.mapIdx fun i f => f.tidy i fresh
  unless numbersFit w && Audit.small plain && Audit.small tidy do
    throw "number does not fit in a 64-bit word"
  IR.Check.program s.layouts s.infos s.fns
  unless Audit.fresh plain && Audit.fresh tidy do
    throw "assignment reads a variable that is not earlier than its destination"

/-- Keep the compositional emission phase separate from the final checks. -/
def exportedAt (start : Nat) (names : List String) : M (List (String × Nat)) := fun w s => do
  let (ids,out) ← ((emitExports names).run w).run s
  validateOutput start w out
  return (ids,out)

def exported (names : List String) : M (List (String × Nat)) := fun w => exportedAt w.dataStart names w

/-- What the host has to know, as JSON: the types of the functions, how values are
laid out, and what each closure caught, so that a value can be moved. -/
def layout (text : Bool) (makers : String → Nat → String) (names : List String) : M String := do
  let w ← read
  let types := names.map fun name => (name,(w.entries.getD ((w.names.lookup name).getD 0) default).ty)
  let caught := (← get).closures.reverse.map fun ((_,_,x),id) => (id,rowsIn x)
  let visible ← layouts text makers (types.flatMap fun (_,t) => t.result::t.domains) []
  let all ← layouts false makers (caught.flatMap (·.2)) visible
  let closures := caught.map fun (id,ts) => s!"\"{id}\": [{", ".intercalate (ts.map (reprStr ·.key))}]"
  let fns := types.map fun (n,t) => s!"{repr n}: \{\"args\": [{", ".intercalate (t.domains.map (reprStr ·.key))}], \"result\": {repr t.result.key}}"
  return s!"\{\"functions\": \{{", ".intercalate fns}},\n \"closures\": \{{", ".intercalate closures}},\n \"types\": \{{",\n  ".intercalate (all.reverse.map fun (k,v) => s!"{repr k}: {v}")}}}\n"

/-- The module of WebAssembly with these functions for the outside, and its layout.
Only a finished program comes here: `certify` alone says what that is, for `yuta`
and for this. A function that nobody gave to a Spec has no code, and is refused
where it is used. -/
def compile {prepare : Builder} {all : List Module} (c : CheckedWorld prepare all) (makers : String → Nat → String) (names : List String) (text := false) : Except String (ByteArray × String) := do
  let w ← world c.world
  -- The names of the program. A function that fills a Spec has another one in the kernel.
  let w := {w with names := ← names.mapM fun name => do
    let some e := c.world.fns.lookup name | throw s!"no function {name}"
    let .done f := e.state | throw s!"nothing fills {name}"
    let some i := w.names.lookup f.key | throw s!"{name} has no code"
    -- A returned function also has domains in Wasm. It must not silently
    -- become extra command arguments.
    if text && (w.entries.getD i default).ty.domains.length != f.names.length then
      throw "the command cannot print a function"
    return (name,i)}
  let translate := fun (initial : State) => do
    let ((exports,layout),s) ← ((do return (← exported names,← layout text makers names) : M _).run w).run initial
    let data : Wasm.Tables := ⟨w.dataStart,s.data⟩
    let annotated := Rows.finishTyped s.fns data s.infos s.layouts
    let fs := annotated.map Prod.fst
    let reuse := fun i => (s.infos[i]?).any fun info =>
      info.sig.role == .recursive && (fs[i]?.bind (Reuse.plan · info)).isSome
    unless fs.all Deep.Check.locals do throw "invalid local scope before reuse"
    let report ← Pool.specialize fs exports s.infos s.layouts
    let fs := report.bodies
    let pools := report.plans.mapIdx fun i p => if reuse (report.origin i) then none else p
    let direct := (List.range s.fns.size).countP reuse
    let reuse := fun i => reuse (report.origin i)
    let skipped := s.globals.length + s.shared.length + s.recs.length - report.candidates
    let reasons := [Pool.Reason.use,.layout,.late,.indirect,.join,.call,.certificate].map report.reasons.count
    let stats := s!"\"reuse\": \{\"direct\": {direct}, \"unsupported\": {skipped}, \"candidates\": {report.candidates}, \"rejected\": {report.rejected}, \"blocked\": {report.blocked}, \"guarded\": {report.guarded}, \"reasons\": {repr reasons}, \"workers\": {(pools.filter (·.isSome)).size}}"
    let kinds := fs.mapIdx fun i _ => (annotated[report.origin i]?).map Prod.snd |>.getD []
    let p ← Deep.Check.checked fs 64 s.fns.size kinds
    let entries := exports.map fun (name,id) => (name,p.start+id)
    return (Wasm.binary p.bodies entries data p.frames reuse (pools ++ pools) fs.size (s.closures.map Prod.snd) s.fns.size p.kinds,
      "{" ++ stats ++ ", " ++ (layout.drop 1).toString)

  -- Some programs require static constructors or suspended arguments.
  translate {} <|> translate {inlineLeft := none}

/-- Name the constructors by their position in the source declaration. -/
def named {all : List Module} (checked : CheckedWorld build all) (names : List String) (text := false) :
    Except String (ByteArray × String) := Id.run do
  -- `System.Reply#…` is the type `Reply` of `System`.
  let makers := fun (k : String) j => ((all.flatMap fun m => m.items.filterMap fun
    | .data d => if (k.takeWhile fun c => c != '#' && c != '[') == m.name ++ "." ++ d.name then (d.ctors.getD [])[j]? else none
    | _ => none).head?.map (·.name)).getD "?"
  return compile checked makers names text

end Surface.Compile
