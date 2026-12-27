import Yuta.Surface.Fast
import Yuta.Surface.Closed
import Yuta.Surface.Choose

/-! **The outside is a part too, and its interface is one Spec.** A loop has the
text of `Tool` and of the types in it, and nobody else gives them. A tool is what
fills `Tool` (`connect`), so it is checked against the types that the loop knows,
once, when they meet.

The loop itself works with `Data`: constructors by their names. Between that and
the values of a machine there is one translation, `Machines.put` and `get`. It
reads the declarations in the loop's own text, and so no place has numbers of
constructors in it, or names of a tool. -/
namespace Outside
open Surface

/-- What the loop declares: what a tool passes and is given, what a tool is, and
what the outside may do to files. -/
def texts : List (String × String) := [
  ("Examples/Word/Word.yuta",include_str "../../Examples/Word/Word.yuta"),
  ("Examples/Word/Bytes.yuta",include_str "../../Examples/Word/Bytes.yuta"),
  ("Examples/Outside/System.yuta",include_str "../../Examples/Outside/System.yuta"),
  ("Examples/Outside/Tool.yuta",include_str "../../Examples/Outside/Tool.yuta"),
  ("Examples/Outside/World.yuta",include_str "../../Examples/Outside/World.yuta")]

def own : Err (List Module) := return (← texts.mapM fun (p,t) => parse p t).flatten

/-- A tool with the loop. -/
structure Connected where
  own : List Module
  tool : List Module
  program : Closed build (own ++ tool)

def connect (tool : List Module) : Err Connected := do
  let own ← own
  -- The loop supplies only Specs and Libraries, so its prefix stays in place.
  let tool := (← Choose.decided (own ++ tool)).drop own.length
  return ⟨own,tool,← (release (← certify build (own ++ tool))).close⟩

/-- A value of a type that the loop declares. -/
inductive Data where
  | con (name : String) (fields : List Data)
  | byte (n : UInt8)
  | bytes (b : ByteArray)
  deriving Inhabited

partial def Data.beq : Data → Data → Bool
  | .con a xs,.con b ys => a == b && xs.length == ys.length && (xs.zip ys).all fun (x,y) => x.beq y
  | .byte a,.byte b => a == b
  | .bytes a,.bytes b => a == b
  | _,_ => false
instance : BEq Data := ⟨Data.beq⟩

/-- A declaration of the loop, by the name of the type alone. -/
def declared (own : List Module) (ty : String) : Err (String × DataDecl) :=
  match own.flatMap fun m => m.items.filterMap fun | .data d => if d.name == ty then some (m.name ++ "." ++ ty,d) else none | _ => none with
  | [x] => .ok x
  | _ => .error s!"the loop has no type {ty}"

def fieldTypes (c : Ctor) : Err (List String) := c.fields.mapM fun p => match p.ty with
  | some (.name _ x []) => .ok x
  | _ => .error s!"the loop cannot pass {c.name}"

/-- How a machine holds values: `V` is what it applies, and `R` what is looked at. -/
structure Machines where
  V : Type
  R : Type
  look : V → R
  apply : V → V → Err V
  /-- A function of the program. -/
  fn : String → Err V
  /-- Of this type, the constructor with this number, with its fields. -/
  intro : String → Nat → List V → Err V
  out : R → Err (Nat × List R)
  /-- Faster ways for bytes in a row, when it has them. -/
  putBytes : Option (ByteArray → Err V) := none
  getBytes : R → Option ByteArray := fun _ => none

namespace Machines
variable (m : Machines) (own : List Module)

def call (f : String) (xs : List m.V) : Err m.V := do xs.foldlM m.apply (← m.fn f)

def maker (ty con : String) : Err (List m.V → Err m.V) := do
  let (key,d) ← declared own ty
  let some j := (d.ctors.getD []).findIdx? (·.name == con) | throw s!"the loop has no constructor {con} in {ty}"
  return m.intro key j
def make (ty con : String) (xs : List m.V) : Err m.V := do (← m.maker own ty con) xs

def bitOf (n : UInt8) (i : Nat) : String := if (n.toNat >>> i) % 2 == 1 then "1" else "0"
def putByte (n : UInt8) : Err m.V := do
  m.make own "Byte" "B" (← [7,6,5,4,3,2,1,0].mapM fun i => m.make own "Bit" (bitOf n i) [])

/-- Bytes in a row, with each byte made once. -/
def eachByte : Err (ByteArray → Err m.V) := do
  let bytes ← (Array.range 256).mapM fun n => m.putByte own (UInt8.ofNat n)
  let more ← m.maker own "Bytes" "More"
  let nil ← m.make own "Bytes" "End" []
  return fun b => b.data.foldrM (fun x r => more [bytes.getD x.toNat nil,r]) nil

partial def put (ty : String) : Data → Err m.V
  | .byte n => m.putByte own n
  | .bytes b => match m.putBytes with
    | some f => f b
    | none => throw "the machine is not ready"
  | .con c xs => do
    let (_,d) ← declared own ty
    let some k := (d.ctors.getD []).find? (·.name == c) | throw s!"the loop has no constructor {c} in {ty}"
    m.make own ty c (← ((← fieldTypes k).zip xs).mapM fun (t,x) => put t x)

/-- The constructor at the top, by its name, with its fields and their types. -/
def top (ty : String) (v : m.R) : Err (String × List (String × m.R)) := do
  let (_,d) ← declared own ty
  let (j,xs) ← m.out v
  let some c := (d.ctors.getD [])[j]? | throw s!"not a {ty}"
  return (c.name,(← fieldTypes c).zip xs)

partial def getByte (v : m.R) : Err UInt8 := do
  let (_,bits) ← m.top own "Byte" v
  return UInt8.ofNat (← bits.foldlM (init := 0) fun n (t,b) => do return 2*n + (if (← m.top own t b).1 == "1" then 1 else 0))

partial def getBytes' (v : m.R) (got : ByteArray := .empty) : Err ByteArray := do
  if let some b := m.getBytes v then return got ++ b
  match ← m.top own "Bytes" v with
  | (_,[(_,x),(_,r)]) => getBytes' r (got.push (← m.getByte own x))
  | _ => return got

partial def get (ty : String) (v : m.R) : Err Data := match ty with
  | "Byte" => .byte <$> m.getByte own v
  | "Bytes" => .bytes <$> m.getBytes' own v
  | _ => do
    let (c,xs) ← m.top own ty v
    return .con c (← xs.mapM fun (t,x) => get t x)

end Machines

/-- The constructors of the loop's types as functions, each checked by the kernel once. -/
def constructors {all : List Module} (c : Closed build all) (own : List Module) :
    Err (List ((String × Nat) × Fed c.world.env.kernel)) := do
  let ds := own.flatMap fun m => m.items.filterMap fun | .data d => some (m.name ++ "." ++ d.name,d) | _ => none
  return (← ds.mapM fun (key,d) => (d.ctors.getD []).zipIdx.mapM fun (k,j) => do
    let args ← (← fieldTypes k).mapM fun t => do return UK2.Expr.fam (← declared own t).1 []
    let f := UK2.Expr.intro key j ((List.range args.length).reverse.map .var)
    return ((key,j),← c.load (args.foldr (.lam .many (.pass .reuse)) f) (args.foldr (.pi .many (.pass .reuse)) (.fam key [])))).flatten

/-- The machine of `yuta run`, where each application is proved (`Fed.apply`). -/
def proved {all : List Module} (c : Closed build all) (made : List ((String × Nat) × Fed c.world.env.kernel)) : Machines where
  V := Fed c.world.env.kernel
  R := Machine.Value
  look := (·.value)
  apply f x := f.apply x
  fn := c.fn
  intro key j :=
    match made.lookup (key,j) with
    | some f => fun xs => xs.foldlM (Fed.apply · ·) f
    | none => fun _ => .error s!"no constructor {j} of {key}"
  out
    | .node _ j xs => .ok (j,xs)
    | _ => .error "not a constructor"

/-- The machine with words and arrays (UK-H48), which has no proof yet, and what it has loaded. -/
def fast {all : List Module} (c : Closed build all) (s : Fast.Shapes) (m : Fast.Tables) (es : Array Fast.Entry) : Machines where
  V := Fast.Value
  R := Fast.Value
  look := id
  apply := Fast.enter m UK2.limit
  fn key := do
    let some e := c.world.fns.lookup key | throw s!"no function {key}"
    let .done f := e.state | throw s!"{key} is not finished"
    -- The newest is the first.
    let some e := (c.world.env.kernel.level.get? f.key).bind fun i => es[es.size-1-i]? | throw s!"{key} has no entry"
    return e.value
  intro key j xs := do
    let k := match c.world.env.kernel.entry (.fam key []) with | .fam n _ => n | _ => key
    let some t := s.findIdx? (·.name == k) | throw s!"no type {key}"
    return m.intro t j xs
  out v := match m.out v with | some r => .ok r | none => .error "not a constructor"
  putBytes := (s.findIdx? (·.kind matches .list ..)).map fun t b => .ok (.piece t b 0)
  getBytes
    | .piece _ b i => some (b.extract i b.size)
    | _ => none

end Outside
