import Yuta.Surface.Arithmetic
import Yuta.Surface.Reread

/-! UK-H48. The ways that are found (`Arithmetic.find`) against the code, at the ends
of the types and at some numbers between, for the functions of `Word` and for
functions that are almost right. -/
open Surface UK2

private def ok (x : Except String α) : IO α := IO.ofExcept x

/-- Each is `Word` with one change, and the functions that must have no way. -/
def wrong : List (String × String × List String) := [
  -- The carry of the first digit is used twice.
  ("addBit(a2, b2, c1)","addBit(a2, b2, c0)",["addByte","addU64","add","sub","mul"]),
  -- Two digits change places.
  ("(c7, U64(s7, s6,","(c7, U64(s6, s7,",["addU64","add","sub","mul"]),
  -- A digit is not turned over.
  ("U64(flipByte(a7), flipByte(a6)","U64(flipByte(a7), a6",["flipU64","sub"]),
  -- A step from the lowest digit up.
  ("mulBit(mulBit(a, x, b7), x, b6)","mulBit(mulBit(a, x, b6), x, b7)",["mulByte","mulU64","mul"]),
  -- Wrong at one input of eight. The digit still has a way, as every function of bits is a polynomial.
  ("1 => (1, c); };","1 => (1, 1); };",["addByte","addU64","add","sub","mul"]),
  -- One is lost only when all digits but the highest are full.
  ("let (c7, s7) = addByte(a7, b7, c6);\n      (c7, U64","let (c7, s7) = addByte(a7, b7, 0);\n      (c7, U64",["addU64","add","sub","mul"])]

/-- More forms than those of `Word`: from the highest digit down, from the lowest
up with a match on the carry, a type that is not a power of two, and a function
that is a number of one type read as another. -/
def more := "Library More { use Word;
  data Six { 0; 1; 2; 3; 4; 5; }
  data Wide { W(Bit, Byte) = 0; }
  data Gap { Low(Bit) = 0; High(Byte) = 2; }
  fn next(x: Six): Six { match x { 0 => 1; 1 => 2; 2 => 3; 3 => 4; 4 => 5; 5 => 0; } }
  fn double(x: Byte): (Bit, Byte) { addByte(x, x, 0) }
  fn wide(x: Byte): Wide { W(0, x) }
  fn back(x: Wide): Byte { match x { W(c, b) => b; } }
  fn there(x: Byte): Byte { match wide(x) { W(c, b) => b; } }
  fn sum(x: Byte, y: Byte): Wide { let (c, r) = addByte(x, y, 0); W(c, r) }
  fn gap(x: Byte): Gap { High(x) }
  fn whole(x: Byte): Byte { match x { B(a7, a6, a5, a4, a3, a2, a1, a0) => x; } }
  fn times(x: U64, y: U64, z: U64): U64 { add(mul(x, y), mul(x, z)) }
  fn neither(x: Byte, y: Bit): Byte { match y { 0 => x; 1 => flipByte(x); } }

  fn reopened(x: Byte): Byte { match flipByte(x) { B(a7, a6, a5, a4, a3, a2, a1, a0) => B(a7, a6, a5, a4, a3, a2, a1, a0); } }
  fn less(x: Byte, y: Byte): Bit { let (c, r) = addByte(x, flipByte(y), 1); flipBit(c) }
}"

def samples (n : Nat) : List Nat := ([0,1,2,3,n/3,n/2-1,n/2,n/2+1,0xff00ff00ff00ff % n,n-2,n-1].filter (· < n)).eraseDups

/-- The names with a way, and how many inputs differ. -/
def compare (texts : List String) : IO (List (String × String) × Nat × Nat) := do
  let all := (← texts.mapM fun t => ok (parse "text" t)).flatten
  let b ← ok (build all)
  ok (Reread.everything all b)
  let k := b.world.env.kernel
  let s := Arithmetic.shapes b.world
  let es ← ok (Arithmetic.entries s k.families k.module.items)
  let names := b.world.env.log.filterMap fun (e,_) => match e with | .const n _ _ => some n | _ => none
  let mut found := []
  let mut tried := 0
  let mut bad := 0
  for (n,e) in names.zip es do if let some w := e.way then
    found := (n,w.show)::found
    let inputs := w.args.foldr (fun (t,n) r => (samples n).flatMap fun i => r.map ((t,i)::·)) [[]]
    for xs in inputs do
      tried := tried+1
      let actual := do
        let vs ← xs.mapM fun (t,i) => Arithmetic.numeral s limit t i
        Arithmetic.answer s (← (vs.foldlM (Machine.enter (Machine.evalAt limit)) e.value).toOption)
      let p := w.poly.at_ fun | .arg i => (xs.getD i (0,0)).2 | _ => 0
      match actual with
      | some (out,b) => unless out == w.out && (p % (w.out.size : Int)).toNat == b do
          bad := bad+1
          if bad < 5 then IO.println s!"{n} differs"
      | none => bad := bad+1; IO.println s!"{n} has no value"
  return (found,tried,bad)

def main : IO UInt32 := do
  let word ← IO.FS.readFile "Examples/Word/Word.yuta"
  let mut failed := false
  let (found,tried,bad) ← compare [word,more]
  for (n,p) in found.reverse do IO.println s!"{n} = {p}"
  IO.println s!"{found.length} ways, {tried} inputs, {bad} differ"
  failed := bad > 0 || found.length < 22 || tried < 5136
  for n in ["addU64","flipU64","sub","mul"] do unless (found.lookup s!"Word.{n}").isSome do
    failed := true; IO.println s!"no way for {n}"
  for n in ["next","double","wide","there","sum","gap","times","neither"] do unless (found.lookup s!"More.{n}").isSome do
    failed := true; IO.println s!"no way for {n}"
  -- A comparison is the upper part of a number, and `reopened`
  -- opens a number that was computed.
  for n in ["less","reopened"] do if (found.lookup s!"More.{n}").isSome then
    failed := true; IO.println s!"a way for {n}"
  for (old,new,none_) in wrong, minimum in [31,231,3487,957,31,231] do
    if (word.splitOn old).length != 2 then failed := true; IO.println s!"no place for {old}"
    let (found,tried,bad) ← compare [word.replace old new]
    IO.println s!"{new}: {tried} inputs, {bad} differ"
    if bad > 0 || tried < minimum then failed := true
    for n in none_ do if let some p := found.lookup s!"Word.{n}" then
      failed := true; IO.println s!"  a way for {n}: {p}"
  return if failed then 1 else 0
