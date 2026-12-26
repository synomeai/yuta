import Tests.Certified

/-! Numbers and constructors as functions (`Surface/Written.lean`). The
comparison does not believe what the elaborator says a number is, and
`Program.right` holds for a program with numbers, read as if written in full. -/
namespace Tests.ShortForms
open Surface UK2 UK3 Reread

def text : String := "Library M { data Bit { 0; 1; } data Byte { B(Bit, Bit, Bit, Bit, Bit, Bit, Bit, Bit); } data N { 0; S(N); }
  fn high: Byte { 250 }
  fn three: N { 3 }
  fn is(b: Byte): N { match b { 250 => 3; _ => 0; } }
  fn got: N { is(high) } }"

def built (s : String) : Err (List Module × Built) := do
  let all ← parse "program" s
  return (all,← build all)

def tells (s : String) (f : World → World) : Bool :=
  match built s with
  | .error _ => false
  | .ok (all,b) => (everything all b).isOk && !(everything all {b with world := f b.world}).isOk

/-- Take every number for the one after it, both in what is read and in what was built. -/
def forged (more less : String) : Bool := match built text,parse "program" (text.replace less more) with
  | .ok (_,b),.ok other => !(everything other b).isOk
  | _,_ => false

#guard ((built text).map fun (all,b) => (everything all b).isOk).toOption == some true
#guard forged "251" "250"
#guard forged "{ 4 }" "{ 3 }"
#guard forged "251 =>" "250 =>"
/-! What was recorded is needed, and only the right number passes. -/
#guard tells text fun w => {w with shorts := {}}
#guard tells text fun w => {w with shorts := w.shorts.map fun p _ => .number (.name p "0" [])}

/-- As `Certified.load`, but written in full. -/
def load (s : String) : Option (List Module × World) := do
  let (all,b) ← (built s).toOption
  return (← (b.world.written all).toOption,b.world)

def isThree : Meaning.Val → Bool | .con "S" [.con "S" [.con "S" [.con "0" []]]] => true | _ => false
#guard ((load text).map fun (all,b) => (certify all b (Certified.sourcesOf all b)).isSome) == some true
#guard ((load text).bind fun (all,b) => (answer? all b (Certified.sourcesOf all b) 60 "M" "got").map (isThree ·.val)) == some true
#guard ((load text).map fun (all,b) => (total? all b (Certified.sourcesOf all b) "M" "is").isSome) == some true
end Tests.ShortForms
