import Tests.Certified

/-! Numbers and constructors as functions (`Yuta/Surface/Written.lean`). The
comparison does not believe what the elaborator says a number is, and
`Program.right` holds for a program with numbers, read as if written in full. -/
namespace Tests.ShortForms
open Surface UK2 UK3 Reread

def text : String := "Spec M { data Bit { 0; 1; } data Byte { B(Bit, Bit, Bit, Bit, Bit, Bit, Bit, Bit) = 0; } data N { 0; S(N) = 1; }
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
def forged (more less : String) (text := text) : Bool := match built text,parse "program" (text.replace less more) with
  | .ok (_,b),.ok other => !(everything other b).isOk
  | _,_ => false

#guard ((built text).map fun (all,b) => (everything all b).isOk).toOption == some true
#guard forged "251" "250"
#guard forged "{ 4 }" "{ 3 }"
#guard forged "251 =>" "250 =>"
/-! What was recorded is needed, and only the right number passes. -/
#guard tells text fun w => {w with shorts := {}}
#guard tells text fun w => {w with shorts := w.shorts.map fun p _ => .number (.name p "0" [])}

/-! The theorems hold for a program with numbers, also through a Spec. -/
def isThree : Meaning.Val → Bool | .con "S" [.con "S" [.con "S" [.con "0" []]]] => true | _ => false
#guard Certified.holds text == some true
#guard Certified.holds text .whole == some true
#guard (Certified.value text "M" "got").map isThree == some true
#guard (Certified.totals text [("M","is")]).map (·.map (·.isSome)) == some [true]

def parts : String := "Spec D { data N { 0; S(N) = 1; } } Spec C { use D; type T; fn make(n: N): T; fn size(t: T): N; law same(n: N): size(make(n)) == n; }
  Impl I : C { data T { T(N); } fn make(n: N): T { T(n) } fn size(t: T): N { match t { T(n) => n; } } }
  Proof P : C(I) { law same(n: N): size(make(n)) == n { refl } }
  Spec U { use D; use C; fn got: N { size(make(3)) } law is: got == 3; }
Proof ByU : U { use D; use C; law is: got == 3 { same(3) } }"
#guard Certified.holds parts == some true
/-! Every part is read as the linked world wrote it out. -/
#guard ((built parts).map fun (all,b) => (everything all b).isOk).toOption == some true
#guard forged "make(4)" "make(3)" parts
#guard forged "same(4)" "same(3)" parts
#guard tells parts fun w => {w with shorts := {}}
#guard (Certified.value parts "U" "got").map isThree == some true
end Tests.ShortForms
