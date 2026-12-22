import YutaLang.Rows

namespace Tests.Rows
open YutaLang.Rows

def pred := include_str "../Examples/B26/Pred.yuta"
def twice := include_str "../Examples/B26/Double.yuta"
def mirror := include_str "../Examples/B26/Mirror.yuta"
def convert := include_str "../Examples/B26/Convert.yuta"

def run (src arg : String) := (parseRows src).bind fun f => process "run" f [arg]
def test (src arg out : String) := (run src arg).toOption == some out
def rejects (src : String) := !((parseRows src).bind fun f => process "check" f []).isOk

#guard recognizes pred && !(recognizes "Spec Plain { fn reuse id; }")
#guard test pred "Succ(Succ(Zero))" "Succ(Zero)"
#guard test pred "Zero" "Zero"
#guard test twice "Succ(Succ(Zero))" "Succ(Succ(Succ(Succ(Zero))))"
#guard test mirror "Join(Text(A),B,Join(Blank,C,Text(B)))"
  "Join(Join(Text(B), C, Blank), B, Text(A))"
#guard test convert "Cons(On,Cons(Off,Nil))" "Push(Push(Empty, Off), On)"
#guard test convert "Nil" "Empty"

-- Declarations, branch coverage, field scope and nominal types.
#guard rejects (pred.replace "Succ(Nat)" "Succ(Other)")
#guard rejects (pred.replace "Zero;" "")
#guard rejects (pred.replace "Zero;" "Zero; Zero;")
#guard rejects (pred.replace "Zero => Zero;" "")
#guard rejects (pred.replace "Zero => Zero;" "Zero => Zero; Zero => Zero;")
#guard rejects (pred.replace "Zero => Zero;" "Fake => Zero;")
#guard rejects (pred.replace "Succ(previous)" "Succ")
#guard rejects (pred.replace "=> previous" "=> Zero")
#guard rejects (pred.replace "=> previous" "=> n")
#guard rejects (pred.replace "case n" "case other")
#guard rejects (mirror.replace "Join(right, mark, left)" "Join(left, mark, left)")
#guard rejects (mirror.replace "Join(left, mark, right)" "Join(left, mark, left)")
#guard rejects (convert.replace "Push(rest, x)" "Cons(x, rest)")
#guard rejects (convert.replace "Impl Collect : Spec.Sequence" "Impl Collect : Spec.Other")
#guard !(run pred "Succ").isOk
#guard !(run pred "Zero trailing").isOk
#guard !(run mirror "Text(Blank)").isOk
#guard !(run convert "Empty").isOk
#guard !(run convert "Cons(On, Empty)").isOk

def signal := include_str "../Examples/B26/Signal.yuta"
#guard test signal "Stop" "Go"
#guard test signal "Go" "Wait"
#guard test signal "Wait" "Stop"

#guard (match run (mirror.replace "Join(right, mark, left)" "Join(left, mark, left)") "Blank" with
  | .error e => e.contains "left used 2 times" && e.contains "right used 0 times"
  | _ => false)

end Tests.Rows
