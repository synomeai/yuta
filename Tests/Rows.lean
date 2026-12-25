import YutaLang.Rows
import YutaLang.Execute

namespace Tests.Rows
open YutaLang.Rows YutaLang.Execute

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

namespace Tests.Rows.Composition
open YutaLang.Rows YutaLang.Execute

def nat := include_str "../Examples/B27/Natural.yuta"
def seqSrc := include_str "../Examples/B27/Sequence.yuta"
def invokeFn (src name x : String) :=
  ((parseRows src).bind fun f => process "run" f [name,x]).toOption
def sample := "Cons(On, Cons(Off, Nil))"
def stack := "Push(Push(Empty, Off), On)"
#guard invokeFn nat "quadruple" "Succ(Zero)" == some "Succ(Succ(Succ(Succ(Zero))))"
#guard invokeFn seqSrc "toStack" sample == some stack
#guard invokeFn seqSrc "toList" stack == some sample
#guard invokeFn seqSrc "roundTrip" sample == some sample
#guard invokeFn seqSrc "roundTrip" "Nil" == some "Nil"
#guard invokeFn seqSrc "roundTrip" "Empty" == none
#guard invokeFn seqSrc "private" sample == none
#guard !(run seqSrc sample).isOk
#guard ((parseRows seqSrc).bind fun f => process "run" f [sample] (some "roundTrip")).toOption == some sample
#guard !((parseRows seqSrc).bind fun f => process "check" f [] (some "missing")).isOk
#guard rejects (nat.replace "double(double(n))" "quadruple(n)")
#guard rejects (nat.replace "double(double(n))" "missing(n)")
#guard rejects (nat.replace "double(double(n))" "double(n,n)")
#guard rejects (nat.replace "double(double(n))" "Zero")
#guard rejects (nat.replace "fn double(n)" "fn quadruple(n)")
#guard rejects (nat.replace "fn double(n)" "fn hidden(n)")
#guard rejects (seqSrc.replace "toList(toStack(xs))" "toStack(toStack(xs))")
#guard rejects (seqSrc.replace "toList(toStack(xs))" "toStack(xs)")
#guard rejects (seqSrc.replace "Empty => Nil;" "")
def more := seqSrc.replace "inductive Bit" "inductive Flag { No; Yes; } inductive Bit"
#guard invokeFn more "roundTrip" sample == some sample
#guard rejects (more.replace "toList(linear s: Stack(Bit)): List(Bit)"
  "toList(linear s: Stack(Flag)): List(Flag)")
def mutualCalls := (nat.replace "fn reuse double" "fn reuse again(linear n: Nat): Nat; fn reuse double").replace
  "fn double(n)" "fn again(x) { quadruple(x) } fn double(n)"
#guard rejects (mutualCalls.replace "double(double(n))" "again(n)")
#guard invokeFn mutualCalls "again" "Succ(Zero)" == some "Succ(Succ(Succ(Succ(Zero))))"
#guard !((parseRows mutualCalls).bind fun f => do
  invoke 64 3 (← compileProject 64 f) "again" "Zero").isOk

def stage (src : String) := (parseRows src).bind fun f => do
  lookup (← compileProject 64 f).library "next"
def matchesSignal (src : String) := ((stage signal).bind fun a => do
  connect a (← stage src)).isOk
#guard matchesSignal signal
#guard matchesSignal (signal.replace "inductive Signal" "inductive Other { X; } inductive Signal")
#guard !matchesSignal (signal.replace "Stop; Wait; Go;" "Go; Wait; Stop;")
#guard !matchesSignal (signal.replace "Signals" "OtherSpec")
#guard !matchesSignal ((signal.replace "Signal" "Color").replace "Colors" "Signals")
#guard !((stage signal).bind fun s => (certify s.cod 64 .absent).map (fun _ => ())).isOk

open YutaRun.Direct
def malformed (src : String) (fn : String) (make : Key → YutaRun.Value) :=
  ((parseRows src).bind fun f => do
    let s ← lookup (← compileProject 64 f).library fn
    return !(certify s.cod 64 (make s.cod)).isOk).toOption == some true

-- A valid outer selector cannot conceal a wrong arity, child or payload.
#guard malformed signal "next" fun k =>
  if h : 0 < k.root.decl.shape.rows.length then node k.root.decl ⟨0,h⟩ [.absent] else .absent
#guard malformed seqSrc "toStack" fun k =>
  let d := k.root.decl
  if h : 1 < d.shape.rows.length then
    node d ⟨1,h⟩ [node d ⟨0,by omega⟩ [],.absent]
  else .absent
#guard malformed nat "double" fun k =>
  let d := k.root.decl
  if h : 1 < d.shape.rows.length then node d ⟨1,h⟩ [.absent] else .absent

end Tests.Rows.Composition

namespace Tests.Rows.Failure
open YutaLang.Rows Composition

def upgrade := include_str "../Examples/B28/Upgrade.yuta"
def invalid := "Cons(Data, Cons(V1, Cons(Data, Nil)))"
def valid := "Cons(V1, Cons(Data, Cons(V1, Nil)))"
def updated := "Cons(V2, Cons(Data, Cons(V1, Nil)))"

#guard invokeFn upgrade "upgrade" "Nil" == some "Err(Missing, Nil)"
#guard invokeFn upgrade "upgrade" "Cons(V1, Nil)" == some "Err(Truncated, Cons(V1, Nil))"
#guard invokeFn upgrade "upgrade" invalid == some ("Err(Unknown, " ++ invalid ++ ")")
#guard invokeFn upgrade "upgrade" valid == some ("Ok(" ++ updated ++ ")")
#guard invokeFn upgrade "tryUpgrade" invalid == some invalid
#guard invokeFn upgrade "tryUpgrade" valid == some updated
#guard invokeFn upgrade "recover" "Err(Truncated, Cons(V1, Nil))" == some "Cons(V1, Nil)"
#guard invokeFn upgrade "recover" "Err(Cons(V1, Nil), Truncated)" == none
#guard invokeFn upgrade "recover" "Ok(Cons(Missing, Nil))" == none
#guard invokeFn upgrade "upgrade" "Cons(V1)" == none
#guard invokeFn upgrade "upgrade" "Cons(V1, V2)" == none

-- Coverage, field order, nominal typing, and exclusive access to the input.
#guard rejects (upgrade.replace "Cons(V1, Nil) => Err(Truncated, xs);" "")
#guard rejects (upgrade.replace "Cons(Data, _)" "Cons(V2, _)")
#guard rejects (upgrade.replace "Cons(V2, _)" "Cons(t, _)")
#guard rejects (upgrade.replace "Cons(V1, Nil)" "Cons(Unknown, Nil)")
#guard rejects (upgrade.replace "Err(Unknown, xs)" "Err(xs, Unknown)")
#guard rejects (upgrade.replace "Ok(Cons(V2, Cons(x, tail)))" "Ok(Cons(V2, tail))")
#guard rejects (upgrade.replace "Ok(Cons(V2, Cons(x, tail)))" "Ok(Cons(x, Cons(x, tail)))")
#guard rejects (upgrade.replace "Ok(Cons(V2, Cons(x, tail)))" "Ok(Cons(x, xs))")
#guard rejects (upgrade.replace "Cons(V2, _)" "Cons(V2, xs)")
#guard rejects (upgrade.replace "Err(Unknown, xs)" "Err(Unknown, Nil)")
#guard rejects (upgrade.replace "Err(Unknown, xs)" "Err(Unknown, _)")
#guard rejects (upgrade.replace "Err(Unknown, original) => original;" "")
#guard rejects (upgrade.replace "Err(Reason, List(Byte))" "Err(Reason, Result)")
#guard rejects (upgrade.replace "Err(Reason, List(Byte))" "Err(Reason, List(Reason))")
#guard rejects (upgrade.replace "case xs" "fold xs")
#guard !((parseRows upgrade).bind fun f => do
  invoke 1 100 (← compileProject 256 f) "upgrade" valid).isOk

-- Same signature and linear usage, but deliberately corrupt the header.
-- Exchanging implementations needs a relational law about the original.
def corrupt := upgrade.replace "Cons(Data, _) => Err(Unknown, xs)"
  "Cons(Data, tail) => Err(Unknown, Cons(V1, tail))"
#guard !rejects corrupt
#guard invokeFn corrupt "tryUpgrade" "Cons(Data, Nil)" == some "Cons(V1, Nil)"

end Tests.Rows.Failure

namespace Tests.Rows.Rhs
open YutaLang.Rows

-- Both operations are forward references. swap and keep have identical
-- types, so swapping their slots would typecheck but change the answer.
def src := "Spec Maps {
  inductive Bit { Off; On; }
  inductive Flag { Low; High; }
  inductive Duo { Both(Bit, Bit); }
  fn reuse pair(linear d: Duo): Duo;
  fn reuse wrap(linear x: Bit): Duo;
  fn reuse swap(linear x: Bit): Bit;
  fn reuse keep(linear x: Bit): Bit;
}
Impl Example : Spec.Maps {
  fn pair(d) { case d { Both(x, y) => Both(swap(x), keep(y)); } }
  fn wrap(x) { Both(keep(swap(x)), Off) }
  fn swap(x) { case x { On => Off; Off => On; } }
  fn keep(x) { x }
}"

def runWith (s fn arg : String) (budget : Nat) := (parseRows s).bind fun f => do
  invoke 128 budget (← compileProject 128 f) fn arg

#guard (runWith src "pair" "Both(Off, Off)" 3).toOption == some "Both(On, Off)"
#guard (runWith src "wrap" "On" 3).toOption == some "Both(Off, Off)"
#guard (runWith src "pair" "Both(Off, Off)" 2).toOption == none
#guard rejects (src.replace "keep(y)" "keep(x)")
#guard rejects (src.replace "keep(y)" "keep")
#guard rejects (src.replace "keep(y)" "keep(y, Off)")
#guard rejects (src.replace "keep(y)" "keep(Low)")
#guard rejects (src.replace "Both(x, y)" "Both(x, wrap)")
#guard rejects (src.replace "On => Off" "On => swap(On)")
#guard rejects ((src.replace "On => Off" "On => keep(On)").replace "fn keep(x) { x }" "fn keep(x) { swap(x) }")
#guard !rejects (src.replace "On => Off" "On => keep(On)")
#guard (runWith (src.replace "On => Off" "On => keep(On)") "swap" "Off" 1).toOption == some "On"

def count := "Spec Counts {
  inductive Nat { Z; S(Nat); }
  fn reuse inc(linear x: Nat): Nat;
  fn reuse walk(linear x: Nat): Nat;
}
Impl Step : Spec.Counts {
  fn walk(x) { fold x { Z => Z; S(n) => inc(inc(n)); } }
  fn inc(x) { S(x) }
}"

#guard (runWith count "walk" "S(S(Z))" 5).toOption == some "S(S(S(S(Z))))"
#guard (runWith count "walk" "S(S(Z))" 4).toOption == none
#guard (runWith (count.replace "fold x" "case x") "walk" "S(S(Z))" 3).toOption == some "S(S(S(Z)))"
#guard rejects (count.replace "inc(inc(n))" "walk(n)")
#guard rejects (count.replace "inc(inc(n))" "inc(Z)")

end Tests.Rows.Rhs
