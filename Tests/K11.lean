import K11.Guarantee
import K11.Order
import K11.Fold
import K11.Interaction

namespace Yuta.K11.Tests
open K10 K10.Z

def works (s : String) := (Yuta.K11.build s).toOption.isSome
def run (s : String) := (Yuta.K11.build s).toOption.bind (call · 73)
def chain := Compare.repeated 10
#guard run chain == some 73
#guard ((Yuta.K11.build chain).map cost).toOption == some 62

-- A nominal type is visible without exposing its implementation.
def typ (x : String) := "Spec { fn " ++ x ++ " : U1 = pi many linear t:U0. U0; }"
def opaqueTypes := typ "A" ++ typ "B"
def identity := "Impl { fn test : pi many linear x:A. A = lam many linear x:A. x; }"
#guard works (opaqueTypes ++ identity)
#guard !works (opaqueTypes ++ identity.replace "x:A. A" "x:A. B")
#guard !works (opaqueTypes ++ identity.replace "x:A. x" "x:A. A")
#guard !works (Compare.level 1 ++ Compare.level 0)
#guard !works (Compare.level 0 ++ Compare.level 0)

def swapped (first second : String) := do
  let [a] ← (Z.parse.run first).toOption | none
  let [b] ← (Z.parse.run second).toOption | none
  let ds ← (Z.parse.run (Compare.level 1)).toOption
  let (x,y) ← (alternatives ⟨empty,[]⟩ a b ds).toOption
  return (x.codes.head? == y.codes.head?,← call x 8,← call y 8)
def alt := (Compare.level 0).replace "x:A. x;" "x:A. split(pack(sig index linear i:A. A,x,x),A,i,y,y);"
#guard swapped (Compare.level 0) alt == some (true,8,8)
#guard (swapped (Compare.level 0) ((Compare.level 0).replace "ghost" "index")).isNone
#guard !works "Impl { fn once : pi once index A:U0. pi once linear x:A. A =
  lam once index A:U0. lam once linear x:A. x; }"
#guard !works "Impl { fn bad : pi many index A:U0. pi once linear x:A. pi many index B:U0. A =
  lam many index A:U0. lam once linear x:A. lam many index B:U0. x; }"

#guard Interaction.test 0 && Interaction.test 4 && Interaction.test 10
#guard run (Interaction.base ++ Interaction.entry) == some 73
def loan := include_str "../Examples/Environment/Loans.yuta"
def req := include_str "../Examples/Environment/Request.yuta"
#guard works loan && works req
#guard !works (loan.replace "back(l,r)" "back(l,l)")
#guard !works (req.replace "k(request(C,R,handler,c))" "k(c)")
#guard (do
  let o ← (Yuta.K11.build req).toOption
  let f :: _ ← instantiate o | none
  let id : K7.Value := .closure (.var 0) []
  let some (.atom x) := K7.run 64 [f,id,.atom 17]
    (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.var 1)) | none
  return x) == some 17

open K92.Examples
#guard [0,1,2,4,8].all fun n => ((Fold.execute (num n)).bind (Fold.depth 16)) == some n
#guard ((Fold.execute (len items)).bind (Fold.depth 16)) == some 2
#guard (Fold.project (bit false)).isNone
#guard !works (Fold.source 2 true)
#guard !works ((Fold.source 2).replace "seed))" "step(z,seed)))")

def cycle (k : Order.Kind) : List Order.Edge := [⟨0,1,k⟩,⟨1,0,.init⟩]
#guard (cycle .call).all (Order.admissible 2)
#guard [Order.Kind.init,.proof,.signature].all fun k => !(cycle k).all (Order.admissible 2)
def redex : Term 0 := .app (.lam .once .index (.univ 1) (.var 0)) (.univ 0)
#guard compareAt 0 redex (.univ 0) == .unknown
#guard compareAt 2 redex (.univ 0) == .equal
#guard compareAt 2 redex (.univ 1) == .distinct
-- The same signature even admits a provider that ignores both operations.
-- Test the observable contract on the shared downstream layer as well.
def witness := do
  let [send,first] ← (Z.parse.run Interaction.base).toOption | none
  let [_,other] ← (Z.parse.run (Interaction.base.replace "send(A,b,send(A,a,x))" "x")).toOption | none
  let o ← (add ⟨empty,[]⟩ send).toOption
  let ds ← (Z.parse.run (Interaction.layer 0)).toOption
  let (p,q) ← (alternatives o first other ds).toOption
  return (p.codes.head? == q.codes.head?,← Interaction.trace 4 p,← Interaction.trace 4 q)
#guard witness == some (true,[1,2,1,2],[])
def admitted (s : String) := (Yuta.K11.build s).toOption.any fun o => (Guarantee.admit o).isSome
#guard admitted Interaction.base
#guard admitted (Interaction.base.replace "send(A,b,send(A,a,x))" "b(a(x))")
#guard !admitted (Interaction.base.replace "send(A,b,send(A,a,x))" "x")
#guard !admitted (Interaction.base.replace "send(A,b,send(A,a,x))" "a(b(x))")
def returned (s : String) : Bool := Id.run do
  let .ok o := Yuta.K11.build s | return false
  let some (f :: _) := instantiate o | return false
  let some (.pair (some (.atom 71)) none) := K7.run 64
    [f,.pair (some (.atom 71)) none] (.app (.var 0) (.var 1)) | return false
  return true
#guard returned loan
#guard !works (loan.replace "recover(A,O,L,R,back,lend(h),x)"
  "split(lend(h),sig linear erase v:A. O,l,r,pack(sig linear erase v:A. O,x,back(l,r)))")

-- A fixed-point redex is never certified as a normal form.
def omegaFn : Term 0 := .lam .once .index (.univ 0) (.app (.var 0) (.var 0))
#guard compareAt 2 (.app omegaFn omegaFn) (.univ 0) == .unknown
#guard (do
  let [a,b] ← (Z.parse.run opaqueTypes).toOption | none
  let [changed] ← (Z.parse.run ((typ "A").replace "pi many" "pi once")).toOption | none
  return (alternatives ⟨empty,[]⟩ a changed [b]).toOption.isNone) == some true

#guard [0,1,4,8,16].all fun n => ((Fold.dynamic (num n)).bind (Fold.depth 32)) == some n
#guard ((Fold.dynamic (len items)).bind (Fold.depth 16)) == some 2
#guard !works (Fold.adapter.replace "step(i,x)" "x")
#guard !works (Fold.adapter.replace "step(i,x)" "step(s(i),x)")
end Yuta.K11.Tests
