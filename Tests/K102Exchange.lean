import K10.Exchange
namespace Yuta.K10.Exchange.Tests
open K7

def l := include_str "../Examples/Exchange/Left.yuta"
def r := include_str "../Examples/Exchange/Right.yuta"
def f := include_str "../Examples/Exchange/Fixed.yuta"

def calls (first second : String) : Except String String := do
  let a ← link first
  let b ← link second
  render (runTwo a.program.code b.program.code tags)

#guard (calls l l).toOption == some "(2, (0, 1))"
#guard (calls r r).toOption == some "(1, (2, 0))"
#guard (calls l r).toOption == some "(0, (1, 2))"
#guard (calls r l).toOption == some "(0, (1, 2))"
#guard (build f).toOption.isSome
#guard (match link f with | .error "NoFixedPoint violated" => true | _ => false)
#guard (link (l.replace "Impl.Left" "Impl.Right")).toOption.isNone
#guard (link (r.replace "fn move(a, b, c) { (c, (a, b))" "fn move(a, b, c) { (b, (c, a))")).toOption.isNone
#guard (link (l.replace "move" "other")).toOption.isNone
#guard (link (l.replace "(b, (c, a))" "(b, (b, a))")).toOption.isNone
#guard (link (l.replace "(b, (c, a))" "(a, (b, c))")).toOption.isNone

-- Check every permutation through the full source -> emitted code path.
def outcomes := ["(a, (b, c))","(a, (c, b))","(b, (a, c))","(b, (c, a))",
    "(c, (a, b))","(c, (b, a))"].map fun body =>
  let src := l.replace "(b, (c, a))" body
  ((build src).toOption.isSome, (link src).toOption.isSome)
#guard outcomes == [(true,false),(true,false),(true,false),(true,true),(true,true),(true,false)]

-- A single provider's route must remain stable even on repeated values.
#guard (do
  let b ← link r
  render (runTwo b.program.code b.program.code (triple (.atom 7) (.atom 7) (.atom 7)))
  : Except String String).toOption == some "(7, (7, 7))"

example (xs : Inputs) : runTwo (direct left) (direct right) xs = some (pack xs) := by
  have eq : xs ∘ left ∘ right = xs := by
    funext i
    revert i
    simp [Fin.forall_fin_succ,left,right,triple]
  rw [runTwo,directExact left xs]
  simp [unpackPack]
  exact (directExact right (xs ∘ left)).trans (by rw [show (xs ∘ left) ∘ right = xs from eq])

end Yuta.K10.Exchange.Tests
