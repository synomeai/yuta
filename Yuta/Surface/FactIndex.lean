import Yuta.Kernel.Syntax
import Std.Data.HashMap.Lemmas

namespace Surface.Reread.FactIndex
open Yuta.Term Std

/-- Do not traverse the whole subtree to search for a transition.
The table still compares the complete expressions. -/
private def key : Expr → UInt64
  | .global x => hash x
  | .intro _ i (.global x :: _) => mixHash (hash i) (hash x)
  | .intro k i _ => mixHash (hash k) (hash i)
  | .fam k _ | .elim k .. => hash k
  | .var i | .univ i => hash i
  | _ => 0

local instance : Hashable Expr := ⟨key⟩
private abbrev Facts := List (Expr × Expr)

/-- Insert from the right so the first transition wins. -/
private def build (cap : Nat) : Facts → HashMap Expr Expr
  | [] => HashMap.emptyWithCapacity cap
  | (x,y)::fs => (build cap fs).insert x y

private theorem lookup (cap : Nat) (fs : Facts) (x : Expr) :
    (build cap fs)[x]? = fs.lookup x := by
  induction fs with
  | nil => simp [build]
  | cons p fs ih =>
    cases p
    rw [build, HashMap.getElem?_insert, List.lookup_cons, ih]
    grind

def visit (step : Expr → Expr) (t : Expr) : Expr :=
  step <| match t with
  | .pi k b a u => .pi k b (visit step a) (visit step u)
  | .lam k b a u => .lam k b (visit step a) (visit step u)
  | .sigma b c a u => .sigma b c (visit step a) (visit step u)
  | .app a u => .app (visit step a) (visit step u)
  | .pack a x y => .pack (visit step a) (visit step x) (visit step y)
  | .split x m b => .split (visit step x) (visit step m) (visit step b)
  | .fam k xs => .fam k (xs.map (visit step))
  | .intro k i xs => .intro k i (xs.map (visit step))
  | .elim k r m bs x => .elim k r (visit step m) (bs.map (visit step)) (visit step x)
  | t => t
termination_by t
decreasing_by all_goals first | (simp_wf; omega) | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

/-- Short contexts and single transitions do not need a table. -/
private def useIndex (fs : Facts) (t : Expr) : Bool :=
  match t with
  | .elim .. | .lam .. | .app .. | .split .. => fs.length > 16
  | _ => false

def run (fs : Facts) (t : Expr) :=
  if useIndex fs t then
    let table := build fs.length fs
    visit (fun x => table[x]?.getD x) t
  else visit (fun x => (fs.lookup x).getD x) t

theorem run_eq (fs : Facts) : run fs = visit (fun x => (fs.lookup x).getD x) := by
  funext t
  simp only [run, lookup, ite_self]

end Surface.Reread.FactIndex
