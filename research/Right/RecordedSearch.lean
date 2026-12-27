import research.Right.ReadRecorded

namespace Right.Recorded.Search
open Surface UK2

/-- Extract the actual three compiler subterms for this generator's grammar.
Substitute the telescope, newest first. Do not beta-reduce away a dead branch.
The two let occurrences have different parameters even though both bind f. -/
def offers (w : World) : Err Offer := do
  let some (.app (.lam _ _ _ (.app (.lam _ _ _ (.app _ outer)) second)) first) :=
    w.defs.lookup "M.test" | throw "expected two lets and at0"
  let second := subst [first] second
  let outer := subst [second,first] outer
  return fun _ ps _ _ _ _ => match ps.map Reread.nameOf with
    | ["a"] => .ok first
    | ["x"] => .ok second
    | ["u"] => .ok outer
    | _ => .error "unrecorded occurrence"

def number : Nat → Meaning.Val → Option Nat
  | _+1,.con "Z" [] => some 0
  | n+1,.con "S" [x] => (number n x).map Nat.succ
  | _,_ => none

def result (ms : List Module) : Err String := do
  let some x := (Meaning.evalAt ms 200 "M" [] (.name {} "test" [])).bind (number 100)
    | throw "no source number"
  return (List.range x).foldl (fun s _ => "S(" ++ s ++ ")") "Z"

structure Count where
  n : Nat := 0
  different : Nat := 0
  missed : Nat := 0
  rejectedSame : Nat := 0
  missedFirst : Nat := 0
  missedEarly : Nat := 0
  deriving Repr

def trial (src made : String) (acc : Count) : Err Count := do
  let (ms,w) ← load src
  let (other,k) ← load made
  let source ← result ms
  let actual ← Surface.run k "M.test" []
  unless source == (← Surface.run w "M.test" []) && actual == (← result other) do
    throw "source/kernel mismatch before swapping"
  let different := source != actual
  -- First check the unmodified translations. Any rejection is a regression.
  compareOne .strict (← offers w) ms w
  let offer ← offers k
  compareOne .strict offer other k
  let yes := fun mode => (compareOne mode offer ms k).isOk
  return {
    n := acc.n+1, different := acc.different + different.toNat
    missed := acc.missed + (different && yes .strict).toNat
    rejectedSame := acc.rejectedSame + (!different && !yes .strict).toNat
    missedFirst := acc.missedFirst + (different && yes .first).toNat
    missedEarly := acc.missedEarly + (different && yes .early).toNat }

def search (limit : Nat) : IO Unit := do
  let rows := (← IO.FS.lines ".lake/recorded/pairs.tsv").toList.take limit
  for tag in ["branch","shadow","dead","capture"] do
    let mut acc : Count := {}
    for (line,i) in rows.zipIdx do
      let [kind,src,made,_,_] := line.splitOn "\t" | throw (.userError "invalid row")
      unless kind == tag do continue
      match trial src made acc with
      | .ok t => acc := t
      | .error e => throw (.userError s!"row {i}: {e}\n{src}\n{made}")
    IO.println s!"{tag} {repr acc}"
    unless acc.missed == 0 do throw (.userError "strict missed a difference")
    if limit >= 512 then
      unless acc.n == 128 && acc.different == (if tag == "dead" then 0 else 128) &&
          acc.missedFirst == (if tag == "branch" then 128 else 0) &&
          acc.missedEarly == (if tag == "shadow" || tag == "capture" then 128 else 0) do
        throw (.userError "unexpected control count")

end Right.Recorded.Search

def main (args : List String) : IO Unit :=
  Right.Recorded.Search.search ((args.head?.bind String.toNat?).getD 512)
