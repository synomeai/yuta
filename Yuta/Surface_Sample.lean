import Yuta.Surface_Terms

/-! Small closed values, to look for an input where a law is false. A law that
survives is not proved by this; one that fails has a counterexample. -/
namespace Surface
open Yuta.Term Yuta.Term.Expr

/-- How many values of one type are listed. A value left out can only hide a
counterexample. -/
def few : Nat := 40

/-- Missing observations never establish an index equality. -/
def agreeOnIndex (x y : E Expr) : Bool :=
  match x,y with
  | .ok a,.ok b => a == b
  | _,_ => false

/-- A search with a limit on how many terms it computes. What is left when the
limit is reached is unknown, so a limit too can only hide a counterexample. -/
abbrev Tries := StateM Nat

def tried (t : Expr) : Tries (E Expr) := do
  let n ← get
  if n == 0 then return .error "no tries left"
  set (n-1)
  return compute t

/-- More tries than any search has time for. -/
def allTries : Nat := 1000000000000

/-- What the fields of a constructor must be for its result `r` to be the index
`i`: `C(x, y): D(S(x), y)` at `D(S(Z), Z)` has `x = Z` and `y = Z`. None if two
constructors differ. What a call in `r` says of a field is left to the check of
the whole index. -/
def forced (r i : Expr) (known : List (Nat × Expr)) : Option (List (Nat × Expr)) :=
  match r,i with
  | .var v,i => some (if (known.lookup v).isSome then known else (v,i)::known)
  | .intro k j xs,.intro k' j' ys =>
    if k != k' || j != j' then none else
    (xs.attach.zip ys).foldlM (fun known (⟨x,_⟩,y) => forced x y known) known
  | _,_ => some known

mutual
/-- Closed values of a closed type with at most `n` constructors inside each
other. Functions are not listed. A field that the index names is read off it, so
it is as large as it is there: a proof about a value is no deeper than one about
another. -/
partial def valuesIn (d : Yuta.Term.Env) (n : Nat) (a : Expr) : Tries (List Expr) := do
  match n,← tried a with
  | n+1,.ok (.fam k ix) => match d.families.lookup k with
    | none => return []
    | some (_,f) => do
      let mut out := []
      let at_ ← ix.mapM tried
      for (row,j) in f.rows.zipIdx do
        let read := fun known (r,i) => match i with
          | .ok i => forced r i known
          | .error _ => some known
        let some known := (row.result.zip at_).foldlM read [] | continue
        for xs in ← fieldsIn d n k known row.fields [[]] do
          if row.result.length == ix.length && (← (row.result.zip at_).allM fun (r,i) =>
              return agreeOnIndex (← tried (subst xs r)) i) then
            out := .intro k j xs.reverse :: out
      return out.reverse.take few
  | _,.ok s@(.sigma _ _ x t) => do
    let us ← valuesIn d n x
    return (← us.flatMapM fun u => return ((← valuesIn d n (subst [u] t)).take (max 3 (few / us.length))).map (.pack s u ·)).take few
  | _,_ => return []

/-- Every field varies, also when not every combination is listed, but for the
ones in `known`, by their variables under all of the fields. -/
partial def fieldsIn (d : Yuta.Term.Env) (n : Nat) (k : String) (known : List (Nat × Expr)) : List Field → List (List Expr) → Tries (List (List Expr))
  | [],done => return done
  | f::fs,done => do
    if let some x := known.lookup fs.length then return ← fieldsIn d n k known fs (done.map (x :: ·))
    let next ← done.flatMapM fun xs => return ((← valuesIn d n (subst xs (f.binding k).ty)).take (max 3 (few / done.length))).map (· :: xs)
    fieldsIn d n k known fs (next.take (4 * few))
end

def valuesOf (d : Yuta.Term.Env) (n : Nat) (a : Expr) : List Expr := ((valuesIn d n a).run allTries).1

/-- Whether a normal term is a value all the way down, with nothing unknown. -/
partial def isValue : Expr → Bool
  | .intro _ _ xs => xs.all isValue
  | .pack _ x y => isValue x && isValue y
  | _ => false

/-- Whether a closed proposition holds, where that can be computed. -/
partial def holds (d : Yuta.Term.Env) (n : Nat) (p : Expr) : Tries (Option Bool) := do
  match ← tried p with
  | .ok (.fam k ix) =>
    if !isEq k then return if (← valuesIn d n (.fam k ix)).isEmpty then none else some true
    match ix.reverse with
    | y::x::_ => return if x == y then some true else if isValue x && isValue y then some false else none
    | _ => return none
  | .ok (.pi _ _ a t) =>
    let isEquation := match a with | .fam k _ => isEq k | _ => false
    -- A premise that is false asks for nothing.
    if isEquation then
      match ← holds d n a with
      | some false => return some true
      | some true => match (← valuesIn d (n+1) a).head? with
        | some e => holds d n (subst [e] t)
        | none => return none
      | none => return none
    else
      for x in ← valuesIn d n a do
        if (← holds d n (subst [x] t)) == some false then return some false
      return none
  | .ok (.sigma _ _ a t) =>
    if (← holds d n a) == some false then return some false
    for x in ← valuesIn d n a do
      if (← holds d n (subst [x] t)) == some true then return some true
    return none
  | _ => return none

/-- Inputs of a law for which it is false. -/
partial def refute (w : World) (f : FnInfo) (n : Nat := 3) (width : Nat := 400) (tries : Nat := allTries) : Option (List Expr) :=
  ((do go width (← tried (expand w.defs f.ty)) f.names.length [] : Tries _).run tries).1
where
  go (width : Nat) (ty : E Expr) : Nat → List Expr → Tries (Option (List Expr))
    | 0,xs => do
      let .ok p := ty | return none
      return if (← holds w.env n p) == some false then some xs.reverse else none
    | k+1,xs => do
      let .ok (.pi _ _ a t) := ty | return none
      let vs := (← valuesIn w.env n a).take width
      for v in vs do
        if let some found ← go (max 4 (width / max 1 vs.length)) (← tried (subst [v] t)) k (v::xs) then return some found
      return none

/-- Sampling alone suffices to prune a search. Reporting a counterexample
requires checking the application and the contradiction below. -/
def refuted (w : World) (only : String → Bool := fun _ => true) (tries : Nat := allTries) : List (String × String) :=
  w.fns.filterMap fun (k,e) => match e.state with
    | .done f => if f.law && k == f.key && only k then (refute w f (tries := tries)).map fun xs =>
        (k,", ".intercalate ((f.names.zip xs).map fun (n,x) => s!"{n} = {w.print [] x}")) else none
    | _ => none

/-- A difference in a pair's type annotation alone is not an observation. -/
private partial def different : Expr → Expr → Bool
  | .intro k i xs,.intro l j ys => k == l && (i != j || (xs.zip ys).any fun (x,y) => different x y)
  | .pack _ x y,.pack _ u v => different x u || different y v
  | _,_ => false

/-- Follow a negative observation down to the equation it contradicts.
An arrow may introduce further arguments after the named parameters. -/
private partial def negative (w : World) (n : Nat) (h p : Expr) : Option (Expr × Expr) := do
  match ← (compute p).toOption with
  | q@(.fam k ix) =>
    guard (isEq k)
    let y::x::_ := ix.reverse | none
    guard (isValue x && isValue y && different x y)
    return (h,q)
  | .pi _ _ a t =>
    let depth := match a with | .fam k _ => if isEq k then n+1 else n | _ => n
    (valuesOf w.env depth a).findSome? fun x => negative w n (.app h x) (subst [x] t)
  | .sigma _ _ a _ => negative w n (.split h (lift 1 a) (.var 1)) a
  | _ => none

/-- Use the same elimination as an empty match on an impossible equation.
The fresh family and the proof are local to this check. Neither may be assumed. -/
private def impossible (w : World) (h p : Expr) : Bool := Id.run do
  let goal := Expr.fam "#empty" []
  let .ok env := w.env.family "#empty" true ⟨[],[]⟩ | return false
  let s : Scope := {mods := [], law := true, live := false}
  let .ok (.error t,w) := (constraints s 0 goal [(h,p)]).run {w with env} | return false
  let .ok d := w.env.constant "#absurd" .index goal t | return false
  return (d.kernel.emptyLaw? "#absurd").isSome

/-- A comparison uses the original law in the joint world. Only a checked
derivation of the empty type licenses printing the input. A checked application
with distinct closed normal forms still separates the specifications. -/
def counterexample (w : World) (laws : List String) : Option (Option (String × String)) := do
  let mut separated := false
  for (k,e) in w.fns do
    let .done f := e.state | continue
    unless k == f.key && f.law && laws.contains k do continue
    -- A filler can wrap a visible value in one hidden state constructor.
    -- Keep the shallow witness when possible, then allow that extra layer.
    let some (depth,xs) := [3,4].findSome? fun n => (refute w f n).map (n,·) | continue
    let h := apps (.global k) xs
    let mut p := expand w.defs f.ty
    for x in xs do
      let .ok (.pi _ _ _ t) := compute p | failure
      p := subst [x] t
    -- An index-only proof need not be an executable argument.
    unless (w.env.constant "#application" .index p h).isOk do continue
    let some (term,eq) := negative w depth h p | continue
    unless term == h || (w.env.constant "#equation" .index eq term).isOk do continue
    if impossible w term eq then
      let input := ", ".intercalate ((f.names.zip xs).map fun (n,x) => s!"{n} = {w.print [] x}")
      return some (k,input)
    separated := true
  guard separated
  return none

end Surface
