import Yuta.Surface.Print

/-! **What is written out is read back as the same program**: `parse` after
`Module.text` gives the modules that were written, apart from where things
stand. This holds for every tree that the parser can give (`Module.plain` below
makes them at random, and the examples are the others). -/
namespace Tests.RoundTrip
open Surface
open YutaUsage (Mode)

def same (ms ns : List Module) : Bool := ms.length == ns.length && (ms.zip ns).all fun (m,n) => m.same n

/-- What is wrong with the text of `ms`, if anything is. -/
def wrong (ms : List Module) : Option String :=
  let text := "\n".intercalate (ms.map Module.text)
  match reparse "text" text with
  | .error e => some s!"{e}\n{text}"
  | .ok ns => if same ms ns then none else some s!"read as\n{"\n".intercalate (ns.map Module.text)}\nfor\n{text}"

/-! Trees at random. They keep to what the parser gives: a variable starts with
a small letter, a pair ends in a part without a name, only a name can be
applied, no list between parentheses is empty, and names that stand together are different. -/

abbrev G := StateM StdGen
def pick (n : Nat) : G Nat := modifyGet fun g => let (k,g) := randNat g 0 (n-1); (k,g)
instance : Inhabited Mode := ⟨.index⟩
def one [Inhabited α] (xs : List α) : G α := return xs[← pick xs.length]!
def few (n : Nat) (x : G α) : G (List α) := do (List.range (← pick (n+1))).mapM fun _ => x
def some_ (n : Nat) (x : G α) : G (List α) := do (List.range ((← pick n)+1)).mapM fun _ => x
def maybe (x : G α) : G (Option α) := do if (← pick 2) == 0 then return none else some <$> x

def smalls := ["x","y","f","L.g","refl"]
def bigs := ["A","S","Pair","L.T","0","7","L.0","L.250"]
def own := ["a","b","c'","d1","e_","h"]
def usage : G (Option Mode) := do if (← pick 3) == 0 then return some (← one usages).2 else return none

/-- Different names, some left out. -/
def binders (n : Nat) : G (List String) := do
  let k ← pick (n+1)
  let from_ ← pick own.length
  (List.range k).mapM fun i => do if (← pick 4) == 0 then return "" else return own[(from_+i)%own.length]!

partial def pattern (names : List String) (n : Nat) : G (Pat × List String) := do
  match ← pick (if n == 0 then 3 else 5) with
  | 0 => return (.wild {},names)
  | 1 => match names with | x::xs => return (.var {} x,xs) | [] => return (.wild {},[])
  | 2 => return (.ctor {} (← one ("refl" :: bigs)) [],names)
  | 3 =>
    let mut names := names
    let mut ps := []
    for _ in [0:(← pick 3)+1] do
      let (p,xs) ← pattern names (n-1)
      names := xs; ps := ps ++ [p]
    return (.ctor {} (← one bigs) ps,names)
  | _ =>
    let (a,xs) ← pattern names (n-1)
    let (b,xs) ← pattern xs (n-1)
    return (.tuple {} a b,xs)

/-- A function has a parameter. -/
def filled (ps : G (List Param)) : G (List Param) := do
  match ← ps with
  | [] => return [.mk {} none "" (some (.name {} "A" []))]
  | ps => return ps

mutual
partial def tree (n : Nat) : G Syn := do
  if n == 0 then match ← pick 5 with
    | 0 => return .hole {} (← one ["","x","a","c'"])
    | 1 | 2 => return .name {} (← one smalls) []
    | _ => return .name {} (← one bigs) []
  else
  let sub := tree (n-1)
  match ← pick 12 with
  | 0 => return .name {} (← one (smalls ++ bigs)) (← few 2 sub)
  | 1 | 2 =>
    let f : Syn := .call {} (.name {} (← one (smalls ++ bigs)) (← few 1 sub)) (← some_ 3 sub)
    if (← pick 4) == 0 then return .call {} f (← some_ 2 sub) else return f
  | 3 | 4 => return .same {} (← sub) (← sub)
  | 5 | 6 => return .arrow {} ((← pick 2) == 0) (← filled (types 3 (n-1))) (← sub)
  | 7 => return .tuple {} (.mk {} (← usage) (← one ("" :: "" :: own)) (some (← sub))) (← sub)
  | 8 => return .lam {} (← filled (params (n-1))) (← sub)
  | 9 =>
    let arms ← few 3 do
      let (p,_) ← pattern (own.drop 1) 2
      return (p,← sub)
    return .cases {} (← sub) (← one ["","a"]) arms
  | 10 =>
    let p := (← pattern own 2).1
    -- Only one name, or none, can say how it is used.
    let u ← if p matches .var .. | .wild _ then usage else pure none
    return .bind {} u p (← maybe sub) (← sub) (← sub)
  | _ => return .rewrite {} ((← pick 2) == 0) (← sub) (← sub)

/-- Parameters that all have a type. -/
partial def types (most n : Nat) : G (List Param) := do
  (← binders most).mapM fun x => return .mk {} (← usage) x (some (← tree n))

/-- Parameters in front of a body, where the type may be missing. -/
partial def params (n : Nat) : G (List Param) := do
  (← binders 3).mapM fun x => return .mk {} (← usage) x (← maybe (tree n))
end

def item (n : Nat) : G Item := do
  let ts ← one [[],["T"],["T","U"]]
  match ← pick 5 with
  | 0 => return .use {} (← one ["L","M"])
  | 1 | 2 =>
    let ctors ← maybe (few 3 do
      let c ← one ["A","S","0","7"]
      let adds ← maybe (pick 9)
      return ({pos := {}, name := c, fields := ← types 3 n, result := ← maybe (tree n), adds := if isNumeral c then none else adds} : Ctor))
    return .data {pos := {}, name := ← one ["A","Pair"], info := (← pick 2) == 0, tparams := ts, indices := (← params n).map fun (.mk p _ x t) => .mk p none x t, ctors := ctors}
  | _ =>
    let (out,body) := (← maybe (tree n),← maybe (tree n))
    return .fn {pos := {}, name := ← one ["f","g'"], law := (← pick 2) == 0, tparams := ts, params := ← params n, out, body}

def module (n : Nat) : G Module := do
  let role ← one [Role.spec,.library,.impl,.proof]
  let filled ← one ["S","S@2"]
  let for_ ← maybe (one ["I","J"])
  let of := if role == .impl || role == .proof then some filled else none
  let via := if role == .proof then for_ else none
  let adoption ← if role == .spec then
      one [none, some (⟨{},"I",none⟩ : Adoption), some ⟨{},"I@2",some "P"⟩, some ⟨{},"I",some "?order"⟩]
    else pure none
  return {pos := {}, role, name := ← one ["M","N@2"], of, via, items := ← few 3 (item n), adoption}

end Tests.RoundTrip

open Tests.RoundTrip Surface in
/-- `round-trip N FILE ...`: N programs at random, and the programs in the files. -/
def main (args : List String) : IO UInt32 := do
  let count := (args.head?.bind (·.toNat?)).getD 1000
  let mut gen := mkStdGen 1
  let mut size := 0
  for i in [0:count] do
    let (m,g) := (module (i%4)).run gen
    gen := g
    size := size + m.text.length
    if let some e := wrong [m] then IO.eprintln s!"program {i}: {e}"; return 1
  for file in args.drop 1 do
    let ms ← IO.ofExcept (parse file (← IO.FS.readFile file))
    if let some e := wrong ms then IO.eprintln s!"{file}: {e}"; return 1
  IO.println s!"{count} programs at random ({size} characters) and {args.length-1} files are read back as they were"
  return 0
