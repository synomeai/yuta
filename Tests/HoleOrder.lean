import Surface.Reread

/-! Order independence of filling holes, on the real front end. Every partial
filling of every case is checked. Then three questions are answered apart:
does the final verdict depend on the order (it cannot, the text is the same),
does some order stop halfway, and do two fillings accepted separately from one
state stay accepted together. -/
open Surface UK2

structure Case where
  name : String
  text : String
  holes : List (String × List String)

inductive Verdict where
  | no (why : String)
  | open_ (holes : List Hole)
  | done
  deriving Inhabited

def Verdict.ok : Verdict → Bool | .no _ => false | _ => true
def Verdict.waits : Verdict → Bool
  | .open_ hs => hs.any fun h => (h.kind matches .waiting _)
  | _ => false
/-- What the state says about who uses each single-use value. -/
def Verdict.shares : Verdict → List (String × List (Option String × String))
  | .open_ hs => hs.filterMap fun h => match h.kind with
    | .wanted => some (short h.key,h.budget.map fun (i,t) => (h.names[i]?,t))
    | _ => none
  | _ => []

abbrev Fill := List (Option Nat)

def Case.source (c : Case) (f : Fill) : String :=
  (c.holes.zip f).foldl (fun s ((h,xs),k) => match k.bind (xs[·]?) with
    | some x => s.replace ("?"++h) x
    | none => s) c.text

def judge (src : String) : Verdict :=
  let run : Err Verdict := do
    let ms ← parse "case" src
    let b ← build ms
    unless b.owed.isEmpty do return .open_ b.owed
    if b.world.holes.any (fun h => !(h.kind matches .assumed)) then return .open_ b.world.holes
    Reread.everything ms b
    return .done
  match run with | .ok v => v | .error e => .no e

def fills : List (String × List String) → List Fill
  | [] => [[]]
  | (_,xs)::r => (fills r).flatMap fun f => (none::(List.range xs.length).map some).map (·::f)

def splice (f : Fill) (i : Nat) (k : Option Nat) : Fill := f.set i k

/-- A filling is quiet when nothing waits afterwards and the holes that remain
keep their single-use values. -/
def quiet (before after : Verdict) (h : String) : Bool :=
  !after.waits && (before.shares.filter (·.1 != "?"++h)).all fun (k,b) =>
    match after with
    | .done => true
    | _ => after.shares.any fun (k',b') => k == k' && b == b'

def Case.run (c : Case) (loud : Bool) : IO (List Nat) := do
  let all := fills c.holes
  let table := all.map fun f => (f,judge (c.source f))
  let look := fun f => ((table.find? (·.1 == f)).map (·.2)).getD (.no "missing")
  let say := fun (f : Fill) => ", ".intercalate ((c.holes.zip f).map fun ((h,xs),k) => s!"{h}={(k.bind (xs[·]?)).getD "?"}")
  let n := c.holes.length
  let one := fun (s : String) => ((s.splitOn "\n").map (·.trimAscii.toString) |> " / ".intercalate).take 150
  let mut stops := 0
  let mut joins := 0
  let mut clash := 0
  let mut quietJoins := 0
  let mut quietClash := 0
  let mut loudGood := 0
  IO.println s!"== {c.name}: {all.length} states, start {(look (List.replicate n none)).ok}"
  for (f,v) in table do
    -- One step below a complete accepted filling, or any accepted state.
    if v.ok then
      for i in List.range n do
        if (f[i]?.getD none).isSome then
          let g := splice f i none
          if let .no why := look g then
            stops := stops+1
            if loud then IO.println s!"  stop   [{say f}] is accepted, [{say g}] is not: {one why}"
      for i in List.range n do for j in List.range n do
        if i < j && f[i]? == some none && f[j]? == some none then
          for a in List.range (c.holes[i]!.2.length) do for b in List.range (c.holes[j]!.2.length) do
            let l := splice f i (some a)
            let r := splice f j (some b)
            if (look l).ok && (look r).ok then
              joins := joins+1
              let q := quiet v (look l) c.holes[i]!.1 && quiet v (look r) c.holes[j]!.1
              if q then quietJoins := quietJoins+1
              match look (splice l j (some b)) with
              | .no why =>
                clash := clash+1
                if q then quietClash := quietClash+1
                if loud || q then IO.println s!"  clash{if q then " QUIET" else ""}  [{say l}] + [{say r}]: {one why}"
              | _ => if !q then loudGood := loudGood+1
  IO.println s!"  stops {stops}; joins {joins}, clash {clash}; quiet joins {quietJoins}, quiet clash {quietClash}; joined though not quiet {loudGood}"
  return [stops,joins,clash,quietJoins,quietClash,loudGood]

def prelude_ := "Library D {
  data Nat { Zero; Suc(Nat); }
  data Bit { Off; On; }
  data List[T] { Nil; Cons(T, List[T]); }
  type Cell { Cell(Nat); }
  type Two { Two(Cell, Cell); }
  type Three { Three(Cell, Cell, Cell); }
  type Cells { None; More(Cell, Cells); }
  type Pile { Pile(Cells, Cells); }
  fn id(c: Cell): Cell { c }
"
def lib (s : String) := prelude_ ++ s ++ "\n}"

def cases : List Case := [
  ⟨"independent functions",lib "fn f(a: Nat): Nat { ?x }\n fn g(a: Nat): Nat { ?y }",
    [("x",["a","Suc(a)","Cell(a)"]),("y",["a","Zero"])]⟩,
  ⟨"shared single-use values",lib "fn both(a: Cell, b: Cell): Two { Two(?x, ?y) }",
    [("x",["a","b","id(a)"]),("y",["a","b"])]⟩,
  ⟨"three takers",lib "fn all(a: Cell, b: Cell, c: Cell): Three { Three(?x, ?y, ?z) }",
    [("x",["a","b"]),("y",["b","c"]),("z",["c","a"])]⟩,
  ⟨"pairs fit but three do not",lib "type Heap { Heap(Cells, Cells, Cells); }\n fn all(a: Cell, b: Cell, c: Cell): Heap { Heap(?x, ?y, ?z) }",
    [("x",["More(a, None)"]),("y",["More(b, None)"]),("z",["None"])]⟩,
  ⟨"single-use value divided beforehand",lib "fn both(a: Cell, b: Cell): Two { Two(left(a), right(b)) }\n fn left(a: Cell): Cell { ?x }\n fn right(b: Cell): Cell { ?y }",
    [("x",["a","id(a)","{ match a { Cell(n) => Cell(Suc(n)); } }"]),("y",["b","id(b)"])]⟩,
  ⟨"branches use the same value",lib "fn pick(x: Bit, a: Cell): Cell { match x { Off => ?x; On => ?y; } }",
    [("x",["a","id(a)","Cell(Zero)"]),("y",["a","Cell(Zero)"])]⟩,
  ⟨"reusable function captures",lib "fn many(a: Cell, n: Nat): (Cell, Nat -> Nat) { (?x, fn(m) { ?y }) }",
    [("x",["a","Cell(n)"]),("y",["m","n","{ match a { Cell(k) => k; } }"])]⟩,
  ⟨"unknown step under a finished law",lib "fn add(a: Nat, b: Nat): Nat { match a { Zero => b; Suc(k) => ?x; } }\n law zero(a: Nat): add(a, Zero) == a { match a { Zero => refl; Suc(k) => ?y; } }",
    [("x",["Suc(add(k, b))","Suc(b)","b","add(k, Suc(b))"]),("y",["{ rewrite zero(k); refl }","refl"])]⟩,
  ⟨"equation between two holes",lib "fn p: Nat { ?x }\n fn q: Nat { ?y }\n law same: p == q { refl }",
    [("x",["Zero","Suc(Zero)"]),("y",["Zero","Suc(Zero)"])]⟩,
  ⟨"value and evidence",lib "law some(a: Nat): (b: Nat, b == Suc(a)) { (?x, ?y) }",
    [("x",["Suc(a)","a","Zero"]),("y",["refl"])]⟩,
  ⟨"calls in a circle",lib "fn f(a: Nat): Nat { ?x }\n fn g(a: Nat): Nat { ?y }",
    [("x",["g(a)","a"]),("y",["f(a)","a"])]⟩,
  ⟨"calls in a circle on parts",lib "fn f(a: Nat): Nat { match a { Zero => Zero; Suc(k) => ?x; } }\n fn g(a: Nat): Nat { match a { Zero => Zero; Suc(k) => ?y; } }",
    [("x",["g(k)","g(Suc(k))","g(a)","k"]),("y",["f(k)","f(Suc(k))","k"])]⟩,
  ⟨"recursion over a resource",lib "fn split(s: Cells): Pile { match s { None => Pile(None, None); More(c, r) => { match split(r) { Pile(x, y) => Pile(?x, ?y); } }; } }",
    [("x",["More(c, y)","y","x"]),("y",["x","More(c, x)"])]⟩,
  ⟨"recursive result and part",lib "fn walk(s: Cells): Pile { match s { None => Pile(None, None); More(c, r) => Pile(?x, ?y); } }\n fn keep(s: Cells): Cells { match s { None => None; More(c, r) => More(?z, keep(r)); } }",
    [("x",["More(c, r)","r"]),("y",["None","r"]),("z",["c","id(c)"])]⟩,
  ⟨"descent of one argument",lib "fn f(a: Nat, b: Nat): Nat { match a { Zero => ?z; Suc(k) => { match b { Zero => ?x; Suc(l) => ?y; } }; } }",
    [("x",["f(k, a)","f(a, k)"]),("y",["f(k, l)","f(a, l)","f(k, b)"]),("z",["b"])]⟩,
  ⟨"type argument from another hole",lib "fn fst[T](x: T, n: Nat): (T, Nat) { (x, n) }\n fn n(b: Bit): (Bit, Nat) { fst(?x, ?y) }\n fn m: Nat { match fst(?z, Zero) { (p, q) => q; } }",
    [("x",["b","Zero"]),("y",["Zero"]),("z",["Off"])]⟩,
  ⟨"too many divisions",lib "fn four(a: Cell, b: Cell, c: Cell, d: Cell): (Two, Two) { (Two(?x, ?y), Two(?z, d)) }",
    [("x",["a","b"]),("y",["b","c"]),("z",["c","a"])]⟩,
  ⟨"new holes in a filler",lib "fn both(a: Cell, b: Cell, c: Cell): (Two, Cell) { (?x, ?y) }",
    [("x",["Two(?u, ?v)","Two(a, ?v)","Two(a, b)"]),("y",["c","a"])]⟩,
  ⟨"erased mention",lib "law about(once a: Cell, once b: Cell): Two(a, b) == Two(a, b) { ?x }\n fn use_(a: Cell): Cell { ?y }",
    [("x",["refl"]),("y",["a"])]⟩,
  ⟨"mode of an argument",lib "fn see(index c: Cell, n: Nat): Nat { n }\n fn f(a: Cell, n: Nat): (Cell, Nat) { (?x, see(?y, n)) }",
    [("x",["a","Cell(n)"]),("y",["a","Cell(n)"])]⟩,
  ⟨"law of a filled function",lib "fn f(a: Nat): Nat { ?x }\n law l(a: Nat): f(a) == Suc(a) { ?y }\n law m(a: Nat): f(a) == f(a) { ?z }",
    [("x",["Suc(a)","a"]),("y",["refl"]),("z",["refl"])]⟩,
  ⟨"filler splits on an unknown result",lib "fn f(a: Nat): Bit { ?x }\n law l(a: Nat): (f(a) == On) -> f(a) == On { fn(h) { ?y } }",
    [("x",["On","Off"]),("y",["h","refl","{ rewrite h; refl }"])]⟩]

/-- The text of a filler can fail after a merge although the term it stood for
is still accepted. `rewrite h` looks for `f(a)`, which has been computed away. -/
def textAgainstTerm : Err (Bool × Bool) := do
  let some c := cases.find? (·.name == "filler splits on an unknown result") | throw "case"
  let text := (judge (c.source [some 0,some 2])).ok
  let ms ← parse "case" (c.source [none,some 2])
  let w := (← build ms).world
  let some h := w.holes.find? (short ·.key == "?x") | throw "hole"
  -- The other filler, `On` under the variables of its own hole.
  let some bit := w.insts.find? (short ·.ref.key == "Bit") | throw "Bit"
  let on := bit.ctors.lookup "On"
  let filler := lams h.ctx.reverse (.intro bit.family (on.getD 9) [])
  let go := rename [] [(h.key,filler)]
  let mut env := {w.env with globals := []}
  for e in w.env.globals.reverse do
    if e.name == h.key then
      discard <| env.extend {e with source := .definition filler}
    else
      let source := match e.source with | .definition t => .definition (go t) | s => s
      env ← env.extend ⟨e.name,⟨e.binding.mode,go e.binding.ty⟩,source⟩
  env.audit
  return (text,true)

def main (args : List String) : IO Unit := do
  let mut sum := [0,0,0,0,0,0]
  for c in cases do
    if args.length > 1 && c.name != args[1]! then continue
    let r ← c.run (args[0]? == some "loud")
    sum := (sum.zip r).map fun (a,b) => a+b
  IO.println s!"total: stops {sum[0]!}, joins {sum[1]!}, clash {sum[2]!}, quiet joins {sum[3]!}, quiet clash {sum[4]!}, joined though not quiet {sum[5]!}"
  IO.println s!"filler with rewrite, merged as (text, term): {repr textAgainstTerm}"
