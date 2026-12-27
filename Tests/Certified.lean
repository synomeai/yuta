import Yuta.Surface.Certify
import Tests.SourceSearch

/-! **The premises of `Program.right` can be met.** `certify` is run on programs
that `yuta` builds. What it returns is a proof of all the premises, so each
`#guard` here is a program for which the theorem says something. A program with
Specs is read twice: as its parts, each read once with its holes unknown, and as
the linked world (`Way`). -/
namespace Tests.Certified
open Surface UK2 UK3 Reread

/-- How the program is read. -/
inductive Way | parts | whole
structure Loaded where
  all : List Module
  /-- The linked kernel. -/
  kernel : Kernel
  placed : List Placing
  srcs : List Module
def loadAll (all : List Module) (way : Way) : Err Loaded := do
  let (w,placed) ← match way with
    | .parts => placedParts all
    | .whole => (build all).map fun b => (b.world,wholeOf all b.world)
  -- The theorem is about the program written in full (`Yuta/Surface/Written.lean`).
  let full ← w.written all
  let placed ← placed.mapM fun p => return {p with mods := ← w.written p.mods all}
  return ⟨full,w.env.kernel,placed,Placing.sources full placed⟩
def load (text : String) (way : Way := .parts) : Option Loaded := (do loadAll (← parse "program" text) way).toOption
def Loaded.pieces (x : Loaded) : List Piece := x.placed.map (·.piece)
def Loaded.certified? (x : Loaded) : Option (Shown (Certified x.kernel.fams.sig x.srcs x.pieces)) := certify x.kernel x.placed x.srcs
def holds (text : String) (way : Way := .parts) : Option Bool := (load text way).map fun x => x.certified?.isSome
def value (text : String) (m f : String) (way : Way := .parts) : Option Meaning.Val := do
  let x ← load text way
  let ⟨h⟩ ← x.certified?
  (answer? h 60 m f).map (·.val)
/-- Whether the entry of `f` in the linked kernel is the term of the theorem. -/
def linked (text : String) (m f : String) : Option Bool := do
  let x ← load text
  let ⟨(p,i),_⟩ ← meant? x.pieces m f
  return (entry? x.kernel p i).isSome

/-- Data, data with a type argument, functions that call each other and a law
about them. `two` and `lengths` have no parameters, so they have values. -/
def small : String := "Library M { data N { Z; S(N); } data List[T] { Nil; Cons(T, List[T]); }
  fn add(reuse a: N, reuse b: N): N { match a { Z => b; S(k) => S(add(k, b)); } }
  fn length(l: List[N]): N { match l { Nil => Z; Cons(x, r) => add(S(Z), length(r)); } }
  fn two(): N { add(S(Z), S(Z)) }
  fn lengths(): N { match two() { Z => Z; S(k) => length(Cons(k, Cons(two(), Nil))); } }
  law zero(a: N): add(a, Z) == a { match a { Z => refl; S(k) => { rewrite zero(k); refl } } } }"

def isTwo : Meaning.Val → Bool | .con "S" [.con "S" [.con "Z" []]] => true | _ => false

#guard holds small == some true
/-! The values of the source, each with a proof that the kernel's term stands for it. -/
#guard (value small "M" "two").map isTwo == some true
#guard (value small "M" "lengths").map isTwo == some true
/-! `Reread.compared` for one function, whose body splits a value. -/
#guard ((load small).bind fun x => x.certified?.map fun ⟨h⟩ => (compared? h "M" "lengths").isSome) == some true

/-! `Program.total`: the functions that have a value at all arguments, by a proof.
In `applied?` the arguments are there too, so no premise is left open. -/
def totals (text : String) (fs : List (String × String)) : Option (List (Option Nat)) := do
  let x ← load text
  let ⟨h⟩ ← x.certified?
  return fs.map fun (m,f) => (total? h m f).map (·.val.2.2)
#guard (totals small (["add","length","two","lengths","zero"].map ("M",·))) ==
  some [some 2,some 1,some 0,some 0,some 1]
#guard ((load small).bind fun x => x.certified?.map fun ⟨h⟩ => (applied? h "M" "add" ["two","lengths"]).isSome) == some true
#guard ((load small).bind fun x => x.certified?.map fun ⟨h⟩ => (applied? h "M" "add" ["two"]).isSome) == some false

/-- Both calls are needed. The inner one keeps the first parameter by name.
Check the actual plan entry and supply closed arguments to the theorem. -/
def lex : String := "Library M { data N { Z; S(N); }
  fn ack(m: N, n: N): N { match m { Z => S(n); S(j) => match n {
    Z => ack(j, S(Z)); S(k) => ack(j, ack(m, k)); }; } }
  fn one(): N { S(Z) } }"
#guard totals lex [("M","ack")] == some [some 2]
#guard ((load lex).bind fun x => x.certified?.map fun ⟨h⟩ =>
  (applied? h "M" "ack" ["one","one"]).isSome) == some true
/-- Both nested projections are read, including the dependent result. -/
def nested : String := "Library M { data N { Z; S(N); }
  data V(n: N) { E: V(Z); C(index n: N, N, V(n)): V(S(n)); }
  fn second(index n: N, v: V(S(S(n)))): N { match v { C(m,x,C(k,y,r)) => y; } }
  fn rest(index n: N, v: V(S(S(n)))): V(n) { match v { C(m,x,C(k,y,r)) => r; } }
  fn zero(): N { Z }
  fn pair(): V(S(S(Z))) { C(S(Z), Z, C(Z, S(S(Z)), E)) }
  fn answer(): N { second(Z, pair()) } }"
#guard holds nested == some true
#guard (value nested "M" "answer").map isTwo == some true
#guard totals nested [("M","second"),("M","rest")] == some [some 2,some 2]
#guard ((load nested).bind fun x => x.certified?.map fun ⟨h⟩ =>
  ["second","rest"].all fun f => (applied? h "M" f ["zero","pair"]).isSome) == some true

#print axioms Program.right
#print axioms Program.halts
#print axioms Program.total

/-- What is not structural is outside of the plan, also where `yuta` accepts it:
a function that is a parameter is called, and an argument is put together again. -/
def outside : String := "Library M { data N { Z; S(N); }
  fn at(f: (n: N) -> N, n: N): N { f(n) }
  fn half(reuse n: N): N { match n { Z => Z; S(k) => match k { Z => Z; S(j) => S(half(j)); } } }
  fn again(reuse n: N): N { match n { Z => Z; S(k) => match k { Z => Z; S(j) => again(S(j)); } } }
  fn after(n: N): N { again(half(n)) } }"
#guard (totals outside (["at","half","again","after"].map ("M",·))).map (·.map (·.isSome)) == some [false,true,false,false]

/-- An anonymous function checked at the domain of its use is covered too. -/
def anonymous (more : String) : String := "Library M { data N { Z; S(N); }
  fn at(f: (n: N) -> N, n: N): N { f(n) }
  fn use_(n: N): N { at(fn(x) { x }, n) } " ++ more ++ " }"
def waiting : String := anonymous ""
#guard (load waiting).isSome
#guard holds waiting == some true
#guard ((value (anonymous "fn result(): N { use_(S(S(Z))) }") "M" "result").map isTwo) == some true

/-- A law with `inject` is not read. The theorem has no value for what takes one
from it (`took`), and still speaks of the rest (`one`). -/
def injected : String := "Library M { data N { Z; S(N); }
  law some(index a: N, index b: N, e: S(a) == S(b), n: N): (m: N, a == b) { (n, inject(e)) }
  fn took(): N { let (m, e) = some(Z, Z, refl, Z); m } fn one(): N { S(Z) } }"
#guard holds injected == some true
#guard ((value injected "M" "took").isSome,(value injected "M" "one").isSome) == (false,true)

/-! ### Parts -/

/-- A Spec with an unknown type, a Library that uses it at a type with a
parameter, and what fills it: `fields` are those of the type `H`. -/
def filledBy (fields impl : String) : String := "Spec Q { data N { Z; S(N); } data H; fn mk(n: N): H; fn get(h: H): N; law ok(n: N): get(mk(n)) == n; }
  Library U { use Q; data P[A] { P0; P1(A, P[A]); } fn len[X](p: P[X]): N { match p { P0 => Z; P1(a, r) => S(len(r)); } }
    fn via(n: N): N { get(mk(n)) } fn two(): N { len(P1(mk(Z), P1(mk(S(Z)), P0))) } law t(n: N): via(n) == n { ok(n) } }
  Impl I : Q { use U; data H { K(" ++ fields ++ "); } " ++ impl ++ " }
  Proof W : Q for I { use U; law ok(n) { refl } }
  Library C { use U; use Q; fn main(): N { via(two()) } }"
def byNumber : String := filledBy "N" "fn mk(n) { K(n) } fn get(h) { match h { K(n) => n; } }"
/-- The type that fills `H` has a field of the Library's type `P`, at another type. -/
def byLibrary : String := filledBy "N, P[N]" "fn mk(n) { K(n, P1(n, P0)) } fn get(h) { match h { K(n, p) => n; } } fn inner(h: H): N { match h { K(n, p) => len(p); } }"
/-- `H` and `P[H]` refer to each other. In `I` they are one family of the
kernel, and in the Library, which does not know `H`, `P[H]` is `P` at an unknown
type. `fits` is false, and what `I` uses of the Library is made again in `I`. -/
def byItself : String := filledBy "N, P[H]" "fn mk(n) { K(n, P1(K(n, P0), P0)) } fn get(h) { match h { K(n, p) => n; } } fn inner(h: H): N { match h { K(n, p) => len(p); } }"

/-! The Library is read once, with `H` unknown, and the theorem holds for each of the three. -/
#guard [byNumber,byLibrary,byItself].map holds == [some true,some true,some true]
#guard [byNumber,byLibrary,byItself].map (fun t => (load t).map (·.placed.map (·.holes.length))) == [some [0,4],some [0,4],some [0,4]]
#guard [byNumber,byLibrary,byItself].map (fun t => (value t "C" "main").map isTwo) == [some true,some true,some true]
#guard [byNumber,byLibrary,byItself].map (fun t => linked t "C" "main") == [some true,some true,some true]
#guard [byNumber,byLibrary,byItself].map (fun t => totals t [("U","two"),("C","main"),("I","mk")]) == List.replicate 3 (some [some 0,some 0,some 1])
/-! Two families of the kernel stand for `P[H]` in the linked world of the last
one, so its linked world as a whole does not meet the premises. `yuta` accepts
the program, because it reads each part in its own world (`Reread.everything`). -/
#guard [byNumber,byLibrary,byItself].map (holds · .whole) == [some true,some true,some false]

/-- A field whose type is an unknown type at an earlier field. The kernel's
family takes `D` as an argument, so there the field has the type `(λ s. D s) s`:
types are compared by computation. -/
def dependent : String := "Spec Q { data N { Z; S(N); } data H; data D(s: H); fn mk(n: N): H; fn mark(s: H): D(s); fn read(s: H, d: D(s)): N; }
  Impl I : Q { data H { K(N); } data D(s: H) { D(s: H, N): D(s); } fn mk(n) { K(n) } fn mark(s) { match s { K(n) => D(K(n), S(n)); } } fn read(s, d) { match d { D(t, n) => n; } } }
  Library M { use Q; data Box { Box(s: H, d: D(s)); } fn open(b: Box): N { match b { Box(s, d) => read(s, d); } }
    fn main(): N { open(Box(mk(S(Z)), mark(mk(S(Z))))) } }"
#guard [holds dependent,holds dependent .whole] == [some true,some true]
#guard (value dependent "M" "main").map isTwo == some true
#guard linked dependent "M" "main" == some true

/-- What fills a hole must have its type. Here the entry of `get` is given for `mk`. -/
def crossed : Option Bool := do
  let x ← load byNumber
  let swap := fun k => if k == "I.mk" then "I.get" else if k == "I.get" then "I.mk" else k
  let placed := x.placed.map fun p => {p with
    values := p.values.map swap
    fill := {p.fill with globs := p.fill.globs.fold (fun m k t => m.insert (if k == "Q.mk" then "Q.get" else if k == "Q.get" then "Q.mk" else k) t) {}}}
  return (certify x.kernel placed x.srcs).isSome
#guard crossed == some false

/-- The examples, without those that have a `fn(...)`. -/
def examples : List (List String) := [["Words"],["Laws"],["Count"],["Large"],["Deep"],["Indexed"],
  ["Pairs"],["Guarded"],["Desk"],["Compiler"],["Box/Spec","Box/Twice","Box/Client"],["Frame/Spec","Frame/Direct"],
  ["Queue/Spec","Queue/Chain","Queue/Client"],["Machine/Spec","Machine/Counter"],["Policy/Spec","Policy/Recent"],
  ["Lending/Shelf"],["Sort/Spec","Sort/Direct"]]
/-- The functions and laws with a body, and whether that body is `refl`. -/
def bodies (all : List Module) : List (String × Bool × Bool) := all.flatMap fun m => m.items.filterMap fun
  | .fn d => d.body.map fun b => (m.name ++ "." ++ d.name,d.law,isRefl b)
  | _ => none
/-! The theorem reads the sources that `sources` gives. There a law that the
reader does not compare has the body `refl` or none, so of such a law it says
only that the kernel has a proof of the statement, not that the proof is the one
that was written. The numbers say how many laws that is. -/
#eval show IO Unit from do
  let mut fns := 0
  let mut lost : List String := []
  let mut laws := 0
  let mut kept : List String := []
  let mut open_ : List String := []
  let mut split := 0
  for ps in examples do
    let all := (← ps.mapM fun p => do IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/{p}.yuta"))).flatten
    let x ← IO.ofExcept (loadAll all .parts)
    unless x.certified?.isSome do throw (.userError s!"{ps}: a premise does not hold")
    if x.placed.length > 1 then
      split := split + 1
      unless (← IO.ofExcept (loadAll all .whole)).certified?.isSome do throw (.userError s!"{ps}: a premise does not hold for the linked world")
    let src := x.srcs
    let old := bodies all
    let new := bodies src
    fns := fns + (old.filter (!·.2.1)).length
    laws := laws + (old.filter (·.2.1)).length
    lost := lost ++ ((old.filter fun d => !d.2.1 && !new.any (·.1 == d.1)).map (·.1))
    let plan := Structural.findPlan src
    unless Structural.structured src plan do throw (.userError s!"{ps}: the plan is not structured")
    open_ := open_ ++ src.flatMap fun m => m.items.filterMap fun
      | .fn d => if d.body.isSome && (plan m.name d.name).isNone then some (m.name ++ "." ++ d.name) else none
      | _ => none
    kept := kept ++ ((new.filter fun d => d.2.1 && !d.2.2).map (·.1))
  unless lost.isEmpty do throw (.userError s!"functions that the theorem does not read: {lost}")
  IO.println s!"{examples.length} programs, {split} of them put together from several parts, {fns} functions, all read; {laws} laws, {kept.length} read as written: {kept}; values not shown for {open_}"

/-- `n` random programs with holes and type parameters (`Tests.SourceSearch`),
each read as its parts. Without a `fn(...)` in the text the premises have to hold. -/
def random (n : Nat) : IO Unit := do
  let mut met := 0
  let mut local_ := 0
  for i in List.range n do
    let src := (SourceSearch.trial i true).1
    let some good := holds src | continue
    if good then met := met + 1 else
      unless (src.splitOn "fn(").length > 1 do throw (.userError s!"random program {i}: a premise does not hold\n{src}")
      local_ := local_ + 1
  IO.println s!"{n} random programs: the premises hold for {met}, and {local_} have a fn(...)"
#eval random 8
end Tests.Certified
