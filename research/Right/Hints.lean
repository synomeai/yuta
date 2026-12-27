import Tests.SourceMeaning
import Yuta.Surface.Search

open Surface UK2

namespace HintTests

def pre := "Library M {
  data N { Z; S; }
  data At(index f: N -> N -> N) { Here(index g: N -> N -> N, N): At(g); }
  fn ident(x: N): N { x }
  fn generic(x: N -> N): N -> N -> N {
    fn(y,w) { match x(y) { Z => Z; S => S; } }
  }
  fn special(): N -> N -> N {
    fn(y) { match y { Z => fn(w) { Z }; S => fn(w) { S }; } }
  }
  fn left(): At(generic(ident)) { Here(generic(ident), Z) }
  fn right(): At(special()) { Here(special(), S) }
"


def program (b : String) : String := "Library M {
  data N { Z; S; }
  fn test(): N -> N -> N { " ++ b ++ " }
  fn observe(): N { test()(Z)(S) }
}"

def src := program "fn(x) {
    match x {
      Z => fn(y) { match y { Z => Z; S => S; } };
      S => fn(y) { Z };
    }
  }"

def alt := program "fn(x) { fn(y) { Z } }"


def parsed (source : String) := IO.ofExcept (parse "test" source)

def check (name : String) (ms : List Module) (b : Built) (expected : Bool) : IO Unit := do
  let old := Reread.everything ms b (hints := false)
  let r := Reread.everything ms b (hints := true)
  if old.isOk != r.isOk then IO.println s!"difference {name} {old.isOk} -> {r.isOk}"
  let msg := match r with | .ok _ => "ok" | .error e => e
  IO.println s!"{name}: {msg}"
  unless r.isOk == expected do throw (IO.userError name)

def change (b : Built) (key : String) (f : LambdaHint → LambdaHint) : Built :=
  {b with world := {b.world with hints := b.world.hints.map fun h =>
    if h.owner == "M." ++ key then f h else h}}

def own (s : String) : IO (List Module × Built) := do
  let ms ← parsed s
  let b ← IO.ofExcept (build ms)
  check "own" ms b true
  return (ms,b)

def swap (name s t : String) (different := true) : IO Unit := do
  let (ms,b) ← own s
  let (_,k) ← own t
  let v := (Meaning.evalAt ms 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
  let r ← IO.ofExcept (Surface.run k.world "M.observe" [])
  IO.println s!"{name} source={v}, kernel={r}"
  unless (v != some r) == different do throw (IO.userError "values")
  check (name ++ " swap") ms k (!different)
  check (name ++ " swap with source hints") ms {k with world := {k.world with hints := b.world.hints}} (!different)

def basic := "Library M {
  data N { Z; S; }
  data E {}
  fn dead(): E -> N { fn(x) { match x {} } }
  fn test(): N -> N { fn(x) { match x { Z => S; S => Z; } } }
  fn observe(): N { test()(Z) }
}"

def alter : IO Unit := do
  let (ms,b) ← own basic
  let n := Expr.fam "M.N" []
  let z := Expr.intro "M.N" 0 []
  let empty := Expr.fam "M.E" []
  let ident := Expr.lam .many reuse n (.var 0)
  let dead := Expr.lam .many reuse empty z
  for (label,t) in [("other",ident),("value",z),("empty",dead),("escaping",.var 0),
        ("private",.global "$0"),("self",.global "M.test")] do
    check label ms (change b "test" fun h => {h with term := t}) (label == "self")
  -- The unused ill-typed application disappears under beta reduction.
  -- A check of normal forms alone would accept this candidate.
  let ill := Expr.app (.lam .many reuse n (.global "M.test")) (.app dead z)
  check "hidden ill-typed argument" ms (change b "test" fun h => {h with term := ill}) false
  check "type" ms (change b "test" fun h => {h with type := n}) false
  check "term and type" ms (change b "test" fun h => {h with term := z, type := n}) false
  check "empty domain" ms (change b "dead" fun h => {h with term := dead}) false
  check "missing" ms {b with world := {b.world with hints := []}} false
  let other ← parsed (basic.replace "Z => S; S => Z" "Z => Z; S => S")
  let k ← IO.ofExcept (build other)
  let forged := change b "test" fun h => {h with term := ident}
  check "both changed" ms {k with world := {k.world with hints := forged.world.hints}} false

def shift : IO Unit := do
  let a := "fn(y,w) { match y { Z => Z; S => S; } }"
  let c := "fn(y) { match y { Z => fn(w) { Z }; S => fn(w) { S }; } }"
  let use := fun (x last : String) => pre ++ "
    fn guard(index f: N -> N -> N): (f == special()) -> N { fn(p) { Z } }
    fn test(): N { let guarded = guard(" ++ x ++ "); " ++ last ++ " }
    fn observe(): N { test() }
  }"
  for (x,t) in [(a,Expr.global "M.special"),(c,Expr.app (.global "M.generic") (.global "M.ident"))] do
    let (ms,b) ← own (use x "Z")
    check "interchange" ms (change b "test" fun h => {h with term := t}) true
    let ms' ← parsed (use x "guarded(refl)")
    if x == a then
      -- Same source positions and bodies as the generic spelling, but
      -- supply the term of special in the world that uses refl.
      let special ← IO.ofExcept (build (← parsed (use c "guarded(refl)")))
      let hints := (change b "test" fun h => {h with term := t}).world.hints
      let supplied := {special with world := {special.world with hints}}
      check "generic spelling with special witness" ms' supplied true
      let v := (Meaning.evalAt ms' 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
      let r ← IO.ofExcept (Surface.run special.world "M.observe" [])
      IO.println s!"alternative witness source={v} kernel={r}"
      unless v == some r do throw (IO.userError "alternative result")
      check "wrong use of alternative" (← parsed (use a "S")) supplied false
    match build ms' with
    | .error e =>
      IO.println s!"translation: {e}"
      unless x == a && e.contains "the two sides differ" do throw (IO.userError e)
    | .ok k =>
      let .error e := Reread.everything ms' k (hints := false) | throw (IO.userError "expected old rejection")
      IO.println s!"old: {e}"
      unless e.contains "refl between different values" do throw (IO.userError e)
      check "refl" ms' k true
      check "refl with generic" ms' (change k "test" fun h => {h with term := t}) false
      let v := (Meaning.evalAt ms' 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
      unless v == some "Z" && (← IO.ofExcept (Surface.run k.world "M.observe" [])) == "Z" do
        throw (IO.userError "refl result")

def gaps : IO Unit := do
  let third ← IO.FS.readFile "research/Right/ThirdGap.yuta"
  for x in ["(x: Z, x)","(Z, x)","(x: Z, Z)"] do
    let s := third.replace "(x: Z, x)" x
    swap "Third" s (s.replace "S(k) => S(Z)" "S(k) => Z") (x != "(x: Z, Z)")
  let (thirdMs,thirdB) ← own third
  let thirdK ← IO.ofExcept (build (← parsed (third.replace "S(k) => S(Z)" "S(k) => Z")))
  let n := Expr.fam "M.N" []
  let constant := Expr.lam .many reuse n (.lam .many reuse n (.intro "M.N" 0 []))
  let fake := change thirdB "test" fun h =>
    if h.slots.isEmpty then {h with term := constant} else h
  check "Third both changed" thirdMs {thirdK with world := {thirdK.world with hints := fake.world.hints}} false
  swap "Eta" src alt
  let (ms,b) ← own src
  let k ← IO.ofExcept (build (← parsed alt))
  let forged := change b "test" fun h =>
    if h.slots.isEmpty then {h with term := (k.world.defs.lookup "M.test").get!} else h
  check "Eta both changed" ms {k with world := {k.world with hints := forged.world.hints}} false

def scopes : IO Unit := do
  let samples := [
    ("partial", "fn f(a: N): N -> N -> N { fn(x) { match x { Z => fn(y) { a }; S => fn(y) { y }; } } }"),
    ("branch", "fn f(a: N): N -> N { match a { Z => fn(x) { match x { Z => a; S => S; } }; S => fn(x) { S }; } }"),
    ("pair", "fn f(a: N): (N -> N, N) { (fn(x) { match x { Z => a; S => S; } }, a) }"),
    ("erased", "fn f(a: N): N { let g: N -> N = fn(x) { match x { Z => a; S => S; } }; a }"),
    ("inferred", "fn useIt[T](f: N -> T, a: T): T { f(Z) }
      fn f(a: N): N { useIt(fn(x) { match x { Z => a; S => S; } }, Z) }"),
    ("instances", "data B { F; T; }
      fn f[A](a: A): N -> A { fn(x) { match x { Z => a; S => a; } } }
      fn p(): N { f[N](S)(Z) } fn q(): B { f[B](T)(Z) }"),
    ("law", "fn run(f: N -> N): N { f(Z) }
      law ok: run(fn(x) { match x { Z => Z; S => S; } }) == Z { refl }"),
    ("nested match", "fn f(a: N): N -> N { fn(x) { match x { Z => a; S => match a { Z => Z; S => S; }; } } }"),
    ("wildcard", "data L { E; C(L); }
      fn f(l: L): N -> L { match l { E => fn(x) { E }; C(_) => fn(x) { match x { Z => l; S => E; } }; } }"),
    ("recursive", "data L { E; C(L); }
      fn f(l: L): N -> N { match l { E => fn(x) { Z }; C(r) => fn(x) { match x { Z => f(r)(S); S => S; } }; } }")]
  for (label,body) in samples do
    let ms ← parsed ("Library M { data N { Z; S; } " ++ body ++ " }")
    match build ms with
    | .error e => throw (IO.userError s!"{label} build: {e}")
    | .ok b =>
      let old := Reread.everything ms b (hints := false)
      let new := Reread.everything ms b (hints := true)
      let stripped := Reread.everything ms {b with world := {b.world with hints := []}} (hints := true)
      IO.println s!"{label} old={repr old} new={repr new} without={stripped.isOk} owners={b.world.hints.map (·.owner)} trials={b.trials.map fun (_,_,(w : World)) => w.hints.map LambdaHint.owner}"
      unless old.isOk && new.isOk && !stripped.isOk do throw (IO.userError label)
      if label == "erased" then
        let some t := b.world.defs.lookup "M.f" | throw (IO.userError label)
        let .lam _ _ _ (.var 0) ← IO.ofExcept (compute t) | throw (IO.userError "lambda still used")
      if label == "instances" then
        let noTrials := b.trials.map fun (mods,key,w) => (mods,key,{w with hints := []})
        check "missing trial hint" ms {b with trials := noTrials} false
  let (captured,cap) ← own "Library M { data N { Z; S; }
    fn pick(a: N, b: N): N -> N { fn(x) { match x { Z => a; S => b; } } }
    fn observe(): N { pick(Z,S)(Z) }
  }"
  check "reversed captures" captured (change cap "pick" fun h => {h with slots := h.slots.reverse}) false
  let (linked,placed) ← own "Spec A { data X; fn give: X; } Impl I : A { data X { One; } fn give { One } }\n    Library Client { use A; data N { Z; S; } fn f(): N -> X { fn(x) { match x { Z => give; S => give; } } } }"
  IO.println s!"linked parts={placed.parts.length} names={placed.world.hints.map LambdaHint.owner}"
  unless placed.parts.length == 2 && placed.world.hints.any (fun h =>
      h.owner == "Client.f" && namesFamily "I.X" h.type && anyGlobal (· == "I.give") h.term) do
    throw (IO.userError "linked hint did not follow the filler")
  let _ ← IO.ofExcept (Reread.everything linked placed (hints := false))
  let ms ← parsed "Library M { data N { Z; S; }
    fn f(): N -> N { fn(x) { match x { Z => ?hole; S => S; } } } }"
  let (found,_) ← IO.ofExcept (fillHoles ms)
  if found.isEmpty then throw (IO.userError "no fill")
  for answer in found do
    let b ← IO.ofExcept (build answer.program)
    check "filled" answer.program b true
    IO.ofExcept (Reread.everything answer.program b (hints := false))
  IO.println s!"filled count={found.length}"

end HintTests

def main : IO Unit := do
  HintTests.scopes
  HintTests.alter
  HintTests.shift
  HintTests.gaps
