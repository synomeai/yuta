import Tests.SourceSearch
import Yuta.Surface.Certify

namespace Probe
open Surface UK2 Reread
def lib (r : String) := "Library M { data N { Z; S(N); } data B { No; Yes; } " ++ r ++ " }"
def base := "fn call(f: N -> N, a: N): N { f(a) } "
def atDecl := "data At(index f: N -> N) { Here(index g: N -> N, N): At(g); } "
def neverBody := "let f: N -> (Z == S(Z)) = fn(x) { match x { Z => refl; S(k) => refl; } }; rewrite absurd(f(Z)); S(Z)"
def bad (b : String) := lib ("law eq(n: N): n == n { refl } fn bad(): N { " ++ b ++ " }")
def test (label src : String) : IO Unit := do
  let r : Err _ := do
    let ms ← parse "test" src
    let b ← build ms
    if !b.owed.isEmpty || !b.world.env.kernel.module.items.all (·.body.isSome) then throw "open"
    let full ← b.world.written ms
    everything ms b
    return (full,b)
  match r with
  | .error e => IO.println s!"{label} refused {e.take 190}"
  | .ok (full,b) =>
    let t := Tests.SourceMeaning.suite full b.world 8 4
    IO.println s!"{label} ok {t.same} calls, skipped {t.skipped.eraseDups}, wrong {t.wrong}"
    if !t.wrong.isEmpty then throw (.userError src)

def swapped (made written : String) : IO Unit := do
  let ms ← IO.ofExcept (parse "kernel" made)
  let b ← IO.ofExcept (build ms)
  IO.ofExcept (everything ms b)
  let other ← IO.ofExcept (parse "other" written)
  match everything other b with
  | .ok _ => IO.println "swap accepted"
  | .error e => IO.println s!"swap refused {e.take 180}"
  let t := Tests.SourceMeaning.suite other b.world 8 4
  IO.println s!"swap {t.wrong}"

def higher := "fn usef(f: (N -> N) -> N, g: N -> N): N { f(g) } "
def pick := "fn pick(n: N, x: N): N { match n { Z => Z; S(k) => x; } } "
def probes : IO Unit := do
  test "never" (bad neverBody)
  swapped (bad "Z") (bad neverBody)
  test "index" (lib (atDecl ++ "fn here(n: N): At(fn(x) { S(x) }) { Here(fn(x) { S(x) }, n) }"))
  test "rewrite" (lib (atDecl ++ "fn move(index f: N -> N, index g: N -> N, e: f == g, p: At(g)): At(f) { rewrite e; p }
    fn here(n: N): At(fn(x) { S(x) }) { move(fn(x) { S(x) }, fn(x) { S(x) }, refl, Here(fn(x) { S(x) }, n)) }"))
  test "waiting index" (lib (atDecl ++ "fn here(n: N): At(fn(x) { match x { Z => Z; S(k) => k; } }) { Here(fn(x) { match x { Z => Z; S(k) => k; } }, n) }"))
  test "two uses" (lib (base ++ "fn twice(reuse f: (reuse x: N) -> N, n: N): N { f(f(n)) } fn r(n: N): N { twice(fn(x) { match x { Z => S(Z); S(k) => k; } }, n) }"))
  test "lost" (lib (base ++ "fn ignore(f: N -> N, n: N): N { n } fn r(n: N): N { ignore(fn(x) { match x { Z => S(Z); S(k) => k; } }, n) }"))
  for a in ["n","pick(n,n)","Z"] do
    for y in ["Z","S(k)","k"] do
      let src := higher ++ pick ++ "fn r(n: N): N { usef(fn(g) { match n { Z => g(" ++ a ++ "); S(k) => g(" ++ y ++ "); } }, fn(x) { match x { Z => n; S(k) => k; } }) }"
      test ("higher " ++ a ++ " " ++ y) (lib src)
  for n in ["Z","n","S(n)"] do
    let src := higher ++ pick ++ "fn r(n: N): N { usef(fn(g) { match g(" ++ n ++ ") { Z => n; S(k) => k; } }, fn(x) { match x { Z => n; S(k) => k; } }) }"
    test ("open " ++ n) (lib src)
  for n in ["Z","n","S(n)"] do
    let src := base ++ pick ++ "fn r(n: N): N { let a: N -> N = fn(x) { call(fn(y) { match pick(n,y) { Z => x; S(k) => k; } }, x) }; match n { Z => a(" ++ n ++ "); S(k) => call(fn(y) { match y { Z => S(n); S(j) => j; } }, k); } }"
    test ("nested " ++ n) (lib src)
#eval probes
end Probe

namespace Probe
open Surface UK2 Reread
def packed := "data F { F(N -> N); } fn usef(h: F -> N, p: F): N { h(p) } "
def more : IO Unit := do
  for a in ["Z","n","S(n)"] do
    test ("both wait " ++ a) (lib (packed ++ "fn r(n: N): N { usef(fn(p) { match p { F(g) => g(" ++ a ++ "); } }, F(fn(x) { match x { Z => n; S(k) => k; } })) }"))
  test "index observed" (lib (atDecl ++ "fn move(index f: N -> N, index g: N -> N, e: f == g, p: At(g)): At(f) { rewrite e; p }
    fn here(n: N): At(fn(x) { S(x) }) { move(fn(x) { S(x) }, fn(x) { S(x) }, refl, Here(fn(x) { S(x) }, n)) }
    fn run(n: N): N { match here(n) { Here(g, x) => x; } }"))
  test "index extensional" (lib (atDecl ++ "fn a(n: N): N { n } fn b(n: N): N { match n { Z => Z; S(k) => S(k); } } fn cast(p: At(a)): At(b) { p }"))
  test "index extensional refl" (lib (atDecl ++ "fn a(n: N): N { n } fn b(n: N): N { match n { Z => Z; S(k) => S(k); } } law equal(): a == b { refl }"))
  let src := lib "data E {} fn bad(): N { let f: N -> E = fn(x) { match x { Z => Z; S(k) => Z; } }; rewrite match f(Z) {}; S(Z) }"
  test "empty" src
  swapped (lib "data E {} fn bad(): N { Z }") src
#eval more

/-- Both arguments settle to Z. One still contains a waiting name before beta.
    Observe the returned term and the table, not the choice of fresh name. -/
def fork : IO Unit := do
  let ms ← IO.ofExcept (parse "fork" (lib "fn id(n: N): N { n }"))
  let b ← IO.ofExcept (build ms)
  IO.ofExcept (everything ms b)
  let v := viewOf ms b.world ms.head! [] false
  let some i := b.world.insts.find? (fun i => i.ref.key == "M.N") | throw (.userError "N")
  let N := Expr.fam i.family []
  let z := Expr.intro i.family 0 []
  let arr := fun t => Expr.pi .many reuse N t
  let f ← IO.ofExcept (parseTerm "fn(x) { match x { Z => fn(y) { x }; S(k) => fn(y) { k }; } }")
  let g ← IO.ofExcept (parseTerm "fn(x) { match x { Z => Z; S(k) => k; } }")
  let .ok (u,c) := Reread.check deep g (arr N) v (startOf b.world) | throw (.userError "g")
  let .ok (_,d) := Reread.check deep f (arr (arr N)) v c | throw (.userError "f")
  let w::_ := d.waiting | throw (.userError "no waiting")
  let x := Expr.app (.lam .many reuse (arr N) z) u
  unless (compute x).toOption == some z && d.waiting.length == 2 do throw (.userError "setup")
  let .ok (t,e) := called w x v d | throw (.userError "called before")
  let .ok (r,h) := called w z v d | throw (.userError "called after")
  IO.println s!"fork: {repr t}, waits {e.waiting.length} vs {repr r}, waits {h.waiting.length}"
#eval fork
end Probe
