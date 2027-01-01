import Yuta.Surface_Reread
import Tests.SourceProof.Meaning

/-! What reading the source again does not see. Each trial checks one program
and then reads another in its place; `passes` says that the two were not told
apart. -/
namespace Tests.SourceGaps
open Surface Yuta.Term Yuta.Term.Expr

-- Evaluate the parsed arm shapes for arbitrary predecessors. In particular
-- this does not require allocating 2^63 unary nodes to justify the test.
theorem two_more (all : List Spec) (k : Meaning.Val) (a b c d e f g : Pos) :
    Meaning.applyAt all 20 (.fn "Switch" [] ["n"]
      (.cases a (.name b "n" []) "" [(.ctor c "0" [],.name d "Zero" []),
        (.ctor e "S" [.var f "k"],.name g "More" [])])) [.con "S" [k]] =
    some (.con "More" []) := by with_unfolding_all rfl

theorem three_more (all : List Spec) (k : Meaning.Val) (a b c d e f g h i : Pos) :
    Meaning.applyAt all 20 (.fn "Switch" [] ["n"]
      (.cases a (.name b "n" []) "" [(.ctor c "0" [],.name d "Zero" []),
        (.ctor e "1" [],.name f "One" []),(.ctor g "H" [.var h "k"],.name i "More" [])]))
      [.con "H" [k]] = some (.con "More" []) := by with_unfolding_all rfl

def head := "Spec M { data N { Z; S(N); } data B { T; F; } type R { K; } data L[A] { E; C(A, L[A]); } "

def passes (kernel source : String) : IO Bool := do
  let all ← IO.ofExcept (parse "kernel" (head ++ kernel ++ " }"))
  let other ← IO.ofExcept (parse "kernel" (head ++ source ++ " }"))
  let b ← IO.ofExcept (build all)
  IO.ofExcept (Reread.everything all b)
  -- The candidate positions and bodies belong to the source being read.
  -- Ill-formed sources may have no candidates. Keep the original kernel.
  let tables := ((build other).toOption.map Reread.Tables.ofWorld).getD {}
  let history := b.history.map fun
    | .generic _ w => DerivationStep.generic (other.map Spec.name) w
    | step => step
  match Reread.everythingWith tables other {b with history} with
  | .ok _ => return true
  | .error _ => return false

def tell (x : String) (expected seen : Bool) : IO Unit := do
  IO.println s!"{x}: {if seen then "seen" else "not seen"}"
  unless seen == expected do throw (IO.userError "this was expected otherwise")

def at_ := "data At(n: N) { At(n: N): At(n); } fn move(index a: N, index b: N, e: a == b, p: At(b)): At(a) "

/-- A program whose rest is a function of the reply. The match of `say` is inside
`fn(...)`, and `ask` takes the result apart. -/
def talk (say : String) := "data W { W(N -> N); } fn get(t: W, n: N): N { match t { W(f) => f(n); } }
  fn ask(q: N, k: N -> W): W { W(fn(h) { match h { Z => q; S(r) => get(k(r), r); } }) }
  fn one(r: N): W { W(fn(h) { r }) } fn say(b: N): W { ask(b, fn(r) { " ++ say ++ " }) }"

def empty := "data V { } fn boom(h: N -> V): V { h(Z) } law lie(h: N -> V): Z == S(Z) { match h(Z) { } } "

def inner := "at0(fn(y) { match y { Z => Z; S(k) => match h(fn(x) { match x { Z => k; S(j) => j; } }) { Z => Z; S(i) => i; }; } })"
/-- What `h` answers is unknown, so it is opened while the outer function is read. -/
def higher := "fn at0(h: N -> N): N { h(Z) } fn f(h: (N -> N) -> N): N { " ++ inner ++ " }"
/-- The same, in a case that cannot happen. -/
def higherNever := "fn at0(h: N -> N): N { h(Z) } fn f(h: (N -> N) -> N, e: Z == S(Z)): N { let a: N = " ++ inner ++ "; match e { } }"

/-- `h` is asked about one `fn(...)` twice, with `x` as `Z` and as `S(Z)`. -/
def twice (pair : String) := "fn f(h: (N -> N) -> N): N {
  let ask: N -> N = fn(x) { h(fn(y) { match y { Z => match " ++ pair ++ " { (a, b) => b; }; S(k) => k; } }) };
  match ask(Z) { Z => match ask(S(Z)) { Z => Z; S(i) => S(Z); }; S(j) => Z; } }"

def moved := empty ++ "data Vec(n: N) { Nil: Vec(Z); Cons(index n: N, x: N, r: Vec(n)): Vec(S(n)); }
  fn first(v: Vec(S(Z))): N { match v { Cons(n, x, r) => x; } } fn cast(h: N -> V, v: Vec(Z)): Vec(S(Z)) { rewrite <- lie(h); v } "

/-- `h` is unknown, so its answers are opened, each as the answer about this function. -/
def asks (at_ out : String) := "fn f(k: N, h: (N -> N) -> N): N { match h(fn(x) { match x { Z => k; S(j) => " ++ at_ ++ "; } }) { Z => Z; S(j) => " ++ out ++ "; } }"

def given := "fn at0(h: N -> N): N { h(Z) } fn app(h: N -> N, n: N): N { h(n) } "

def trials : List (String × Bool × String × String) := [
  ("same",false,"fn f(n: N): N { match n { Z => Z; S(k) => f(k); } }","fn f(n: N): N { match n { Z => Z; S(k) => f(k); } }"),
  ("other result",true,"fn f(n: N): N { match n { Z => Z; S(k) => f(k); } }","fn f(n: N): N { match n { Z => Z; S(k) => S(f(k)); } }"),
  ("never returns",false,"fn f(n: N): N { match n { Z => Z; S(k) => f(k); } }","fn f(n: N): N { match n { Z => Z; S(k) => f(S(k)); } }"),
  ("false refl, then empty match",true,"fn f(n: N): N { n }","fn f(n: N): N { let e: Z == S(Z) = refl; match e { } }"),
  ("let of another type",true,"fn f(n: N): N { n }","fn f(n: N): N { let e: B = Z; n }"),
  ("let of another type, used",true,"fn f(n: N): N { n }","fn f(n: N): N { let e: B = n; e }"),
  ("resource dropped",true,"fn f(r: R, n: N): N { match r { K => n; } }","fn f(r: R, n: N): N { n }"),
  ("resource used twice",true,"fn f(r: R): (R, R) { match r { K => (K, K); } }","fn f(r: R): (R, R) { (r, r) }"),
  ("proof of a law",false,"law f(n: N): n == n { refl }","law f(n: N): n == n { match n { } }"),
  ("wrong rewrite",false,"fn f(n: N, e: n == Z): N { n }","fn f(n: N, e: n == Z): N { rewrite e; n }"),
  ("rewrite the wrong way",true,at_ ++ "{ rewrite e; p }",at_ ++ "{ rewrite <- e; p }"),
  ("a reply",false,talk "match r { Z => one(b); S(k) => one(k); }",talk "match r { Z => one(b); S(k) => one(k); }"),
  ("a reply, the other field",true,talk "match r { Z => one(b); S(k) => one(k); }",talk "match r { Z => one(b); S(k) => one(b); }"),
  ("a reply, the arms exchanged",true,talk "match r { Z => one(Z); _ => one(b); }",talk "match r { Z => one(b); _ => one(Z); }"),
  ("a reply, one more question",true,talk "match r { Z => one(b); S(k) => one(k); }",talk "match r { Z => one(b); S(k) => ask(k, fn(x) { one(S(k)) }); }"),
  -- The values agree, but the program that was checked has no constant for this `fn(...)`.
  ("a reply, a question that says the same",true,talk "match r { Z => one(b); S(k) => one(k); }",talk "match r { Z => one(b); S(k) => ask(k, fn(x) { one(k) }); }"),
  ("a reply, the answer to the inner question",true,talk "match r { Z => one(b); S(k) => ask(k, fn(x) { match x { Z => one(k); _ => one(x); } }); }",
    talk "match r { Z => one(b); S(k) => ask(k, fn(x) { match x { Z => one(k); _ => one(S(x)); } }); }"),
  ("function of another type, then no case",true,empty ++ "fn f(n: N): N { Z }",empty ++ "fn f(n: N): N { match boom(fn(x) { match x { Z => T; S(k) => T; } }) { } }"),
  ("function of another type in a proof",true,empty ++ "fn f(n: N): N { Z }",empty ++ "fn f(n: N): N { rewrite lie(fn(x) { match x { Z => T; S(k) => T; } }); S(Z) }"),
  ("the same, inside another function that waits",true,empty ++ "fn at0(h: N -> N): N { h(Z) } fn f(n: N): N { Z }",empty ++ "fn at0(h: N -> N): N { h(Z) } fn f(n: N): N { at0(fn(y) { match y { Z => match boom(fn(x) { match x { Z => T; S(k) => T; } }) { }; S(k) => k; } }) }"),
  ("the same, in a function that only waits inside",true,empty ++ "fn at0(h: N -> N): N { h(Z) } fn f(n: N): N { Z }",empty ++ "fn at0(h: N -> N): N { h(Z) } fn f(n: N): N { at0(fn(y) { match boom(fn(x) { match x { Z => T; S(k) => T; } }) { } }) }"),
  ("the same, after a case was opened",true,empty ++ "fn f(n: N): N { match n { Z => Z; S(k) => Z; } }",empty ++ "fn f(n: N): N { match n { Z => Z; S(k) => match boom(fn(x) { match x { Z => T; S(k) => T; } }) { }; } }"),
  ("the same, wrong only after a case was opened",true,empty ++ "fn f(n: N): N { match n { Z => Z; S(k) => Z; } }",empty ++ "fn f(n: N): N { match boom(fn(x) { match n { Z => match x { Z => T; S(k) => T; }; S(j) => match x { Z => T; S(k) => T; }; } }) { } }"),
  ("a function of two arguments, the inner one wrong",true,empty ++ "fn both(h: (N, N) -> V): V { h(Z, Z) } fn f(n: N): N { Z }",empty ++ "fn both(h: (N, N) -> V): V { h(Z, Z) } fn f(n: N): N { match both(fn(x, y) { match y { Z => T; S(k) => T; } }) { } }"),
  ("a wrong function inside one that is right, then no case",true,empty ++ "fn f(n: N): N { Z }",empty ++ "fn f(n: N): N { match boom(fn(y) { match y { Z => match boom(fn(x) { match x { Z => T; S(k) => T; } }) { }; S(k) => match boom(fn(x) { match x { Z => T; S(k) => T; } }) { }; } }) { } }"),
  ("the same, where only the inner one is wrong",true,empty ++ "fn keep(h: N -> V, v: N -> V): V { v(Z) } fn f(n: N): N { Z }",empty ++ "fn keep(h: N -> V, v: N -> V): V { v(Z) } fn f(n: N): N { match boom(fn(y) { boom(fn(x) { match x { Z => T; S(k) => T; } }) }) { } }"),
  ("the same, with a match in both",true,empty ++ "fn f(n: N): N { Z }",empty ++ "fn f(n: N): N { match boom(fn(y) { match y { Z => boom(fn(x) { match x { Z => T; S(k) => T; } }); S(j) => boom(fn(x) { match x { Z => T; S(k) => T; } }); } }) { } }"),
  ("a function given to an unknown function",false,higher,higher),
  ("a match on what an unknown function says of a function",false,asks "S(k)" "j",asks "S(k)" "j"),
  ("the same, about another function",true,asks "S(k)" "j",asks "k" "j"),
  ("the same, another result",true,asks "S(k)" "j",asks "S(k)" "S(j)"),
  ("a wrong function that moves a value to another type",true,moved ++ "fn f(n: N): N { Z }",moved ++ "fn f(n: N): N { first(cast(fn(x) { match x { Z => T; S(k) => T; } }, Nil)) }"),
  ("the same, by rewrite",true,moved ++ "fn f(n: N): N { Z }",moved ++ "fn f(n: N): N { first({ rewrite lie(fn(x) { match x { Z => T; S(k) => T; } }); Nil }) }"),
  ("the same, on a parameter",true,moved ++ "fn f(v: Vec(Z)): N { Z }",moved ++ "fn f(v: Vec(Z)): N { let w: Vec(S(Z)) = { rewrite <- lie(fn(x) { match x { Z => T; S(k) => T; } }); v }; match w { Cons(n, x, r) => Z; Nil => S(Z); } }"),
  ("a case that cannot happen, after a function given to an unknown one",false,higherNever,higherNever),
  ("a function that captures another value",true,"fn f(h: (N -> N) -> N): N { Z }",twice "(Z, x)"),
  ("the same, where the captured value does not matter",false,"fn f(h: (N -> N) -> N): N { Z }",twice "(Z, Z)"),
  ("no case, by an unknown function",false,empty ++ "fn f(h: N -> V): N { Z }",empty ++ "fn f(h: N -> V): N { match boom(fn(x) { match x { Z => h(Z); S(k) => h(k); } }) { } }"),
  ("match on the result of a function that waits",false,given ++ "fn f(k: N): N { match at0(fn(y) { match y { Z => k; S(j) => j; } }) { Z => Z; S(i) => i; } }",given ++ "fn f(k: N): N { match at0(fn(y) { match y { Z => k; S(j) => j; } }) { Z => Z; S(i) => i; } }"),
  ("the same, another result",true,given ++ "fn f(k: N): N { match at0(fn(y) { match y { Z => k; S(j) => j; } }) { Z => Z; S(i) => i; } }",given ++ "fn f(k: N): N { match at0(fn(y) { match y { Z => S(k); S(j) => j; } }) { Z => Z; S(i) => i; } }"),
  ("the same, in a case that is not asked for",false,given ++ "fn f(n: N): N { at0(fn(y) { match y { Z => Z; S(k) => match app(fn(x) { match x { Z => Z; S(j) => j; } }, k) { Z => Z; S(i) => i; }; } }) }",given ++ "fn f(n: N): N { at0(fn(y) { match y { Z => Z; S(k) => match app(fn(x) { match x { Z => Z; S(j) => j; } }, k) { Z => Z; S(i) => i; }; } }) }"),
  ("arm that is never reached",false,"fn f(n: N): N { match n { Z => Z; S(k) => k; } }","fn f(n: N): N { match n { Z => Z; S(k) => k; _ => T; } }")]

/-- The same answer to every question, with different functions stored in W.
The reader compares at fresh arguments only at function type. Require the
comparison to reach the body of say, including the candidate checks. -/
def sameReply : IO Unit := do
  let program := fun t => head ++ talk t ++ " }"
  let ms ← IO.ofExcept (parse "kernel" (program "match r { Z => one(b); S(k) => one(k); }"))
  let other ← IO.ofExcept (parse "source" (program "match r { Z => one(b); S(k) => ask(k, fn(x) { one(k) }); }"))
  let b ← IO.ofExcept (build ms)
  let alt ← IO.ofExcept (build other)
  IO.ofExcept (Reread.everything ms b)
  IO.ofExcept (Reread.everything other alt)
  let .error m := Reread.everythingWith (Reread.Tables.ofWorld alt) other b
    | throw (IO.userError "comparison under W changed")
  unless m.contains "say was translated to something else" do throw (IO.userError m)

/-- `app` returns its second argument. -/
def swapApp (w : World) : World :=
  let change := fun (k : String) (t : Expr) => match k.startsWith "M.app[",t with
    | true,.lam a b c (.lam d e f _) => .lam a b c (.lam d e f (.var 0))
    | _,_ => t
  {w with defs := w.defs.map fun (k,t) => (k,change k t)}

def swapRows (w : World) : World :=
  let change := fun (k : String) (f : Family) => if k.startsWith "M.L[" then {f with rows := f.rows.reverse} else f
  {w with env := {w.env with families := w.env.families.map fun (k,i,f) => (k,i,change k f)}}

/-- Change a world instead of a source: a table entry that both readers use,
and declarations made at an unknown type. -/
def tables : IO Unit := do
  let src := head ++ "fn app[A](a: L[A], b: L[A]): L[A] { match a { E => b; C(x, r) => C(x, app(r, b)); } }
    law end_[A](a: L[A]): app(a, E) == a { match a { E => refl; C(x, r) => { rewrite end_(r); refl } } }
    fn g[A](p: A): A { p } fn h(r: R): R { g(r) } fn i(n: N): N { g(n) } }"
  let all ← IO.ofExcept (parse "kernel" src)
  let b ← IO.ofExcept (build all)
  IO.ofExcept (Reread.everything all b)
  let say := fun (x : String) (r : Err Unit) => tell x true !r.isOk
  let flip := {b.core with insts := b.core.insts.map fun i => {i with info := !i.info}}
  say "whether a type is information, in the table" (Reread.compare all flip)
  for (names,w) in b.generics do
    let ms := all.filter fun m => names.contains m.name
    let some key := w.genericKey? | throw (IO.userError "missing generic key")
    unless key == "M.end_" do continue
    say "another function under the same name, at an unknown type" (Reread.compare ms (swapApp w) (some key))
    say "other constructors at an unknown type" (Reread.compare ms (swapRows w) (some key))

/-- A law proved at an unknown type, about a function that is another one there. -/
def unknown : IO Unit := do
  let program := fun app => head ++ "fn app[A](a: L[A], b: L[A]): L[A] " ++ app ++ " law same[A](a: L[A]): app(a, E) == a { match a { E => refl; C(x, r) => { rewrite same(r); refl } } } }"
  let written ← IO.ofExcept (parse "kernel" (program "{ match a { E => b; C(x, r) => C(x, app(r, b)); } }"))
  let made ← IO.ofExcept (parse "kernel" ((program "{ a }").replace "{ rewrite same(r); refl }" "refl"))
  let b ← IO.ofExcept (build made)
  for (_,w) in b.generics do
    let some key := w.genericKey? | throw (IO.userError "missing generic key")
    if key == "M.same" then
      tell "a law about another function, at an unknown type" true !(Reread.compare written w (some key)).isOk

/-- A match on a type without known constructors has no cases to compare. -/
def hidden : IO Unit := do
  let program := fun body => "Spec H { data N { Z; S(N); } data T; } Spec U { use H; fn f(t: T, n: N): N { " ++ body ++ " } }"
  let made ← IO.ofExcept (parse "kernel" (program "n"))
  let written ← IO.ofExcept (parse "kernel" (program "match t { x => S(n); Z => n; }"))
  let b ← IO.ofExcept (build made)
  IO.ofExcept (Reread.compare made b.core)
  tell "match on a type without known constructors" true !(Reread.compare written b.core).isOk

/-- `h` is asked about two functions that wait for their argument. Once `n` is
known the first two functions do not wait, and the second question would get the
constant that the first one had. What `h` said about the one says nothing about
the other. -/
def waiting : IO Unit := do
  let program := fun body => head ++ "fn pick(n: N, x: N): N { match n { Z => Z; S(k) => x; } }
    fn f(reuse h: (reuse g: (reuse x: N) -> N) -> B, n: N): N { " ++ body ++ " } }"
  let made ← IO.ofExcept (parse "kernel" (program "Z"))
  let written ← IO.ofExcept (parse "kernel" (program
    "let a: (reuse x: N) -> N = fn(x) { match pick(n, x) { Z => Z; S(k) => k; } };
     let b: (reuse x: N) -> N = fn(x) { match pick(n, x) { Z => Z; S(k) => k; } };
     match h(fn(x) { match x { Z => Z; S(k) => k; } }) {
       T => match n { Z => match h(fn(x) { match x { Z => S(Z); S(k) => k; } }) { T => Z; F => S(Z); }; S(m) => Z; };
       F => Z; }"))
  let b ← IO.ofExcept (build made)
  IO.ofExcept (Reread.compare made b.core)
  tell "one constant for two functions that wait" true !(Reread.compare written b.core).isOk

/-- What a law returns cannot be part of what a function computes, so another
body of the law is never another answer. Such programs are refused before the
comparison. -/
def taken : IO Unit := do
  for program in ["law some(n: N): (m: N, m == m) { (n, refl) } fn f(n: N): N { let (m, e) = some(n); m } }",
      "law some(index a: N, index b: N, e: S(a) == S(b), n: N): (m: N, a == b) { (n, match e { refl => refl; }) }
        fn f(n: N): N { let (m, e) = some(Z, Z, refl, n); m } }"] do
    let all ← IO.ofExcept (parse "kernel" (head ++ program))
    let told := match build all with | .error e => ((toString e).splitOn "which gives a value").length == 2 | .ok _ => false
    tell "a function takes a value from a law" true told

/-- A name with type arguments is a declaration, also where a variable has the
name. -/
def names : IO Unit := do
  let all ← IO.ofExcept (parse "names" (head ++ "fn id[A](a: A): A { a } fn two(x: N): N { S(S(x)) }
    fn f(reuse id: (reuse x: N) -> N, n: N): N { let g: (reuse x: N) -> N = id[N]; g(id[N](n)) } fn r(n: N): N { f(two, n) } }"))
  let b ← IO.ofExcept (build all)
  IO.ofExcept (Reread.everything all b)
  let ran ← IO.ofExcept (b.core.run "M.r" ["Z"])
  let meant := Meaning.evalAt all 60 "M" [] (← IO.ofExcept (parseTerm "r(Z)"))
  unless ran == "Z" && (meant matches some (.con "Z" [])) do throw (IO.userError "a name with type arguments is not the declaration")
  for x in builtin do
    for text in [s!"fn {x}(n: N): N \{ n }",s!"fn f({x}: N): N \{ {x} }"] do
      if (parse "names" (head ++ text ++ " }")).isOk then throw (IO.userError s!"{x} can be declared")
  for x in ["absurd", "inject"] do
    for text in [s!"fn {x}(n: N): N \{ n } fn g(n: N): N \{ {x}(n) }",s!"fn f({x}: N): N \{ {x} }"] do
      discard <| IO.ofExcept (parse "names" (head ++ text ++ " }") >>= build)
    if ((parse "names" (head ++ s!"law l(h: Z == S(Z)): T == F \{ {x}(h) }" ++ " }")) >>= build).isOk then
      throw (IO.userError s!"{x} is known without a declaration")
  IO.println "names with type arguments, reserved names: as expected"

/-- In `trials`, whether the second reading notices. -/
def main : IO Unit := do
  for (x,seen,a,b) in trials do tell x seen (!(← passes a b))
  sameReply
  tables
  unknown
  hidden
  waiting
  taken
  names

end Tests.SourceGaps

def main := Tests.SourceGaps.main
