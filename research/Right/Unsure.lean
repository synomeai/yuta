import Tests.SourceSearch

/-! See research/Right/unsure.sh for the reader and the four controls. -/
namespace Right.Unsure
open Surface Surface.Reread UK2
open Tests.SourceSearch (G pick)

def load (src : String) : IO (List Module × Built) := do
  let ms ← IO.ofExcept (parse "kernel" src)
  let b ← IO.ofExcept (Surface.build ms)
  unless b.owed.isEmpty && b.world.env.kernel.module.items.all (·.body.isSome) do
    throw (.userError "open kernel")
  return (ms,b)

def observe (ms : List Module) : IO String := do
  let some v := Meaning.evalAt ms 400 "M" [] (.name {} "observe" [])
    | throw (.userError "source has no value")
  let some s := Tests.SourceMeaning.text v | throw (.userError "non-data result")
  return s

def swapped (ms : List Module) (b : Built) :=
  everything ms {b with trials := b.trials.map fun (_,k,w) => (ms,k,w)}

def lib (s : String) := "Library M { data N { Z; S(N); } " ++ s ++ " }"
def atZero := "fn at0(f: N -> N): N { f(Z) } "
def indexed := "data V {} data D(n: N) { K: D(Z); }
  fn boom(h: N -> V): V { h(Z) }
  law lie(h: N -> V): Z == S(Z) { match h(Z) {} } "

def program (functional : Bool) (body : String) := lib (indexed ++
  if functional then "fn test(q: D(Z)): N -> N { fn(u) { " ++ body ++ " } }
    fn observe(): N { test(K)(Z) }"
  else "fn test(q: D(Z)): N { " ++ body ++ " } fn observe(): N { test(K) }")

def castBody (bad out : String) :=
  "let d: D(S(Z)) = { rewrite <- lie(" ++ bad ++ "); q }; match d { K => " ++ out ++ "; }"

def skip (t out : String) := "rewrite match boom(" ++ t ++ ") {}; " ++ out
def wrap (t : String) := "fn(x) { " ++ t ++ " }"
def ill (a b : String) := "fn(y) { match y { Z => " ++ a ++ "; S(j) => " ++ b ++ "; } }"

/-- Run both interpretations even for the bad source. Never count a failed
build of the kernel, skipped evaluation or equal output as a missed change. -/
def trial (made src : String) (valid : Bool) : IO Bool := do
  let (ms,b) ← load made
  IO.ofExcept (everything ms b)
  let other ← IO.ofExcept (parse "source" src)
  let k ← IO.ofExcept (Surface.run b.world "M.observe" [])
  let s ← observe other
  unless k == (← observe ms) && k != s do throw (.userError s!"bad pair {k}, {s}\n{src}")
  if valid then
    let (_,original) ← load src
    IO.ofExcept (everything other original)
    unless (← IO.ofExcept (Surface.run original.world "M.observe" [])) == s do
      throw (.userError "bad original")
  return (swapped other b).isOk

def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (.userError msg)

/-- Track state via fresh names. A successful everywhere also resets next. -/
def stateTests (v : View) (c : Case) : IO Unit := do
  let mark := discard (fresh (.univ 0))
  let fail : R Bool := do mark; throw (.wrong "probe")
  let test := fun (x : R Bool) (answer : Bool) (extra : Nat) => do
    let .ok (r,s) := x v c | throw (.userError "unexpected exception")
    ensure (r == answer && s.next == c.next + extra) "rollback"
  test (Reread.orElse fail (pure true)) true 0
  test (do mark; Reread.orElse fail (pure true)) true 1
  test (Reread.orElse (do mark; pure true) (pure false)) true 1
  test (equal.holds fail) false 0
  test (do mark; equal.holds fail) false 1
  test (equal.holds (do mark; pure true)) true 0
  test (equal.holds (do mark; pure false)) false 0
  test (equal.holds Reread.unreachable) true 0
  test (do mark; equal.holds Reread.unreachable) true 1
  IO.println "orElse 3, equal.holds 6: expected state and answers"

def traceGap : IO Unit := do
  let bad := ill "Z" "Z"
  let direct := castBody bad "S(Z)"
  let nested := skip (wrap (castBody bad "Z")) "S(Z)"
  for functional in [false,true] do
    let (ms,b) ← load (program functional "Z")
    IO.ofExcept (everything ms b)
    let w := b.world
    let some (entry : FnEntry) := w.fns.lookup "M.test" | throw (.userError "entry")
    let .done f := entry.state | throw (.userError "type")
    let .pi _ _ dom cod := f.ty | throw (.userError "domain")
    let some kernel := w.defs.lookup f.key | throw (.userError "definition")
    for body in [direct,nested] do
      let src ← IO.ofExcept (parse "swapped" (program functional body))
      let some (_,d) := Meaning.body src "M" "test" | throw (.userError "test")
      let some syn := d.body | throw (.userError "body")
      let base : View := {w, all := src, mods := ["M"]}
      let .ok (q,c) := fresh dom base {env := w.env} | throw (.userError "fresh")
      let v := {base with vars := [("q",q,dom)]}
      let ty := subst [q] cod
      let checked := Reread.check deep syn ty v c
      let ran ← IO.ofExcept (Surface.run w "M.observe" [])
      ensure (ran == "Z" && (← observe src) == "S(Z)" && !(Surface.build src).isOk &&
        !(swapped src b).isOk && !(enter {} "test" base syn ["q"] f.ty kernel [] base {env := w.env}).isOk)
        "expected a rejected mismatch"
      let .error (.wrong msg) := checked | throw (.userError "expected failure while reading")
      IO.println s!"function={functional}, nested={body == nested}: {msg}"
      if !functional && body == direct then stateTests v c
  IO.println "4 swapped sources: build=false, kernel=Z, source=S(Z), enter=false, everything=false"

def inc (n : Nat) (x := "Z") := (List.range n).foldl (fun s _ => "S(" ++ s ++ ")") x

/-- Positive controls have an independently built translation on both sides.
The two occurrences of n in the closure test have different binders. -/
def pair (kind : String) : G (String × String × Bool) := do
  let a ← pick (List.range 6)
  let b ← pick (List.range 9)
  let arg := inc (a+1)
  let first := inc b
  let second := inc (b+1)
  let changed := inc (b+1+(← pick (List.range 8)))
  let value := inc (← pick (List.range 5)) (← pick ["k","Z","n"])
  let functional ← pick [true,false]
  let bad := ill first (inc a (← pick ["j","Z"]))
  let make := program functional
  match kind with
  | "empty" => return (make first,make (skip bad changed),false)
  | "cast" => return (make first,make (castBody bad changed),false)
  | "mixed" =>
    let two := fun (s : String) => s.replace "K: D(Z);" "K: D(Z); J: D(S(Z));"
    let branch := (castBody bad changed).replace "match d { K => " ("match d { J => " ++ first ++ "; K => ")
    return (two (make first),two (make branch),false)
  | "nested" => return (make first,make (skip (wrap (castBody bad second)) changed),false)
  | "twice" =>
    let code := fun answer => lib s!"fn test(n: N): N \{
      let g: (reuse x: N) -> N = fn(x) \{ match x \{ Z => n; S(k) => {answer}; } };
      let n: N = {second};
      match g(Z) \{ Z => S(S(g(n))); S(i) => match g(n) \{ Z => Z; S(j) => S(j); }; }
    } fn observe(): N \{ test({arg}) }"
    return (code value,code (inc 1 value),true)
  | "index" =>
    let code := fun answer => lib (atZero ++ s!"data At(n: N) \{ Mk(n: N): At(n); }
      fn marked(f: N -> N): At(at0(f)) \{ Mk(at0(f)) }
      fn test(n: N): N \{
        match marked(fn(x) \{ match x \{ Z => {answer}; S(k) => {value}; } }) \{
          Mk(y) => match y \{ Z => Z; S(j) => S(j); }; }
      } fn observe(): N \{ test({arg}) }")
    return (code (inc b "n"),code (inc (b+1) "n"),true)
  | _ =>
    let (ty,emptyBody) ← pick [("Z == S(Z)","absurd(e)"),("V","match e {}")]
    let code := fun answer => lib (atZero ++ s!"data V \{} data B \{ K; Bad({ty}); }
      fn test(b: B): N \{ match b \{ K => {answer}; Bad(e) => at0(fn(y) \{ {emptyBody} }); } }
      fn observe(): N \{ test(K) }")
    return (code first,code changed,true)

def refusal : IO Unit := do
  let src ← IO.FS.readFile "research/Right/UnsureRefused.yuta"
  let (ms,b) ← load src
  let k ← IO.ofExcept (Surface.run b.world "M.observe" [])
  ensure (k == "Z" && (← observe ms) == k) "expected Z on both sides"
  let res := everything ms b
  IO.ofExcept res
  IO.println s!"UnsureRefused: kernel=source=Z, everything={res.isOk}"
  for t in [src.replace "match b { K => a; Bad(v) => match v {}; }" "a",
            src.replace "match h(fn(z) { match z { Z => k; S(j) => j; } })" "match k"] do
    ensure (t != src) "control unchanged"
    let (mods,other) ← load t
    IO.ofExcept (everything mods other)
    ensure ((← observe mods) == k && (← IO.ofExcept (Surface.run other.world "M.observe" [])) == k)
      "refusal control"
  IO.println "2 simplified controls accepted"

def search (uncheckedBody : Bool) (n : Nat) : IO Unit := do
  for kind in ["empty","cast","mixed","nested","twice","index","contradiction"] do
    let mut misses := 0
    let mut inputs : Std.HashSet (String × String) := {}
    for i in List.range (n*32) do
      if inputs.size == n then break
      let seed := 104729*i + 7
      let ((made,src,valid),_) := (pair kind).run (mkStdGen seed)
      if inputs.contains (made,src) then continue
      inputs := inputs.insert (made,src)
      try
        if ← trial made src valid then misses := misses+1
      catch e => throw (.userError s!"{kind} seed {seed}: {e}\n{made}\n{src}")
    ensure (inputs.size == n) s!"{kind}: only {inputs.size} distinct pairs"
    IO.println s!"{kind}: {misses}/{n} different results accepted ({inputs.size} distinct pairs)"
    let all := uncheckedBody && ["empty","cast","mixed","nested"].contains kind
    ensure (misses == (if all then n else 0)) "changed result, inspect this group"

/-- Use the unmodified generators serially, including the modules with holes. -/
def general (n : Nat) : IO Unit := do
  for holes in [false,true] do
    let mut calls := 0
    let mut skipped := 0
    for seed in List.range n do
      let (_,r) := Tests.SourceSearch.trial seed holes
      let s ← IO.ofExcept (← IO.ofExcept r)
      ensure s.wrong.isEmpty s!"seed={seed}, holes={holes}: {s.wrong}"
      calls := calls + s.same
      skipped := skipped + s.skipped.length
    IO.println s!"SourceSearch holes={holes}: {n} accepted, {calls} calls agree, {skipped} skips"

end Right.Unsure

def main (args : List String) : IO Unit := do
  if !args.contains "control" then
    Right.Unsure.traceGap
    Right.Unsure.refusal
  Right.Unsure.search (args.contains "unchecked") ((args.head?.bind String.toNat?).getD 64)
  if !args.contains "control" then Right.Unsure.general 16
