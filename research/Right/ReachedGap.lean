import Tests.SourceGaps

/-! Reproduce the mismatch using the actual parser, builder, kernel, independent
source evaluator and reader. All witnesses are checked again on each run. -/
namespace Right.ReachedGap
open Surface Surface.Reread UK2

def header := "Library M { data N { Z; S(N); } data V {}
  fn boom(h: N -> V): V { h(Z) } "
def inner := "boom(fn(y) { match y { Z => Z; S(j) => Z; } })"
def outer := "boom(fn(x) { match x { Z => " ++ inner ++ "; S(k) => " ++ inner ++ "; } })"
def skip (t : String) := "rewrite match " ++ t ++ " { }; S(Z)"

def program (functional : Bool) (body : String) :=
  header ++ (if functional then
    "fn test(): N -> N { fn(u) { " ++ body ++ " } } fn observe(): N { test()(Z) }"
  else "fn test(): N { " ++ body ++ " } fn observe(): N { test() }") ++ " }"

def flags (ws : List Reread.Waiting) := ws.map (·.sure)

def reading {α} (x : Except Stop (α × Case)) : String :=
  match x with
  | .ok (_,c) => s!"ok {flags c.waiting}"
  | .error (.wrong s) => "wrong " ++ s
  | .error (.never ws) => s!"never {flags ws}"
  | .error (.open_ _ _ ws) => s!"open {flags ws}"
  | .error .impossible => "impossible"

def setup (ms : List Module) (w : World) : IO (View × Syn × FnInfo × Expr) := do
  let some (_,d) := Meaning.body ms "M" "test" | throw (.userError "test")
  let some body := d.body | throw (.userError "no body")
  let some (e : FnEntry) := w.fns.lookup "M.test" | throw (.userError "no entry")
  let .done f := e.state | throw (.userError "no type")
  let some t := w.defs.lookup f.key | throw (.userError "no translation")
  return ({w, all := ms, mods := ["M"]},body,f,t)

def swapped (functional nested : Bool) : IO Unit := do
  let ms ← IO.ofExcept (parse "kernel" (program functional "Z"))
  let other ← IO.ofExcept (parse "source" (program functional (skip (if nested then outer else inner))))
  let b ← IO.ofExcept (Surface.build ms)
  IO.ofExcept (everything ms b)
  let w := b.world
  let kernel ← IO.ofExcept (Surface.run w "M.observe" [])
  let source := Meaning.evalAt other 80 "M" [] (.name {} "observe" [])
  unless kernel == "Z" && (source matches some (.con "S" [.con "Z" []])) do
    throw (.userError "expected Z versus S(Z)")
  let passes := (everything other {b with trials := b.trials.map fun (_,k,u) => (other,k,u)}).isOk
  let (v,body,f,t) ← setup other w
  let c : Case := {env := w.env}
  let q := Reread.check deep body f.ty v c
  let entered := (enter {} "test" v body [] f.ty t [] v c).isOk
  IO.println s!"fn={functional} nested={nested} kernel={kernel} source=S(Z) buildSource={(Surface.build other).isOk} everything={passes} enter={entered} check={reading q}"
  unless passes == nested && entered == nested do throw (.userError "comparison changed")
  if functional && nested then
    let .ok (r,d) := q | throw (.userError "expected waiting lambda")
    let eq := equal deep t r v d
    let yes := eq matches .ok (true,_)
    IO.println s!"equal={yes}"
    unless yes do throw (.userError "equal did not return true")
  if !functional && nested then
    let .rewrite _ _ (.cases _ t _ _) _ := body | throw (.userError "rewrite")
    let .ok (_,d) := term deep t none v c | throw (.userError "boom")
    let [f] := d.waiting | throw (.userError "expected one outer lambda")
    let atZ := called deep f (.intro "M.N" 0 []) v d
    IO.println s!"before empty match={flags d.waiting}, called at Z={reading atZ}"
    unless f.sure && (atZ matches .ok (_, {waiting := [{sure := false,..}, {sure := true,..}],..})) do
      throw (.userError "nested flags changed")

def higher : IO Unit := do
  let ms ← IO.ofExcept (parse "higher" (← IO.FS.readFile "research/Right/Higher.yuta"))
  let b ← IO.ofExcept (Surface.build ms)
  IO.ofExcept (everything ms b)
  let (v,body,f,_) ← setup ms b.world
  let .pi _ _ d a := f.ty | throw (.userError "expected argument h")
  let .ok (h,c) := fresh d v {env := b.world.env} | throw (.userError "fresh")
  let q := within [("h",h,d)] (Reread.check deep body (subst [h] a)) v c
  IO.println s!"higher: everything=true, check={reading q}"
  unless q matches .ok (_, {waiting := [{sure := false,..}],..}) do throw (.userError "expected sure=false")

#eval show IO Unit from do
  higher
  for functional in [false,true] do
    for nested in [false,true] do swapped functional nested

end Right.ReachedGap
