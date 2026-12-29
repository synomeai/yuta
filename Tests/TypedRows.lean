import Yuta.Surface.Compile
import Yuta.Surface.Link

/- Count successful Rows.many rewrites before pruning, Pool and Deep duplicate bodies.
   Like Tests/Host/Wasm.lean, compile the exact list of requested exports. -/
open Surface Surface.Wasm Surface.Wasm.Rows

private def tailCall : Nat → Last → Bool
  | 0, _ => false
  | k+1, .switch _ cs => cs.any fun c => tailCall k c.2
  | _, .give _ => false
  | _, _ => true

private def endsInHelper : Nat → List Ins → Last → Bool
  | k+1, _, .switch _ cs => cs.any fun c => endsInHelper k c.1 c.2
  | _, code, .give _ => match code.getLast? with
    | some (.call _ j _) => j ≥ Helper.first
    | _ => false
  | _, _, _ => false

private def countMany (stats : Bool) (all : List Module) (names : List String) : Except String (Nat × Bool × Bool × Bool × Bool × String) := do
  let checked := release (← certify build all)
  let ctx ← Compile.world checked.world
  let ctx := {ctx with names := ← names.mapM fun name => do
    let some e := checked.world.fns.lookup name | throw s!"no function {name}"
    let .done f := e.state | throw s!"nothing fills {name}"
    let some i := ctx.names.lookup f.key | throw s!"{name} has no code"
    return (name,i)}
  let (exports,s) ← (((Compile.exported names).run ctx).run {})
  let new := fresh s.infos s.layouts
  let data : Tables := ⟨ctx.dataStart,s.data⟩
  let mut n := 0
  for id in [:s.fns.size] do
    let info := s.infos.getD id {}
    let b := checkedBack (s.fns[id]!.tidy id new) info
    if (many data id b info).locals > b.locals then n := n + 1
  let fs := finishTyped s.fns data s.infos s.layouts
  let mut metrics := ""
  if stats then
    let bodies := fs.map Prod.fst
    let report ← Pool.specialize bodies exports s.infos s.layouts
    let p ← Deep.Check.checked report.bodies 64 bodies.size
    let saves := p.frames.length - (report.bodies.toList.map (·.results)).eraseDups.length
    let indirect := bodies.toList.countP fun b =>
      !(callTypes b.code ++ b.last.callTypes b.results).isEmpty
    let tails := bodies.toList.countP fun b => tailCall 1000 b.last
    metrics := s!"[{tails},{indirect},{n},{s.tables.length},{if s.inlineLeft == some 0 then 1 else 0},{s.shared.length},{report.bodies.size - bodies.size},{saves}]"
  return (n, fs.any (fun b => tailCall 1000 b.1.last), !s.tables.isEmpty, s.inlineLeft == some 0,
    fs.any (fun b => endsInHelper 1000 b.1.code b.1.last),metrics)

def main (args : List String) : IO Unit := do
  let stats := args.head? == some "--stats"
  let detail := args.head? == some "--detail"
  let args := if detail || stats then args.drop 1 else args
  let [files,names] := args.splitOn "--" | throw (IO.userError "FILES -- NAMES")
  let all ← files.mapM fun (path : String) => do IO.ofExcept (parse path (← IO.FS.readFile path))
  let (n,t,r,i,h,m) ← IO.ofExcept (countMany stats all.flatten names)
  if stats then IO.println m else if detail then IO.println s!"[{n},{t},{r},{i},{h}]" else IO.println n
