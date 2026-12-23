import research.UK1.Receiver

namespace UK1.Ring
open Receiver

-- FIFO as a logical list plus a physical read index, independent of
-- the twelve equations. The laws stay on the recipient side.
def render (i : Nat) : List String → String
  | [] => s!"Empty{i}"
  | [a] => s!"One{i}({a})"
  | [a,b] => if i == 0 then s!"Full0({a}, {b})" else s!"Full1({b}, {a})"
  | _ => "invalid"

def run (impl : String := B61.impl) : E Nat := do
  let spec ← YutaLang.Laws.readSpec B61.spec
  let [decls,_] := B61.spec.splitOn "law first0" | throw "fixture"
  let r : Request := ⟨"ring",decls ++ "}\n" ++ impl,["step"]⟩
  let wrong := {r with src := r.src.replace "Taken(One0(a), b)" "Taken(One0(b), a)"}
  let .error "wrong basis" := receive r wrong [] | throw "stale"
  let good ← receive r r []
  let bad ← receive wrong wrong []
  let mut failures := []
  for law in spec.laws do
    unless (← good.replay law.fn law.lhs) == law.rhs do throw law.name
    if (← bad.replay law.fn law.lhs) != law.rhs then failures := law.name::failures
  unless spec.laws.length == 12 && failures == ["take1"] do throw "mismatch detection"
  let pages := ["A","B","C"]
  let states := [[]] ++ pages.map (fun x => [x]) ++
    pages.flatMap (fun x => pages.map fun y => [x,y])
  let mut n := 0
  for i in [0,1] do
    for xs in states do
      let q := render i xs
      for x in pages do
        let expected := if xs.length == 2 then s!"Busy({q}, {x})"
                        else s!"Stored({render i (xs ++ [x])})"
        agree good "step" s!"Push({q}, {x})" expected
        n := n + 1
      let y := match xs with
        | [] => s!"Vacant({q})"
        | a::rest => s!"Taken({render (1-i) rest}, {a})"
      agree good "step" s!"Pop({q})" y
      n := n + 1
  unless n == 104 do throw "coverage"
  return n
end UK1.Ring

def main : IO Unit := do
  match UK1.Ring.run (include_str "../../Examples/B61/Impl.yuta") with
  | .ok n => IO.println s!"UK1: {n} FIFO / stage / replay matches, 12 laws, stale and reordered cases detected"
  | .error e => throw (IO.userError e)
