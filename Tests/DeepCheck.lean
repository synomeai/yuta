import Yuta.Surface.Compile
import Yuta.Surface.Link

open Surface Wasm Wasm.Deep

def main : IO Unit := do
  let seven : Body := ⟨0,1,0,[],.give [.const 7]⟩
  let arm : List Ins × List Operand := ([.call [0] 1 []],[.var 0])
  let bad : List Body := [
    ⟨1,1,2,[.switch (.const 0) [arm] [1]],.give [.var 0]⟩,
    ⟨0,1,2,[.switch (.const 0) [arm] [1]],.give [.var 0]⟩,
    ⟨0,1,1,[.call [0,0] 1 []],.give [.var 0]⟩,
    ⟨0,1,1,[.call [1] 1 []],.give [.var 1]⟩,
    ⟨0,1,1,[.call [0] 1 [],.call [0] 1 []],.give [.var 0]⟩,
    ⟨1,1,1,[],.switch (.var 0) [([.call [0] 1 []],.give [.var 0])]⟩]
  for f in bad do
    if let .ok _ := Check.checked #[f,seven] then throw (IO.userError "invalid scope accepted")
  IO.println s!"{bad.length} malformed scopes rejected"
  let f : Body := ⟨1,1,2,[.callPtr [1] (.var 0) []],.give [.var 1]⟩
  let fs := #[f,{seven with params := 1, locals := 1},
    Body.mk 1 1 1 [] (.give [.const 9])]
  for budget in [0,1,64] do
    let p ← IO.ofExcept (Check.checked fs budget)
    for (j,v) in [(1,7),(2,9)] do
      let [.num got] := run p.bodies .empty 100 p.start [.cell [.num j]]
        | throw (IO.userError "missing target")
      unless got == v do throw (IO.userError "wrong target")
  let path := "Tests/Host/DeepCases.yuta"
  let all ← IO.ofExcept (Surface.parse path (← IO.FS.readFile path))
  let b := release (← IO.ofExcept (certify build all))
  let w ← IO.ofExcept (Compile.world b.world)
  for name in ["ov","ovLoop","ovRev"] do
    let (_,s) ← IO.ofExcept (((Compile.exported ["Cases."++name]).run w).run {})
    let code := Rows.finish s.fns (⟨w.dataStart,s.data⟩ : Tables) s.infos s.layouts
    for budget in [0,1,64] do
      let depth := (List.range budget).foldl (fun d _ => Word.cell [.num 1,d]) (.num 0)
      let xs := match name with
        | "ovLoop" => [depth,.num (2^64-1),.num 0]
        | "ov" => [.num (2^64-1),.num 0]
        | _ => [Word.num (2^64-1)]
      let val := fun fs j => match run fs (⟨w.dataStart,s.data⟩ : Tables) 4000 j xs with | [.num x] => toString x | _ => "stopped"
      let p ← IO.ofExcept (Check.checked code budget)
      let before := val code 0
      let after := val p.bodies p.start
      let expected := match name with
        | "ovLoop" => (toString (7+budget),"stopped")
        | "ov" => ("7",if budget == 0 then "stopped" else "7")
        -- An invalid closure must be read even with only one possible target.
        | _ => ("stopped","stopped")
      unless (before,after) == expected do throw (IO.userError "revisit overflow counterexample")
      IO.println s!"{name} {budget} {before} → {after}"
