import Yuta.Surface.Compile
import Yuta.Surface.Link

/-! Recursion between distinct function numbers, even when the source
elaborator would have compiled the mutual family into a single match.
Exercise a non-final switch with a live value across its join. -/
open Surface.Wasm

private def side (other amount : Nat) : Body :=
  ⟨1,1,6,[.set 1 (.bin .ne (.var 0) (.const 0)),
    .switch (.var 1) [([], [.const 0]),
      ([.set 2 (.bin .sub (.var 0) (.const 1)), .call [3] other [.var 2],
        .set 4 (.bin .add (.var 3) (.const amount))], [.var 4])] [5]],
    .give [.var 5]⟩

private def showAnswer : List Word → String
  | [.num n] => toString n
  | [.stopped] => "stopped"
  | _ => "other"

private def compare (f : Body) (fuel : Nat) : IO Unit := do
  let p := Deep.transform #[f] 0
  let answer := fun fs j => showAnswer (run fs .empty fuel j [])
  IO.println s!"fuel {fuel}: {answer #[f] 0} → {answer p.bodies p.start}"

private def expect (desc : String) (got want : String) : IO Unit := do
  unless got == want do throw (IO.userError s!"{desc}: {got} instead of {want}")

/-- Keep former source-level counterexamples executable. Both programs are accepted
and each function is compiled alone, including the real closure inventory. -/
private def compiledCases : IO Unit := do
  let file := "Tests/Host/DeepCases.yuta"
  let all ← IO.ofExcept (Surface.parse file (← IO.FS.readFile file))
  let b := Surface.release (← IO.ofExcept (Surface.certify Surface.build all))
  let w ← IO.ofExcept (Surface.Compile.world b.world)
  for name in ["test", "loop", "reverse"] do
    let (_,s) ← IO.ofExcept (((Surface.Compile.exported ["Cases." ++ name]).run w).run {})
    let fs := Rows.finish s.fns (⟨w.dataStart,s.data⟩ : Tables) s.infos s.layouts
    for budget in [0, 1, 2, 64] do
      let p := Deep.transform fs budget
      let dep := (List.range budget).foldl (fun d _ => Word.cell [.num 1,d]) (.num 0)
      let args := match name with
        | "loop" => [dep,.num 2,.num 0]
        | "test" => [.num 2,.num 0]
        | _ => [.num 2]
      let want := match name with
        | "loop" => (toString (7+budget),toString (7+budget))
        | "test" => ("7","7")
        | _ => ("8","8")
      for fuel in [2000,4000] do
        let a := showAnswer (run fs (⟨w.dataStart,s.data⟩ : Tables) fuel 0 args)
        let z := showAnswer (run p.bodies (⟨w.dataStart,s.data⟩ : Tables) (fuel+37) p.start args)
        expect name a want.1
        expect name z want.2
        if fuel == 2000 then IO.println s!"Cases.{name} budget={budget}: {a} → {z}"

/-- A switch returns only its explicit results. Overwriting a live outer
binding in a branch is legal for run but not a fresh assignment by Compile. -/
private def joins : IO Unit := do
  let seven : Body := ⟨0,1,0,[],.give [.const 7]⟩
  for budget in [0,1,2,64] do
    for v in [0,1,2,3] do
      for tag in [0,1,2] do
        let arm : List Ins × List Operand := ([.call [v] 1 []],[.var v])
        let code := [Ins.switch (.const tag) [arm,([], [.const 3]),arm] [4],
          .set 5 (.bin .add (.var 4) (.var 0))]
        let f : Body := ⟨1,1,6,code,.give [.var 5]⟩
        let fs := #[f,seven]
        let p := Deep.transform fs budget
        let a := showAnswer (run fs .empty 100 0 [.num 10])
        let z := showAnswer (run p.bodies .empty 500 p.start [.num 10])
        expect "join source" a (if tag == 1 then "13" else "17")
        expect "join target" z (if v == 0 && tag != 1 && budget == 0 then "14" else a)
    -- The return tuple overwrites locals 0 and 1 simultaneously. A captured
    -- cell in local 2 survives. Exercise a unique and a non-unique target.
    let pair : Body := ⟨2,2,3,[.set 2 (.load (.var 0) 8)],.give [.var 1,.var 2]⟩
    let caller : Body := ⟨3,1,6,[.callPtr [0,1] (.var 0) [.var 1],
      .set 3 (.load (.var 2) 0),.set 4 (.bin .add (.var 0) (.var 1)),
      .set 5 (.bin .add (.var 3) (.var 4))],.give [.var 5]⟩
    let fs := #[caller,pair,pair]
    do
      let p := Deep.transform fs budget
      for i in List.range 32 do
        let xs := [Word.cell [.num 1,.num i],.num 8,.cell [.num 3]]
        expect "ptr source" (showAnswer (run fs .empty 100 0 xs)) (toString (11+i))
        expect "ptr target" (showAnswer (run p.bodies .empty 500 p.start xs)) (toString (11+i))
    -- A deliberately incomplete table cannot be inferred from a trace
    -- of the source alone. An incomplete inventory must not change the answer.
    let other : Body := {pair with code := [], last := .give [.const 9,.const 9]}
    let q := Deep.transform #[caller,pair,other] budget 2
    expect "missing target" (showAnswer (run q.bodies .empty 500 q.start
      [.cell [.num 1,.num 0],.num 8,.cell [.num 3]])) "11"
  IO.println "joins, overwrites and closure inventories checked"

/-- Delete every incoming binding not requested by the backward scan.
Check non-final switches, overwritten destinations and a second call. -/
private def projected : IO Unit := do
  let f : Body := ⟨1,1,2,[.set 1 (.bin .add (.var 0) (.const 1))],.give [.var 1]⟩
  let fs := #[f]
  let env := Env.start [.num 10,.num 11,.num 12]
  let mut checks := 0
  for i in List.range 3 do
    for j in List.range 3 do
      for k in List.range 3 do
        for flag in [0,1] do
          let code := [Ins.switch (.const flag)
            [([.call [i] 0 [.var j]],[.var i]),([],[.var k])] [k],
            .call [j] 0 [.var k],.set 3 (.bin .add (.var i) (.var j))]
          for v in List.range 4 do
            let last := Last.switch (.const flag) [([],.give [.var v]),([],.give [.var 3])]
            let live := Deep.free (code,last)
            let small := env.filter (fun (x,_) => live.contains x)
            for d in [0,1,2,3,4,5,20] do
              let eval := fun r => showAnswer (runLast fs .empty d 0 (runAll fs .empty d r code) last)
              expect "projection" (eval small) (eval env)
              checks := checks + 1
  IO.println s!"{checks} projections checked"

/-- Alternate tail and suspended transfers, retaining the closure as data.
A wider unused function forces the final continuation to add padding. -/
private def transfers : IO Unit := do
  let node := fun (target mode : Nat) =>
    let dec := Ins.set 3 (.bin .sub (.var 1) (.const 1))
    let both := [Operand.var 0,.var 3]
    let back := Last.give [.var 0,.var 4]
    let branch : Deep.Block := match mode with
      | 0 => ([dec],.call target both)
      | 1 => ([dec],.callPtr (.var 0) [.var 3])
      | 2 => ([dec],.again both)
      | 3 => ([dec,.call [3,4] target both], back)
      | _ => ([dec,.callPtr [3,4] (.var 0) [.var 3]], back)
    Body.mk 2 2 5 [.set 2 (.bin .ne (.var 1) (.const 0))]
      (.switch (.var 2) [([],.give [.var 0,.var 1]),branch])
  let mut checks := 0
  for a in List.range 5 do
    for b in List.range 5 do
      let fs := #[node 1 a,node 0 b, Body.mk 0 3 0 [] (.give [.const 0,.const 0,.const 0])]
      for budget in [0,1,2,64] do
        let p := Deep.transform fs budget
        for n in [0,1,2,3,10] do
          let ptr := Word.cell [.num 1,.cell [.num 7]]
          let xs := [ptr,Word.num n]
          for got in [run fs .empty 200 0 xs, run p.bodies .empty 600 p.start xs] do
            unless (match got with
              | [.cell [.num 1,.cell [.num 7]],.num 0] => true
              | _ => false) do throw (IO.userError s!"transfer {a} {b} {budget} {n}")
          checks := checks + 1
  IO.println s!"{checks} transfers checked"

/-- Repeated arities, shared dispatch, and one emitted resume per body.
Check absolute indices, including the empty input table. -/
private def layout : IO Unit := do
  for size in List.range 9 do
    let fs := ((List.range size).map fun i =>
      Body.mk 1 (1+i%3) 2 [.callPtr [1] (.var 0) []] (.give (List.replicate (1+i%3) (.var 1)))).toArray
    let ns := min size 3
    let extra := if size == 0 then 0 else 1 + size
    for budget in [0,64] do
      let p := Deep.transform fs budget
      unless p.start == size*2 + ns + extra && p.bodies.size == p.start + size do
        throw (IO.userError "entry offset")
      for i in List.range size do
        let some slow := p.bodies[size+i]? | throw (IO.userError "missing deep body")
        let some stop := p.bodies[size*2+i%3]? | throw (IO.userError "missing halt")
        let some entry := p.bodies[p.start+i]? | throw (IO.userError "missing entry")
        let resume := size*2 + ns + 1 + i
        let some back := p.bodies[resume]? | throw (IO.userError "missing continuation")
        let some dispatch := p.bodies[size*2+ns]? | throw (IO.userError "missing dispatcher")
        let .call via _ := slow.last | throw (IO.userError "missing dispatch call")
        unless slow.params == 2 && stop.params == 2+i%3 &&
            reprStr entry == reprStr (Deep.entry budget i fs[i]!) &&
            p.frames.lookup resume == some 2 && back.params == 2 && back.code.length == 3 &&
            via == size*2+ns && dispatch.params == 2 do
          throw (IO.userError s!"table offsets {size} {i}")
  IO.println "18 table layouts checked"

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "need output path")
  compiledCases
  joins
  projected
  transfers
  layout
  -- Counterexamples to unrestricted statements about run.
  compare ⟨0,1,0,[],.give [.const 7]⟩ 2
  compare ⟨0,1,1,[.callPtr [0] (.const 0) []],.give [.const 7]⟩ 200
  let f := #[side 1 1,side 0 2]
  let p := Deep.transform f 0
  for i in List.range 41 do
    let answer := fun fs j => showAnswer (run fs .empty 5000 j [.num i])
    unless answer f 0 == toString (i+i/2) && answer p.bodies p.start == answer f 0 do
      throw (IO.userError s!"mutual at {i}")
  IO.FS.writeBinFile out (binary p.bodies [("mutual",p.start)] .empty p.frames)
  -- A fixed budget of 64 can overflow the machine stack before reaching
  -- the first continuation when each ordinary activation has 8192 locals.
  let wide : Body := ⟨1,1,8192,[.set 1 (.bin .ne (.var 0) (.const 0))],
    .switch (.var 1) [([], .give [.const 0]),
      ([.set 2 (.bin .sub (.var 0) (.const 1)), .call [3] 0 [.var 2],
        .set 8191 (.bin .add (.var 3) (.const 1))], .give [.var 8191])]⟩
  let q := Deep.transform #[wide]
  IO.FS.writeBinFile (out ++ ".wide") (binary q.bodies [("wide",q.start)] .empty q.frames)
