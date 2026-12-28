import Tests.SourceProof.Meaning
import Yuta.Surface.Compile
import Yuta.Surface.Link

open Surface Wasm

-- Evaluate the parsed arm shapes for arbitrary predecessors. In particular
-- this does not require allocating 2^63 unary nodes to justify the test.
theorem two_more (all : List Surface.Module) (k : Meaning.Val) (a b c d e f g : Pos) :
    Meaning.applyAt all 20 (.fn "Switch" [] ["n"]
      (.cases a (.name b "n" []) "" [(.ctor c "0" [],.name d "Zero" []),
        (.ctor e "S" [.var f "k"],.name g "More" [])])) [.con "S" [k]] =
    some (.con "More" []) := by with_unfolding_all rfl

theorem three_more (all : List Surface.Module) (k : Meaning.Val) (a b c d e f g h i : Pos) :
    Meaning.applyAt all 20 (.fn "Switch" [] ["n"]
      (.cases a (.name b "n" []) "" [(.ctor c "0" [],.name d "Zero" []),
        (.ctor e "1" [],.name f "One" []),(.ctor g "H" [.var h "k"],.name i "More" [])]))
      [.con "H" [k]] = some (.con "More" []) := by with_unfolding_all rfl

namespace ArmTest
-- Vary the number of alternatives independently of the number of tags.
def probe (arms : Nat) (divide : Bool) : Fn :=
  let a : List Ins × List Operand := ([],[.const 0])
  let l := Ins.set 3 (.load (.var 1) 8)
  let cs := (List.range arms).map fun j => if j == 1 then ([l],[.var 3]) else a
  let code := [Ins.set 0 (.make [.const 1,.const 7] (some "T")), .set 1 (.make [.const 2,.var 0,.const 9] (some "T")),
    .set 2 (.tag (.var 1)), .switch (.var 2) cs [4],
    .switch (.var 2) [a,a,([.set 5 (.load (.var 1) 8),.set 6 (.tag (.var 5))],[.var 6])] [7],
    .set 8 (.tag (.var 4))]
  ⟨0,3,10,code ++ (if divide then [.set 9 (.bin .div (.const 1) (.var 8))] else []),
    [.var 7,.var (if divide then 9 else 8),.const 0]⟩


def check (out : String) : IO Unit := do
  -- A data match binds one declared row per arm. Short and surplus tables
  -- are not typed matches, even if some fields happen to have equal width.
  let ts : Pool.Types := {}
  let facts : Pool.Facts := {opened := [(1,0,[[],[none],[none]])]}
  unless (Pool.arm ts facts (.var 1) 3 2).toOption.isSome do throw (IO.userError "arm")
  for n in [1,2,4] do
    unless (Pool.arm ts facts (.var 1) n 0).toOption.isNone do throw (IO.userError "arity")
  unless (Pool.rename ts {} [2,2] [.const 1,.var 1]).toOption.isNone do
    throw (IO.userError "duplicate join")
  for row in [[none,some "T"],[some "T",none]] do
    unless (Pool.scan {fns := #[some ⟨[],row⟩]} {} (.call [0,0] 0 [])).toOption.isNone do
      throw (IO.userError "duplicate result")
  for i in [Ins.call [0,0] 0 [], .callPtr [0,0] (.const 0) [],
            .switch (.const 0) [([],[.const 0,.const 1])] [0,0]] do
    if Deep.Check.locals ⟨0,1,1,[i],.give [.var 0]⟩ then throw (IO.userError "duplicate destination")
  for arms in [1:5] do
    for divide in [false,true] do
      let fs := Rows.finish #[probe arms divide] .empty
      let info : IR.Info := {sig := {role := .entry, result := [.num,.num,.data "T" true]}}
      let r ← IO.ofExcept (Pool.specialize fs [("probe",0)] #[info]
        [("T",[[],[.num],[.data "T" true,.num]])])
      unless r.plans[0]?.join.isNone do throw (IO.userError "untyped ownership")
      let plans := r.plans
      let path := s!"{out}-{arms}-{divide}"
      IO.FS.writeBinFile (path ++ "-plain") (binary fs [("probe",0)] .empty)
      IO.FS.writeBinFile (path ++ "-pool") (binary fs [("probe",0)] .empty [] (fun _ => false) plans)
end ArmTest

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "need output path")
  ArmTest.check out
  -- Direct tests of both instruction forms. Overwriting a byte selector
  -- must invalidate the narrow bound, even in a three-way branch.
  let arms : List (List Ins × List Operand) :=
    [([],[.const 0]),([],[.const 1]),([],[.const 2])]
  let byte := Ins.set 1 (.load8 (.const (dataStart 0)) 0)
  let wide := Ins.set 1 (.bin .add (.var 0) (.const 0))
  let read := Ins.switch (.var 1) arms [2]
  let end_ := Last.switch (.var 1) (arms.map fun (c,xs) => (c,.give xs))
  let fs := #[Body.mk 1 1 3 [byte,read] (.give [.var 2]),
    Body.mk 1 1 3 [byte,wide,read] (.give [.var 2]),
    Body.mk 1 1 3 [byte] end_,Body.mk 1 1 3 [byte,wide] end_]
  let data : Tables := ⟨dataStart 0,ByteArray.mk #[255]⟩
  for i in List.range 4 do
    let [.num 2] := run fs data 20 i [.num (2^32)] | throw (IO.userError "switch bounds")
  IO.FS.writeBinFile out (binary fs [("byte",0),("wide",1),("lastByte",2),("lastWide",3)] data)
  let path := "Tests/Host/Switch.yuta"
  let all ← IO.ofExcept (Surface.parse path (← IO.FS.readFile path))
  let b := release (← IO.ofExcept (certify build all))
  let w ← IO.ofExcept (Compile.world b.world)
  for (name,n) in [("two",2),("three",3)] do
    let some f := Meaning.evalAt all 20 "Switch" [] (.name {} name [])
      | throw (IO.userError name)
    let (_,s) ← IO.ofExcept (((Compile.exported ["Switch." ++ name]).run w).run {})
    let tables : Tables := ⟨w.dataStart,s.data⟩
    let fs := Rows.finish s.fns tables s.infos s.layouts
    for x in [0,1,2,3,2^32-1,2^32,2^32+1,2^63,2^64-1] do
      -- Only the outer constructor is inspected. The field is unused.
      let v := if x < n-1 then Meaning.Val.con (toString x) []
        else .con (if n == 2 then "S" else "H") [.con "0" []]
      let some (.con result []) := Meaning.applyAt all 20 f [v]
        | throw (IO.userError s!"Meaning {name} {x}")
      let j := match run fs tables 100 0 [.num x] with | [.num i] => toString i | _ => "stopped"
      IO.println s!"{name} {x} {result} {j}"
