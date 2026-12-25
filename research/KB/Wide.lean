import research.KB.Api
open YutaCore YutaUsage ModuleBoundary

namespace Wide
def slots : Nat → Interface
  | 0 => ModuleBoundary.empty
  | n+1 =>
    let prev := slots n
    ⟨prev.n+1,.bind prev.ctx (.pass .linear) (.univ 1),
      .bind prev.formed ⟨2,_,.univ,_,.refl,.refl⟩,
      .bind prev.valid trivial (by intro h; cases h)⟩

def suite (width : Nat) : IO Unit := do
  let a := slots width
  let perm : Sub a.n a.n := fun i => .var ⟨a.n-1-i.val,by omega⟩
  let .ok flip := certify 32 a a perm | throw (IO.userError "reverse failed")
  -- Both modes start with the same materialized primitive. Measure the
  -- intermediate representation only, not repeated reads of certify's output.
  let flip := KBApi.save flip
  let test (depth : Nat) (materialize : Bool) : IO Unit := do
    let start ← IO.monoNanosNow
    let mut reads := 0
    for j in [:8] do
      let mut f := ident a
      let mut parity := false
      for k in [:depth] do
        let b := (j+k)%3 != 0
        let g := chain f (if b then flip else ident a)
        f := if materialize then KBApi.save g else g
        parity := xor parity b
        let expected := if parity then flip else ident a
        for i in List.finRange a.n do
          unless f.term i == expected.term i && f.plan i == expected.plan i do
            throw (IO.userError "wrong replacement")
          reads := reads + 1
    let elapsed := (← IO.monoNanosNow)-start
    unless reads == width * depth * 8 do throw (IO.userError "read count")
    IO.println s!"KB23 {width} {depth} {materialize} {elapsed/1000}"

  for r in [:5] do
    for depth in [4,64] do
      test depth (r%2==0)
      test depth (r%2!=0)

#eval show IO Unit from do
  for width in [2,8,16] do suite width
end Wide
