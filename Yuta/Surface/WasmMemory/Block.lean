import Yuta.Surface.PoolSyntax
namespace Surface.Wasm.Memory.Path

theorem arm_ok {p : Ins → Bool} {cs : List (List Ins × List Operand)} {b}
    (ok : armsOK p cs = true) (mem : b ∈ cs) : blockOK p b.1 = true := by
  induction cs with
  | nil => cases mem
  | cons pair cs ih =>
    rw [armsOK,Bool.and_eq_true] at ok
    exact (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ ok.1) (ih ok.2)

-- Checking an instruction prefix consumes one unit per instruction.
-- Nested switch arms are checked by blockOK, without charging the suffix.
def ChecksBlocks (p : Ins → Bool) (scan : Nat → List Task → Bool) :=
  ∀ (code : List Ins) fuel rest, scan (fuel + code.length) (code.map Task.ins ++ rest) =
    (blockOK p code && scan fuel rest)

theorem checksBlocks_of_singleton {p : Ins → Bool} {scan : Nat → List Task → Bool}
    (one : ∀ i n l, scan (n+1) (.ins i :: l) = (blockOK p [i] && scan n l)) :
    ChecksBlocks p scan := by
  intro code fuel rest
  induction code with
  | nil => simp [blockOK]
  | cons i code ih =>
    rw [List.length_cons,Nat.add_succ,List.map_cons,List.cons_append,one,ih]
    cases i <;> simp [blockOK,Bool.and_assoc]

theorem ChecksBlocks.arm {p : Ins → Bool} {scan : Nat → List Task → Bool}
    (law : ChecksBlocks p scan) {cs : List (List Ins × List Operand)} {j fuel : Nat}
    {code : List Ins} {ys : List Operand} {rest : List Task}
    (ok : armsOK p cs = true) (hit : cs[j]? = some (code,ys)) (tail : scan fuel rest = true) :
    scan (fuel + code.length) (code.map Task.ins ++ rest) = true := by
  have accepted : blockOK p code = true := arm_ok ok (List.mem_of_getElem? hit)
  rw [law,accepted,tail]; rfl

end Surface.Wasm.Memory.Path
