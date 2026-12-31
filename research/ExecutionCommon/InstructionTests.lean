import GenerateTests
import Instructions

namespace Instructions.Tests
open UK2 Yuta.Memory Yuta.Memory.Model Generate Generate.Tests

def sample (m : YutaUsage.Grant) (use : Bool) : Option Program := do
  let k ← bitD
  let pair := Expr.pack (.sigma m .index bit A) (.intro "Bit" 0 []) U
  let body := if use then Expr.var 1 else .intro "Bit" 1 []
  let r ← generate k (.split pair bit body) bit
  return r.lower.program

#guard match sample linear true with
  | some p => plainProgram p && match fastRun (fun _ => true) p 7 with
    | .done [some b,none] (.ptr 0) => b.refs.isNone
    | _ => false
  | _ => false

-- A linear result can alias a reusable variable. Blind release loses the result.
#guard match sample reuse true with
  | some p => !plainProgram p && match run 4 (init p), run 7 (init p), fastRun (fun _ => true) p 7 with
    | .active f, .done [some b,none] (.ptr 0), .done [none,none] (.ptr 0) =>
      f.stack == [⟨linear,.ptr 0⟩,⟨reuse,.ptr 0⟩] && b.refs == some 1 &&
        match f.heap with
        | [some a,none] => a.refs == some 2
        | _ => false
    | _,_,_ => false
  | _ => false

-- The same reusable field is discarded without a load.
#guard match sample reuse false with
  | some p => !plainProgram p &&
    (List.range 8).all (fun n => (heapOf (run n (init p))).all fun x =>
      (x.bind (·.refs)).isNone) && match run 7 (init p) with
      | .done [none,none,some _] (.ptr 2) => true
      | _ => false
  | _ => false

#guard [0,1,2,5,16].all fun n => Id.run do
  let some k := natD | return false
  let some r := generate k (foldN n) nty | return false
  let p := r.lower.program
  let .done h (.ptr i) := fastRun (fun _ => true) p 4096 | return false
  let some (some b) := h[i]? | return false
  return plainProgram p && b.refs.isNone && (h.filterMap id).length == 1

end Instructions.Tests
