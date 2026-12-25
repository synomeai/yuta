import YutaLang.Thread
import YutaLang.Replay

namespace B62Test
open YutaLang YutaLang.Thread

-- Reference model stores only logical order and head; physical slots are
-- reconstructed solely for comparison at the public boundary.
structure Model where
  head : Bool
  pages : List String
  events : List String := []

def state (m : Model) : String :=
  match m.pages with
  | [] => if m.head then "Empty1" else "Empty0"
  | [a] => if m.head then s!"One1({a})" else s!"One0({a})"
  | [a,b] => if m.head then s!"Full1({b}, {a})" else s!"Full0({a}, {b})"
  | _ => "overflow"

def pop (m : Model) : Model :=
  match m.pages with
  | [] => {m with events := m.events ++ ["Vacant"]}
  | x::xs => ⟨!m.head,xs,m.events ++ [s!"Taken({x})"]⟩

def push (m : Model) (x : String) : Model :=
  {m with pages := m.pages ++ [x],events := m.events ++ ["Stored"]}

def update (retry : Bool) (m : Model) (x : String) : Model :=
  if x == "-" then pop m
  else if m.pages.length < 2 then push m x
  else if retry then push (pop {m with events := m.events ++ ["Handled(Busy)"]}) x
  else {m with events := m.events ++ [s!"Busy({x})"]}

def pages := ["A","B","C"]
def words (keys : List String) : Nat → List (List String)
  | 0 => [[]]
  | n+1 => (words keys n).flatMap fun xs => keys.map (·::xs)

def batch (args : List String) := "Batch(" ++ String.intercalate ", " args ++ ")"
def driver {p} (ds : List (Driver p)) (retry : Bool) : E (Driver p) := do
  let name := if retry then "retry" else "run"
  let some d := ds.find? (·.name == name) | throw "missing driver"
  return d

def suite (f : Rows.File) : E Nat := do
  let ⟨_,a⟩ ← Thread.compile f
  let mut count := 0
  for retry in [false,true] do
    let d ← driver a retry
    for head in [false,true] do
      for xs in (List.range 3).flatMap (words pages) do
        let m : Model := ⟨head,xs,[]⟩
        for ops in (List.range 5).flatMap (words ("-"::pages)) do
          let source := batch (state m :: ops.map fun x => if x == "-" then "Pop" else s!"Push({x})")
          let endState := ops.foldl (update retry) m
          let want := batch (state endState :: endState.events)
          let result ← invoke d source
          unless result == want do
            throw s!"{d.name} {source}: {result} expected {want}"
          count := count+1
  return count

-- Test encodings are kept outside the language and the implementation.
def initial (m : Model) : String :=
  let label := if m.head then "1" else "0"
  match m.pages with
  | [] => "E" ++ label
  | [a] => s!"O{label}({a})"
  | [a,b] => if m.head then s!"F1({b},{a})" else s!"F0({a},{b})"
  | _ => "invalid"

def history (m : Model) (ops : List String) : String :=
  ops.foldl (fun prev x => if x == "-" then s!"Get({prev})" else s!"Put({prev},{x})") (initial m)

def result (m : Model) : String :=
  let log := m.events.foldl (fun h e =>
    if e == "Stored" then s!"Saved({h})"
    else if e == "Vacant" then s!"Miss({h})"
    else if e == "Handled(Busy)" then s!"Retried({h})"
    else if e.startsWith "Busy(" then s!"Refused({h}, {(e.drop 5).toString}"
    else s!"Read({h}, {(e.drop 6).toString}") "Nil"
  s!"End({state m}, {log})"

-- The same behaviour written as ordinary folds, without the notation.
def library (f : Rows.File) (depth : Nat) : E Nat := do
  let p ← UK35.Bridge.compile f
  let mut count := 0
  for retry in [false,true] do
    let op ← UK4.prepare p (if retry then "retry" else "run")
    for head in [false,true] do
      for xs in (List.range 3).flatMap (words pages) do
        let m : Model := ⟨head,xs,[]⟩
        for ops in (List.range (depth+1)).flatMap (words ("-"::pages)) do
          let after := ops.foldl (update retry) m
          let actual ← UK4.Agreement.direct op (history m ops)
          unless actual == result after do
            throw s!"{history m ops}: {actual} expected {result after}"
          count := count + 1
  return count

end B62Test

def main (args : List String) : IO Unit := do
  let f ← IO.ofExcept (YutaLang.Rows.parseRows (← IO.FS.readFile "Examples/B62/Ring.yuta"))
  if let ["library",n] := args then
    let g ← IO.ofExcept (YutaLang.Rows.parseRows (← IO.FS.readFile "Examples/B62Lib/History.yuta"))
    let some depth := n.toNat? | throw (IO.userError "expected depth")
    IO.println s!"{← IO.ofExcept (B62Test.library g depth)} histories checked against library"
    return
  IO.println s!"{← IO.ofExcept (B62Test.suite f)} histories checked"
