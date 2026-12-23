import research.B62.Direct

namespace B62Test
open YutaLang YutaLang.Thread B62.Direct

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
def driver (ds : List Driver) (retry : Bool) : E Driver := do
  let name := if retry then "retry" else "run"
  let some d := ds.find? (·.name == name) | throw "missing driver"
  return d

def suite (f : Rows.File) : E Nat := do
  let (_,a) ← Thread.compile f
  let (_,b) ← Thread.compileWith f fun _ => primitive (canonical 1)
  let mut count := 0
  for retry in [false,true] do
    let d ← driver a retry
    let p ← driver b retry
    for head in [false,true] do
      for xs in (List.range 3).flatMap (words pages) do
        let m : Model := ⟨head,xs,[]⟩
        for ops in (List.range 5).flatMap (words ("-"::pages)) do
          let source := batch (state m :: ops.map fun x => if x == "-" then "Pop" else s!"Push({x})")
          let endState := ops.foldl (update retry) m
          let want := batch (state endState :: endState.events)
          let result ← invoke d source
          let result' ← invokeDirect p source
          unless result == want && result' == want do
            throw s!"{d.name} {source}: {result} / {result'} expected {want}"
          count := count+1
  let d ← driver a true
  unless (invoke d "Batch(Full0(A,B),Push(C))" 4).isOk &&
      !(invoke d "Batch(Full0(A,B),Push(C))" 3).isOk do
    throw "unexpected call budget across reaction"
  return count

end B62Test

def main : IO Unit := do
  let f ← IO.ofExcept (YutaLang.Rows.parseRows (← IO.FS.readFile "Examples/B62/Ring.yuta"))
  IO.println s!"{← IO.ofExcept (B62Test.suite f)} histories checked on both paths"
