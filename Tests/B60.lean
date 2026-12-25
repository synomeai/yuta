import YutaLang.Laws

-- External acceptance test only. Both paths use the same sources, only one takes a Proof.
-- Reference state: FIFO contents in logical order, plus the physical read index.
namespace B60
def pages := ["A","B","C"]
def render (head : Nat) (xs : List String) : String :=
  match xs with
  | [] => s!"Empty{head}"
  | [a] => s!"One{head}({a})"
  | [a,b] => if head == 0 then s!"Full0({a}, {b})" else s!"Full1({b}, {a})"
  | _ => "out-of-domain"

def compare (p : YutaLang.Rows.Project) (req want : String) : Except String Unit := do
  let got ← YutaLang.Rows.invoke 256 65536 p "step" req
  unless got == want do throw s!"{req} returned {got}, expected {want}"

def transitionsWith (check : String → String → Except String Unit) : Except String Nat := do
  let mut count := 0
  let words := [[]] ++ pages.map (fun x => [x]) ++
    pages.flatMap (fun x => pages.map fun y => [x,y])
  for head in [0,1] do
    for xs in words do
      let q := render head xs
      for x in pages do
        let expected := if xs.length == 2 then s!"Busy({q}, {x})"
                        else s!"Stored({render head (xs ++ [x])})"
        check s!"Push({q}, {x})" expected
        count := count + 1
      let expected := match xs with
        | [] => s!"Vacant({q})"
        | x::ys => s!"Taken({render (1-head) ys}, {x})"
      check s!"Pop({q})" expected
      count := count + 1
  unless count == 104 do throw "incomplete coverage"
  return count

def transitions (p : YutaLang.Rows.Project) := transitionsWith (compare p)

def test (spec impl proof : String) : Except String Nat := do
  let (_,p) ← YutaLang.Laws.verify spec impl proof
  let .verified _ auto ← YutaLang.Laws.verifyAuto spec impl | throw "unresolved automatic verification"
  let count ← transitions p
  unless (← transitions auto) == count do throw "coverage differs"
  let reversed := impl.replace "Taken(One0(a), b)" "Taken(One0(b), a)"
  let duplicated := impl.replace "Busy(Full0(a, b), x)" "Busy(Full0(a, b), b)"
  let missing := proof.replace "fn take1 { fields Pop(Full1(a, b)); }" ""
  unless reversed != impl && duplicated != impl && missing != proof do throw "mutation mismatch"
  for (code,cert) in [(reversed,proof),(duplicated,proof),(impl,missing)] do
    if (YutaLang.Laws.verify spec code cert).isOk then throw "accepted mutation"
  return count
end B60

def main : IO Unit := do
  let read := fun name => IO.FS.readFile ("Examples/B60/" ++ name ++ ".yuta")
  for dir in ["B60","B61"] do
    let impl ← IO.FS.readFile ("Examples/" ++ dir ++ "/Impl.yuta")
    match B60.test (← read "Spec") impl (← read "Proof") with
    | .ok n => IO.println s!"{dir} passed {n} transitions per proof mode and 3 negative checks"
    | .error e => throw (IO.userError e)
