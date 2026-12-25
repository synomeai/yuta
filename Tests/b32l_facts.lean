import research.HoleCases
import research.HoleRules

open HoleSearch HoleSearch.Cases YutaCore YutaUsage YutaCheck

-- Export independent local tests and the B3.2k whole-term oracle. Unknown
-- conversion results remain explicit, never interpreted as a mismatch.
def code {α : Type} : Result α → String
  | .ok _ => "1"
  | .error .unknown => "?"
  | .error (.rejected _) => "0"

def facts {n : Nat} (label : String) (g : Ctx n) (b c : Mode) (a : Term n)
    (body : Term (n+1)) (ls rs : List (Term n)) (fuel : Nat) : IO Unit := do
  let sig := Term.sigma b c a body
  for x in ls do
    for y in rs do
      let l := (indexTerm fuel g x).bind (fill fuel b a)
      let r := (indexTerm fuel g y).bind (fill fuel c (inst body x))
      let budget := match l,r with
        | .ok u,.ok v => if Budget g (Plan.pack b c u.plan v.plan).demand then "1" else "0"
        | _,_ => "?"
      let full := code (check fuel g (.pack sig x y) sig)
      IO.println s!"pair {label} {code l}{code r}{budget}{full}"

open YutaLang YutaLang.LocalProof
def readLib : IO HoleRules.Library := do
  let src := fun f => IO.FS.readFile ("Examples/B31/Cells/" ++ f ++ ".yuta")
  return ⟨← src "Spec", ← src "Impl", ← src "Proof"⟩

def order : IO Unit := do
  let lib ← readLib
  let target ← IO.FS.readFile "Examples/B31/Order.yuta"
  let .ok task := prepare target lib.spec lib.impl lib.proof | throw (IO.userError "provider")
  let .order n enum claims := task.goal | throw (IO.userError "order")
  let slots := ["left","?","?","?","?","?"]
  let .ok ref := HoleRules.complete lib (some target) none slots | throw (IO.userError "oracle")
  IO.println s!"tried {ref.leaves.length}"
  for x in answers ref do IO.println ("answer " ++ String.intercalate " " x.path)
  let initial := matrix n (fun i j => i == j)
  let mut states := [initial]
  for slot in slots, i in [:slots.length] do
    let mut nextStates := []
    for m in states, j in [:states.length] do
      for s in task.lib.signatures do
        if slot != "?" && slot != s.fn then continue
        let rules := rulesFor task s.fn
        if s.input != task.sig.input || s.output != task.sig.output ||
            rules.isEmpty || !(rules.all permutes) then continue
        let dst := match YutaGen.Prove.recognize n enum rules with
          | none => initial
          | some p => propagate n m p
        let k := nextStates.idxOf dst
        if k == nextStates.length then nextStates := nextStates ++ [dst]
        IO.println s!"arc {i} {j} {s.fn} {k}"
    states := nextStates
  for m in states, j in [:states.length] do
    if claims.all (fun | (_, .permutation) => true | (_, .le a b) => readFact m a b) then
      IO.println s!"goal {j}"

def main : IO Unit := do
  let mut k := 0
  for a in allModes do
    for b in allModes do
      for x in allModes do
        for y in allModes do
          facts (toString k) (ctx a b) x y (.univ 0) (.univ 0) pool pool 1
          k := k+1
  for fuel in [:2] do
    facts s!"dep{fuel}" outer .index lin (.univ 1) (.var 0) [piTy,alias] [.var 0] fuel
  order
