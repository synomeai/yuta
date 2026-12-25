import research.KB.Api
open KBApi YutaLang

def readEx (p : String) := IO.FS.readFile ("Examples/" ++ p ++ ".yuta")

def compareOne (pkg : Package) (sel : List String) (cache : List KBApi.Kernel.Hit)
    (fuel := 64) : IO (Option (List KBApi.Kernel.Hit × Nat)) := do
  let old := assemble fuel pkg sel
  let new := Verifier.verify fuel pkg sel cache
  match old,new with
  | .ok x,.ok (y,cs,hits) =>
    unless x.term == y.term && x.ty == y.ty && x.plan == y.plan do
      throw (IO.userError "accepted outputs disagree")
    return some (cs,hits)
  | .error e,.error f =>
    unless e == f do throw (IO.userError s!"different errors {e} / {f}")
    return none
  | .ok _, .error e | .error e,.ok _ => throw (IO.userError s!"different status {e}")

def loadCase (spec src name : String) : IO Package := do
  match Elaborator.prepare 64 spec src name with
  | .ok p => return p
  | .error e => throw (IO.userError e)

def bench (p : Package) (sel : List String) (cache : List KBApi.Kernel.Hit) : IO Unit := do
  for r in [:6] do
    for j in [:3] do
      let m := (r+j)%3
      let t ← IO.monoNanosNow
      let mut ok := 0
      for k in [:20] do
        let fuel := if k%2 == 0 then 64 else 65
        let result := if m == 0 then assemble fuel p sel
          else (Verifier.verify fuel p sel (if m == 1 then [] else cache)).map Prod.fst
        if result.isOk then ok := ok + 1
      let elapsed := (← IO.monoNanosNow) - t
      unless ok == 20 do throw (IO.userError "bench failed")
      if r > 0 then IO.println s!"KB26 {m} {elapsed/1000}"

#eval show IO Unit from do
  let s ← readEx "A4/Buffer"
  let d ← readEx "A4/Direct"
  let law ← readEx "A4/DirectLaw"
  let rebuild ← readEx "A4/Rebuild"
  let rl ← readEx "A4/RebuildLaw"
  let base ← loadCase s (d++law++rebuild++rl) "Buffer"
  let selected := ["Impl.Direct","Proof.DirectLaw"]
  let some (cache,0) ← compareOne base selected [] | throw (IO.userError "base failed")
  let some (_,2) ← compareOne base selected cache | throw (IO.userError "cache")
  let mut ok := 0
  let mut n := 0
  for sel in Solver.proposals base do
    if (← compareOne base sel cache).isSome then ok := ok+1
    n := n+1
  IO.println s!"bundles {ok}/{n}"
  unless ok == 2 && n == 16 do throw (IO.userError "selection")
  if (Elaborator.prepare 64 s (s++d++law) "Buffer").isOk then throw (IO.userError "Spec injection")
  -- A role error must actually reach the role check.
  let wrong ← loadCase s (d++law.replace "Proof " "Impl ") "Buffer"
  let .error why := Verifier.verify 64 wrong ["Impl.Direct","Impl.DirectLaw"] cache
    | throw (IO.userError "role unexpectedly accepted")
  unless why.contains "wrong role" do throw (IO.userError why)
  -- Changing only the specification must invalidate the specialized proof type.
  let altered ← loadCase (s.replace "Cells, U0, right" "Cells, left, right") (d++law) "Buffer"
  if (← compareOne altered selected cache).isSome then throw (IO.userError "stale law")
  let variants := [
    ("rename",d.replace "whole:" "fresh:",law,true),
    ("id",d.replace "pack(Cells, U0, right)" "pack(Cells, left, right)",law,false),
    ("bad dependency",d,law.replace " for Impl.Direct" "",false),
    ("wrong provider name",d,law.replace "Proof " "Impl ",false),
    ("missing proof",d,"",false),
    ("change impl",rebuild.replace "Rebuild" "Direct",law,true),
    ("wrong linear",d.replace "U0, right" "U0, left",law,false)]
  for (label,impl,proof,expect) in variants do
    let p ← loadCase s (impl++proof) "Buffer"
    let sel := if label == "missing proof" then ["Impl.Direct"] else selected
    let res ← compareOne p sel cache
    IO.println s!"{label}: {res.map Prod.snd}"
    if label == "rename" then unless res.map Prod.snd == some 2 do throw (IO.userError label)
    if label == "change impl" then unless res.map Prod.snd == some 0 do throw (IO.userError label)
    unless res.isSome == expect do throw (IO.userError label)
  let compose ← readEx "A4/Compose"
  let ops ← readEx "A4/Operations"
  let proof ← readEx "A4/RoundTrip"
  let cs := ["Impl.First","Impl.Second","Proof.Together"]
  let mut prior := []
  for (label,src,expected) in [("compose",ops,some 0),
      ("beta",ops.replace "{ a }" "{ (lam linear v: U1. v)(a) }",some 1),
      ("repeat",ops.replace "{ a }" "{ (lam linear v: U1. v)(a) }",some 3)] do
    let p ← loadCase compose (src++proof) "Compose"
    let res ← compareOne p cs prior
    IO.println s!"{label}: {res.map Prod.snd}"
    unless res.map Prod.snd == expected do throw (IO.userError label)
    prior := (res.map Prod.fst).getD []
  let bad ← loadCase s ((d.replace "pack(Cells, U0, right)" "pack(Cells, left, right)")++law) "Buffer"
  let .error mismatch := Verifier.verify 64 bad selected cache | throw (IO.userError "expected mismatch")
  IO.println s!"bad proof: {mismatch}"
  unless mismatch.contains "mismatch" do throw (IO.userError mismatch)
  let ds ← match resolve base selected with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let component ← match ModuleBoundary.certify 64 ModuleBoundary.empty
      (ModuleBoundary.publicFace base.spec.client) (YutaLink.images ds) with
    | .ok f => pure f
    | .error e => throw (IO.userError (reprStr e))
  let _closed := (KBApi.save component).fill base.spec.client.checked
  let .ok out := assemble 64 base selected | throw (IO.userError "baseline")
  unless out.term == YutaCore.sub component.term base.spec.client.entry &&
         out.ty == YutaCore.sub component.term base.spec.client.expected &&
         out.plan == base.spec.client.plan.replace component.plan do
    throw (IO.userError "component projection disagrees")
  let some (c65,0) ← compareOne base selected cache 65 | throw (IO.userError "fuel")
  bench base selected (cache++c65)
