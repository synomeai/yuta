import research.B61.Tests
import research.UK1.Boundary

/- Closed unary project experiment. Resolve one specific source selected
   by the recipient. Never load a sender's executable or list of closures. -/
namespace UK1.Receiver
open YutaLang.Rows
open Std.Internal.Parsec Std.Internal.Parsec.String

abbrev E := Except String
abbrev Request := SourcePin

-- This is a restricted public execution and observation API, not secrecy
-- against a caller inspecting source or the Lean representation.
structure View where
  run : String → String → E String
  replay : String → Node → E Node
  unfoldBody : String → E BodyTerm

private def symbolic (c : Construction) (deps : B61.Env) : E B61.Op := do
  let go ← B61.replay c deps c.body
  return fun x => go 256 x [x] []

def receive (expected incoming : Request) (transparent : List String) : E View := do
  let (p,ops) ← receiveProject 256 expected incoming transparent symbolic
  let visible := fun name => do
    let some op := ops.lookup name | throw "hidden"
    return op
  return {
    run := fun name x => do
      let _ ← visible name
      invoke 256 1024 p name x
    replay := fun name x => do
      (← visible name).value x
    unfoldBody := fun name => do
      let op ← visible name
      unless transparent.contains name do throw "opaque"
      let some body := op.unfolding | throw "opaque dependency"
      return body
  }

theorem acceptedOrigin {expected incoming : Request} {t : List String} {v : View}
    (h : receive expected incoming t = .ok v) :
    expected = incoming ∧ receive expected expected t = .ok v := by
  have eq : expected = incoming := by
    cases he : receiveProject 256 expected incoming t symbolic with
    | error e => simp [receive, he, bind, Except.bind] at h
    | ok p => exact receiveProject_pin he
  exact ⟨eq,eq ▸ h⟩

-- Equality of the construction, not extensional equality of independent
-- implementations or a general simulation of replay by VM evaluation.
theorem fixed {r a b : Request} {t : List String} {u v : View}
    (hu : receive r a t = .ok u) (hv : receive r b t = .ok v) :
    a = b ∧ u = v := by
  have ⟨x,px⟩ := acceptedOrigin hu
  have ⟨y,py⟩ := acceptedOrigin hv
  exact ⟨x.symm.trans y,Except.ok.inj (px.symm.trans py)⟩

def agree (v : View) (name x want : String) : E Unit := do
  let actual ← v.run name x
  let symbolic ← v.replay name (← B61.read x)
  unless (← B61.read actual) == symbolic && symbolic == (← B61.read want) do
    throw s!"mismatch: {name}({x})"

def original : Request := ⟨"unit1",B61.natural,["oddNumber"]⟩
def changed : Request :=
  {original with src := B61.natural.replace "Succ(Succ(doubled))" "Succ(doubled)"}
def equivalent : Request :=
  {original with src := B61.natural.replace "Succ(Succ(doubled))" "increment(increment(doubled))"}

def test : E Unit := do
  for other in [changed,equivalent,{original with origin := "unit2"},
      {original with exports := ["twice","oddNumber"]}] do
    let .error "wrong basis" := receive original other [] | throw "stale entry"
  let old ← receive original original []
  let new ← receive changed changed []
  let alt ← receive equivalent equivalent []
  for v in [old,new,alt] do
    let .error "hidden" := v.run "twice" "Zero" | throw "runtime leak"
    let .error "hidden" := v.replay "twice" (.call "Zero" []) | throw "replay leak"
    let .error "opaque" := v.unfoldBody "oddNumber" | throw "definition leak"
  let limited ← receive original original ["oddNumber"]
  let .error "opaque dependency" := limited.unfoldBody "oddNumber" | throw "private reference"
  let extended := {original with exports := ["increment","twice","oddNumber"]}
  let full ← receive extended extended extended.exports
  let _ ← full.unfoldBody "oddNumber"
  let .error "not public" := receive original original ["twice"] | throw "hidden definition"
  let indirect := {extended with src := equivalent.src.replace "increment(twice(n))" "twice(n)"}
  let top ← receive indirect indirect ["oddNumber","twice"]
  let .error "opaque dependency" := top.unfoldBody "twice" | throw "transitive leak"
  let .error "opaque dependency" := top.unfoldBody "oddNumber" | throw "transitive root"
  let mut x := "Zero"
  let mut doubled := "Zero"
  for _ in [:5] do
    agree old "oddNumber" x s!"Succ({doubled})"
    agree alt "oddNumber" x s!"Succ({doubled})"
    agree new "oddNumber" x s!"Succ({x})"
    x := s!"Succ({x})"
    doubled := s!"Succ(Succ({doubled}))"
  -- Ensure a checked private definition cannot refer back to its client.
  let cycle := {original with src := original.src.replace "Succ(Succ(doubled))" "oddNumber(doubled)"}
  let .error e := receive cycle cycle [] | throw "cycle"
  unless e.contains "cyclic dependencies" do throw e
  let bad := {original with src := original.src.replace "Succ(Succ(doubled))" "Zero"}
  if (receive bad bad []).isOk then throw "unchecked private body"

#guard test.isOk

-- Actual Impl-local declarations. No export list, spelling change or
-- same-shaped replacement can grant a private capability to the client.
def closedSource := "Spec S {
  inductive Bit { O; I; }
  inductive Flag { No; Yes; }
  inductive Box(T) { Put(T); }
  fn reuse entry(linear x: Bit): Bit;
}
Impl Library : Spec.S {
  fn entry(x) { mid(x) }
  fn reuse mid(linear y: Bit): Bit { last(y) }
  fn reuse last(linear z: Bit): Bit { case z { O => I; I => O; } }
  fn reuse spare(linear b: Box(Flag)): Box(Flag) { b }
}"

def privateTest : E Unit := do
  let r : Request := ⟨"lib",closedSource,["entry"]⟩
  let v ← receive r r ["entry"]
  agree v "entry" "O" "I"
  let .error "opaque dependency" := v.unfoldBody "entry" | throw "transitive exposure"
  for name in ["mid","last","spare"] do
    let fake := {r with exports := [name]}
    let .error "not public" := receive fake fake [] | throw "private export"
    if (v.run name "O").isOk || (v.replay name (.call "O" [])).isOk then throw "private call"
  let other := {r with src := closedSource.replace "O => I" "O => O"}
  let .error "wrong basis" := receive r other [] | throw "stale body"
  agree (← receive other other []) "entry" "O" "O"
  let ty := {r with src := closedSource.replace "No; Yes;" "Yes; No;"}
  let .error "wrong basis" := receive r ty [] | throw "stale type dependency"
  let (p,cs) ← inspectProject 256 (← parseRows r.src)
  unless p.library.map Prod.fst == ["entry"] && cs.length == 4 do throw "exports"
  let spare ← B61.find cs "spare"
  unless spare.stage.dom.arg.map (·.name) == some "Flag" do throw "lost parameter"
  let bit := Node.call "Bit" []
  if (p.attach "S" ⟨"client",bit,bit⟩ "x" ["mid"]).isOk then throw "private link"
  if (p.attach "Other" ⟨"client",bit,bit⟩ "x" ["entry"]).isOk then throw "foreign owner"
  let q ← p.attach "S" ⟨"last",bit,bit⟩ "x" ["entry","entry"]
  unless (← invoke 256 64 q "last" "O") == "O" &&
         (← invoke 256 64 q "entry" "O") == "I" do throw "client rebound hidden provider"

#guard privateTest.isOk
end UK1.Receiver
