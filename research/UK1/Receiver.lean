import research.B61.Tests
import research.UK1.Boundary

/- Closed unary project experiment. Resolve one specific source selected
   by the recipient. Never load a sender's executable or list of closures. -/
namespace UK1.Receiver
open YutaLang.Rows
open Std.Internal.Parsec Std.Internal.Parsec.String

abbrev E := Except String
structure Request where
  origin : String
  src : String
  exports : List String
  deriving DecidableEq

-- This is a restricted public execution and observation API, not secrecy
-- against a caller inspecting source or the Lean representation.
structure View where
  run : String → String → E String
  replay : String → Node → E Node
  unfoldBody : String → E BodyTerm

private def assemble (r : Request) (transparent : List String) : E View := do
  let f ← parseRows r.src
  let (p,cs) ← inspectProject 256 f
  unless transparent.all r.exports.contains do throw "not public"
  let ops ← B61.link cs r.exports
  -- cs is topologically ordered by the receiver. Only a transitively
  -- closed subset can be unfolded. Execution may use opaque providers.
  let reveal := cs.foldl (fun (seen : List String) c =>
    if transparent.contains c.name && c.dependencies.all seen.contains then
      c.name :: seen else seen) []
  let visible := fun name => do
    unless r.exports.contains name do throw "hidden"
  return {
    run := fun name x => do
      visible name
      invoke 256 1024 p name x
    replay := fun name x => do
      visible name
      let some f := ops.lookup name | throw "missing"
      f x
    unfoldBody := fun name => do
      visible name
      unless transparent.contains name do throw "opaque"
      let c ← B61.find cs name
      -- Conservative rule. Bodies referring to private declarations
      -- cannot be exported together with a public unfolding permission.
      unless reveal.contains name do throw "opaque dependency"
      return c.body
  }

-- Transparency is set by the recipient, never read from the incoming pin.
def receive (expected incoming : Request) (transparent : List String) : E View :=
  if expected = incoming then assemble expected transparent else throw "wrong basis"

theorem acceptedOrigin {expected incoming : Request} {t : List String} {v : View}
    (h : receive expected incoming t = .ok v) :
    expected = incoming ∧ assemble expected t = .ok v := by
  unfold receive at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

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
end UK1.Receiver
