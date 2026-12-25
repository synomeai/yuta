import YutaLang.Resolve
import Tests.Link

namespace YutaLang.Tests
open YutaCore YutaUsage

def buffer := include_str "../Examples/A4/Buffer.yuta"
def direct := include_str "../Examples/A4/Direct.yuta"
def rebuild := include_str "../Examples/A4/Rebuild.yuta"
def law := include_str "../Examples/A4/DirectLaw.yuta"
def otherLaw := include_str "../Examples/A4/RebuildLaw.yuta"
def allFiles := [buffer,direct,rebuild,law,otherLaw]

def readFiles (ss : List String) (target := "Buffer") (fuel := 5) : E Package := do
  let bs ← ss.mapM parse
  load fuel bs.flatten target

def run (ss : List String) (choices : List String) (target := "Buffer") (fuel := 5) : E Output := do
  assemble fuel (← readFiles ss target fuel) choices

def checkFailure (r : E Output) (why : String) : Bool :=
  match r with
  | .ok _ => false
  | .error e => e.contains why

def first := ["Impl.Direct","Proof.DirectLaw"]
def second := ["Impl.Rebuild","Proof.RebuildLaw"]

-- Compare generated terms, types, modes and plans with the independently
-- hand-written A3 client, and recheck the complete product with A2.
def matchesCore (ss selected : List String) (op ev : Nat) : Bool := Id.run do
  let .ok out := run ss selected | return false
  let .ok x := YutaLink.Tests.client | return false
  let .ok p := YutaLink.link 5 x YutaLink.Tests.registry
    (YutaLink.Tests.choose op ev) YutaLink.Tests.empty | return false
  let .ok q := YutaCheck.check 8 .nil out.term out.ty | return false
  return out.term == p.entry && out.ty == p.expected && out.plan == p.plan && q == p.plan

#guard matchesCore [buffer,direct,law] first 10 20
#guard matchesCore allFiles.reverse first.reverse 10 20
#guard matchesCore [otherLaw,buffer,rebuild] second 13 28
#guard matchesCore [String.intercalate "\n" allFiles] second 13 28
#guard (readFiles [buffer]).toOption.isSome
#guard (run [include_str "../Examples/A4/Identity.yuta", include_str "../Examples/A4/Math.yuta"]
  ["Proof.Reflexive"] "Identity").toOption.isSome
#guard (run [include_str "../Examples/A4/RoundTrip.yuta", include_str "../Examples/A4/Operations.yuta",
  include_str "../Examples/A4/Compose.yuta"] ["Proof.Together","Impl.First","Impl.Second"] "Compose").toOption.isSome

#guard checkFailure (run allFiles ["Impl.Rebuild","Proof.DirectLaw"]) "needs Impl.Direct"
#guard checkFailure (run allFiles ["Impl.Direct","Impl.Rebuild","Proof.DirectLaw"]) "exactly one"
#guard checkFailure (run allFiles ["Impl.Direct"]) "writeLeft"
#guard checkFailure (run allFiles (first ++ first)) "duplicate selection"
#guard checkFailure (run (direct::allFiles) first) "duplicate block"
#guard checkFailure (run allFiles first "Buffer" 0) "unknown"
#guard checkFailure (run [buffer,direct,law.replace "for Impl.Direct" ""] first) "undeclared dependency"
#guard checkFailure (run [buffer,direct,law.replace "Proof" "Impl"] ["Impl.Direct","Impl.DirectLaw"]) "wrong role"
#guard checkFailure (run [buffer,direct.replace "U0" "secret",law] first) "unknown name"
#guard checkFailure (run [buffer,direct.replace "U0" "edit",law] first) "cyclic"
#guard checkFailure (run [buffer,"Impl Direct : Spec.Buffer { fn edit(input) { input } }",law] first) "mismatch"
#guard checkFailure (run [buffer,direct.replace "right))" "left))",law] first) "mismatch"
#guard checkFailure (run [buffer,direct.replace "U0, right" "U0, (lam linear unused: U1. right)(left)",law]
  first) "binder"
#guard checkFailure (run [buffer,direct.replace "edit(input)" "edit(input, input)",law] first) "parameter"
#guard (parse "fn stray(x) { x }").toOption.isNone
#guard (parse "Spec S { fn erase f: U0; } garbage").toOption.isNone
#guard (parse "Impl I { fn x { U0 } }").toOption.isNone

end YutaLang.Tests
