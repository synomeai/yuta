import K11.Linker

/- Experimental driver for a fixed, independently supplied obligation.
   Use the same parsed declaration in K11 and the local transparent scope.
   No implicit lookup of a proof by name and no unfolding of public imports. -/
namespace Yuta.K11.VerifiedBuffer
open K10 K10.Z

def spec := include_str "../Examples/VerifiedBuffer/Spec.yuta"
def proof := include_str "../Examples/VerifiedBuffer/Proof.yuta"
def model := include_str "../Examples/VerifiedBuffer/Model.yuta"
def replaceSrc := include_str "../Examples/VerifiedBuffer/Replace.yuta"
def state := include_str "../Examples/VerifiedBuffer/StateSpec.yuta"
def proof2 := (include_str "../Examples/VerifiedBuffer/Specialize.yuta") ++
  (include_str "../Examples/VerifiedBuffer/StateProof.yuta")
def entry := include_str "../Examples/VerifiedBuffer/Run.yuta"
def direct := include_str "../Examples/Environment/WriteLeft.yuta"
def splitSrc := include_str "../Examples/Environment/WriteSplit.yuta"

def singleDecl (role label src : String) : Except String (Self.DeclF Mode) := do
  unless src.trimAsciiStart.startsWith role do throw s!"expected {role}"
  let [d] ← Z.parse.run src | throw s!"expected only {label}"
  unless d.label == label do throw s!"expected {label}"
  return d

def definitions (headImpl := replaceSrc) : Except String Defs := do
  let ds ← Z.load (spec ++ model) [] .formation
  let ds ← Z.load headImpl ds
  Z.load state ds .formation

def link (ds : Defs) (impl evidence : String) (runner := entry) : Except String Defs := do
  let edit ← singleDecl "Impl" "edit" impl
  let cert ← singleDecl "Proof" "correct" evidence
  let .app (.ref "WriteLeft") (.ref "edit") := cert.ty | throw "expected WriteLeft(edit)"
  -- Validate edit as a standalone K11 export before any transparent references.
  let _ ← K11.compile empty edit
  let ds ← Z.add .value ds edit
  let proved ← (Z.add .value ds cert).mapError (fun e => s!"correct: {e}")
  -- Compile the entry in a context without proof declarations. Check
  -- the very same closed entry body against the state-level obligation.
  let runnable ← Z.load runner ds
  let some t := runnable.lookup "runEdit" | throw "missing entry"
  let _ ← Z.load proof2 (("runEdit",t)::proved)
  return runnable

def verify (ds : Defs) (impl evidence : String) : Except String K7.Code := do
  let runnable ← link ds impl evidence entry
  let some t := runnable.lookup "runEdit" | throw "missing entry"
  let some code := executable t | throw "no projection"
  return code

def buf (h t : Nat) : K7.Value := .pair (some (.atom h)) (some (.atom t))

-- The tail is opaque to the program. Use a single atom as its test value.
def execute (code : K7.Code) (old tail right rest value : Nat) : Option (List Nat) := do
  let f ← K7.run 128 [] code
  let .pair (some (.pair (some (.atom a)) (some (.pair (some (.atom b)) (some (.atom c))))))
      (some (.pair (some (.atom d)) (some (.atom e)))) ←
    K7.run 128 [f,buf old tail,buf right rest,.atom value]
      (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.var 3)) | none
  return [a,b,c,d,e]

def testCode (c : K7.Code) : Bool :=
  [[10,11,20,21,99],[0,0,0,0,0],[255,1,255,2,0],[99,11,20,21,99]].all fun args =>
    match args with
    | [a,b,d,e,v] => execute c a b d e v == some [a,v,b,d,e]
    | _ => false

def invalid (ds : Defs) (impl evidence : String) : Bool :=
  (link ds impl evidence).toOption.isNone

def selfTest : IO Unit := do
  let ds ← IO.ofExcept (definitions replaceSrc)
  for (tag,src) in [("direct",direct),("split",splitSrc)] do
    let start ← IO.monoMsNow
    let c ← IO.ofExcept (verify ds src proof)
    unless testCode c do throw (IO.userError "wrong result")
    IO.println s!"{tag}: WriteLeft + Preserves, 4 runs passed ({(← IO.monoMsNow) - start} ms)"
  let bad := direct.replace "write(x,data),y" "write(y,data),x"
  unless (K11.build bad).toOption.isSome do throw (IO.userError "negative control is ill-typed")
  match link ds bad proof with
  | .error "correct: signature" => pure ()
  | _ => throw (IO.userError "expected proof mismatch")
  unless invalid ds direct (proof.replace "Proof" "Impl") &&
    invalid ds bad (proof.replace "WriteLeft(edit)" "Edit") &&
    invalid ds direct "" && invalid ds direct (proof ++ proof) &&
    invalid ds direct (proof.replace "y)). h;" "y)). P;") do
    throw (IO.userError "evidence control failed")
  let broken := replaceSrc.replace "old,pack(Buf(V,T),value,tail)" "value,pack(Buf(V,T),old,tail)"
  let faulty ← IO.ofExcept (definitions broken)
  match link faulty direct proof with
  | .error "specialize: signature" | .error "specialize: typing" => pure ()
  | .error e => throw (IO.userError s!"unexpected error: {e}")
  | .ok _ => throw (IO.userError "accepted unchanged head")
  let reversed := entry.replace ",x,y,value)" ",y,x,value)"
  match link ds direct proof reversed with
  | .error "preserves: signature" => pure ()
  | _ => throw (IO.userError "expected a mismatch at the executable entry")
  IO.println "rejected: reversed entry, swapped target, wrong role/goal, missing/duplicate/invalid evidence, unchanged head"

def entrySpec := include_str "../Examples/Link/Entry.yuta"
def common := include_str "../Examples/VerifiedBuffer/Specialize.yuta"
def finish := include_str "../Examples/Link/Finish.yuta"
def base := spec ++ model ++ replaceSrc ++ state ++ entrySpec ++ common
def targets := [("WriteLeft","edit"),("LeftState","runEdit")]

@[noinline] def prep (text : String) := Linker.prepare text "runEdit" targets
@[noinline] def useLink (f : Linker.Link) (text : String) := f text

def benchLink : IO Unit := do
  -- Read at runtime so the optimizer cannot share the two pure preparations.
  let input ← IO.mkRef base
  let start ← IO.monoMsNow
  let shared ← IO.ofExcept (prep (← input.get))
  IO.println s!"shared preparation {(← IO.monoMsNow) - start} ms"
  let ds ← IO.ofExcept (definitions replaceSrc)
  for (tag,src) in [("direct",direct),("split",splitSrc)] do
    let candidate := src ++ proof ++ entry ++ finish
    let t ← IO.monoMsNow
    let c ← IO.ofExcept (useLink shared candidate)
    unless testCode c.code do throw (IO.userError "shared result")
    let u ← IO.monoMsNow
    let fresh ← IO.ofExcept (prep (← input.get))
    let ready ← IO.monoMsNow
    let d ← IO.ofExcept (useLink fresh candidate)
    unless testCode d.code do throw (IO.userError "fresh result")
    unless c.term = d.term do throw (IO.userError "fresh and shared differ")
    let v ← IO.monoMsNow
    let old ← IO.ofExcept (verify ds src proof)
    unless testCode old do throw (IO.userError "baseline result")
    let w ← IO.monoMsNow
    IO.println s!"{tag}: reused={u-t} fresh={v-u} (prep={ready-u}) baseline={w-v} ms"
  let bad := direct.replace "write(x,data),y" "write(y,data),x"
  let reversed := entry.replace ",x,y,value)" ",y,x,value)"
  for (label,text) in [("target",bad ++ proof ++ entry ++ finish),
      ("entry",direct ++ proof ++ reversed ++ finish),
      ("missing",direct ++ proof ++ entry),
      ("override",direct ++ proof ++ entry ++ common ++ finish)] do
    match shared text with
    | .ok _ => throw (IO.userError s!"accepted {label}")
    | .error e => IO.println s!"{label}: {e}"

end Yuta.K11.VerifiedBuffer

open Yuta.K11.VerifiedBuffer
def main (args : List String) : IO Unit := do
  match args with
  | [] => selfTest
  | ["--compare"] => benchLink
  | [impl,cert] =>
    let ds ← IO.ofExcept (definitions replaceSrc)
    let c ← IO.ofExcept (verify ds (← IO.FS.readFile impl) (← IO.FS.readFile cert))
    let some [a,b,t,r,s] := execute c 10 11 20 21 99 | throw (IO.userError "runtime error")
    IO.println s!"verified WriteLeft + Preserves, old={a} left=({b},{t}) right=({r},{s})"
  | _ => throw (IO.userError "usage: verifyBuffer [--compare | IMPL.yuta PROOF.yuta]")
