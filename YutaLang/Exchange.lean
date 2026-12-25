import YutaLang.Compare
import YutaLang.Obligations
import research.UK4.Driver

namespace YutaLang.Exchange
open UK35.Bridge

structure Offer where
  source : String
  proof : Option String

-- The same receiver text indexes both replays. Provider names need not
-- distinguish the two implementations. In particular, equality of names
-- is never used to cast a program between them.
structure Accepted (spec : String) (offer : Offer) where
  project : Project
  replay : checkSource spec offer.source offer.proof = .ok (.verified project)

structure Replacement (spec : String) (old new : Offer) where
  current : Accepted spec old
  selected : Accepted spec new

variable {spec : String} {old new : Offer}

theorem Replacement.origin (r : Replacement spec old new)
    (a : UK4.Program r.selected.project) :
    checkSource spec old.source old.proof = .ok (.verified r.current.project) ∧
    checkSource spec new.source new.proof = .ok (.verified r.selected.project) ∧
    UK4.compile r.selected.project.env a.fuel
      (UK2.expanded r.selected.project.env a.op.term) = .ok a.code :=
  ⟨r.current.replay,r.selected.replay,a.generated⟩

private def accept (label spec : String) (o : Offer) :
    Except (UInt32 × String) (Accepted spec o) :=
  match h : checkSource spec o.source o.proof with
  | .error e => .error (1,label ++ ": " ++ e)
  | .ok (.pending s i goals) =>
    let (j,status) := Laws.diagnostics s i goals
    .error (status,label ++ ": " ++ j.compress)
  | .ok (.verified p) => .ok ⟨p,h⟩

def select (spec : String) (old new : Offer) :
    Except (UInt32 × String) (Replacement spec old new) := do
  return ⟨← accept "current" spec old, ← accept "candidate" spec new⟩

def Replacement.invoke (r : Replacement spec old new) (name input : String) :
    Except String String := do
  let a ← UK4.prepare r.selected.project name
  a.invoke input

-- Trace a successful public invocation all the way back to the selected
-- program, its checked input and the matching kernel observation.
theorem Replacement.success
    (r : Replacement spec old new) {name input result : String}
    (h : r.invoke name input = .ok result) :
    ∃ (a : UK4.Program r.selected.project) (x : UK2.Expr) (v : UK25.View),
      UK4.prepare r.selected.project name = .ok a ∧ a.input input = .ok x ∧
      a.execute x 2048 = .ok v ∧
      UK25.observe r.selected.project.env a.target (a.source x) 512 = .ok v ∧
      UK4.render 256 a.op.output v = .ok result := by
  unfold invoke at h
  cases hp : UK4.prepare r.selected.project name with
  | error e => simp [hp, Bind.bind, Except.bind] at h
  | ok a =>
    simp only [hp, Bind.bind, Except.bind, UK4.Program.invoke] at h
    cases hx : a.input input with
    | error e => simp [hx] at h
    | ok x =>
      simp only [hx] at h
      cases hv : a.validate x 2048 512 with
      | error e => simp [hv] at h
      | ok w =>
        exact ⟨a,x,w.value,rfl,hx,w.machine,w.logical,by simpa [hv] using h⟩

private def usage : IO UInt32 := do
  IO.eprintln "usage: yuta exchange (SPEC OLD NEW [--proofs OLD_PROOF NEW_PROOF] | --linked OLD NEW) [--run FUNCTION INPUT]"
  return 2

abbrev ModelReplay := String → Offer → Offer → List String → IO UInt32

def cli (args : List String) (model? : String → Option ModelReplay := fun _ => none) : IO UInt32 := do
  let (paths,run) := args.span (· != "--run")
  let request ← match run with
    | [] => pure none
    | ["--run",name,x] => pure (some (name,x))
    | _ => return ← usage
  try
    if let ["--linked",a,b] := paths then
      let old ← Compare.read a none
      let new ← Compare.read b none
      match Compare.exchange old new request with
      | .error e =>
        IO.eprintln e
        return if e.contains "unresolved:" then 3 else 1
      | .ok v =>
        IO.println (v.getD s!"verified linked replacement {b}")
        return 0
    let specPath::a::b::rest := paths | return ← usage
    if specPath.startsWith "--" then return ← usage
    let (p,q) ← match rest with
      | [] => pure (none,none)
      | ["--proofs",x,y] => pure (some (← IO.FS.readFile x),some (← IO.FS.readFile y))
      | _ => return ← usage
    let spec ← IO.FS.readFile specPath
    let old : Offer := ⟨← IO.FS.readFile a,p⟩
    let new : Offer := ⟨← IO.FS.readFile b,q⟩
    if let some replay := model? spec then return ← replay spec old new (run.drop 1)
    match select spec old new with
    | .error (code,e) => IO.eprintln e; return code
    | .ok r =>
      match request with
      | none =>
        IO.println s!"verified Spec.{r.selected.project.spec} replacement {b} (Impl.{r.selected.project.impl})"
        return 0
      | some (name,x) =>
        match r.invoke name x with
        | .error e => IO.eprintln e; return 1
        | .ok v => IO.println v; return 0
  catch e =>
    IO.eprintln e
    return 1
end YutaLang.Exchange
