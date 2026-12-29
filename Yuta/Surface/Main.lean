import Yuta.Surface.InductionWindow
import Yuta.Surface.Conflict
import Yuta.Surface.Compare
import Yuta.Surface.Choose
import Yuta.Surface.Executable
import Yuta.Surface.Incremental.Watch
open Surface UK2 UK2.Expr

private def usage := "usage: yuta FILE.yuta ...                                   check
       yuta build [--worker] FILE.yuta ... -- OUT [-- FUNCTION]
       yuta run FILE.yuta ... -- FUNCTION (INPUT ... | -)
       yuta fill FILE.yuta ... [-- N]
       yuta compare SPEC.yuta ... -- SPEC.yuta ... [-- PROOF.yuta ...]
       yuta exchange OLD.yuta ... -- NEW.yuta ... [-- MOVE.yuta ... [-- FUNCTION (INPUT ... | -)]]"

private abbrev Run := ExceptT String IO

private def readModules (files : List String) : Run (List Module) := do
  return (← files.mapM fun (p : String) => do
    match ← (IO.FS.readFile p).toBaseIO with
    | .ok text => MonadExcept.ofExcept (parse p text)
    | .error e => throw s!"{p}: {e}").flatten

private def readAll (files : List String) : Run (List Module) := do
  let all ← readModules files
  for warning in Choose.deferred all do IO.eprintln warning
  return all

/-- Check for deferred bodies before selection can remove them. -/
private def readGroups (left right extra : List String) :
    Run (List Module × List Module × List Module) := do
  let (a,b,c) := (← readModules left, ← readModules right, ← readModules extra)
  let reasons := ([a,b,c].flatMap Choose.deferred).eraseDups
  unless reasons.isEmpty do throw ("\n".intercalate reasons)
  return (a,b,c)

/-- Modules as a file that says the same when it is read again. -/
private def printed (ms : List Module) : Run String := do
  let text := "\n".intercalate (ms.map Module.text)
  let again ← MonadExcept.ofExcept (reparse "output" text)
  unless again.length == ms.length && (again.zip ms).all fun (m,n) => m.same n do
    throw s!"this cannot be written as a file:\n{text}"
  return text

private def unfinished (owed : List Hole) : String := "unfinished\n" ++ "\n".intercalate (owed.map Hole.show)

open Surface.Incremental (functionOf idle)

/-- Run a function of a checked program, written `f` or `Module.f`. -/
private def runs {prepare : Builder} (all : List Module) (b : CheckedWorld prepare all) : List String → Run Unit
  | [] => return
  | f::inputs => do
    let (home,key) ← MonadExcept.ofExcept (functionOf all b.world f)
    -- `-` reads one call from each line, with a tab between its inputs.
    let mut calls := [inputs]
    if inputs == ["-"] then
      let text ← (← IO.getStdin).readToEnd
      calls := (text.splitOn "\n").filter (· != "") |>.map (·.splitOn "\t")
    MonadExcept.ofExcept (Incremental.arguments all home calls.flatten)
    for c in calls do IO.println (← MonadExcept.ofExcept (b.run key c))

/-- Where a refused equation is false: the law itself, or only what is left to prove. -/
private def witness (tries : Nat) (w : World) (h : Hole) : String :=
  let isEquation := match h.goal with | .fam k _ => isEq k | _ => false
  if !isEquation then "" else
  let show_ := fun (names : List String) (xs : List Expr) =>
    ", ".intercalate ((names.zip xs).filterMap fun (n,x) => if h.mine.contains n || names.length < h.names.length then some s!"{n} = {w.print [] x}" else none)
  let laws := refuted w (h.law == ·) tries
  match laws with
  | (k,x)::_ => s!"\n  the law {short k} is false{if x == "" then "" else " at " ++ x}"
  | [] => match refute w ⟨h.key,h.names.reverse,true,h.type []⟩ (tries := tries) with
    | some xs => s!"\n  this goal is false at {show_ h.names.reverse xs}, though no input was found where the law is false"
    | none => "\n  no counterexample among small inputs; this does not show that it holds"

/-- The faults told so far, each with its place if it has one, and the steps
left to search for counterexamples. All the searches together take a small part
of a second. -/
private structure Told where
  faults : List (Option Pos × String) := []
  tries : Nat := 6000

/-- Tell each fault of `w` that was not told before. The same fault at the same
place, in two uses of a declaration with type parameters, is one. -/
private def tell (told : IO.Ref Told) (w : World) : IO Unit := do
  for m in w.failed do
    unless (← told.get).faults.any (·.2 == m) do
      told.modify fun t => {t with faults := (none,m)::t.faults}
      IO.eprintln m
  for h in w.holes do
    let .wrong r := h.kind | continue
    let m := r.show
    let now ← told.get
    -- What is only said of a whole declaration is said once.
    if now.faults.any fun (p,n) => n == m && (p.isNone || p == some h.pos) then continue
    let tries := now.tries / 2
    told.set {faults := (some h.pos,m)::now.faults, tries := now.tries - tries}
    IO.eprintln (h.show ++ witness tries w h)
  (← IO.getStderr).flush

/-- Tell what is wrong in modules that were refused with `why`. Each fault is
told as soon as its declaration was read, and the rest is read on. Nothing that
is found here can accept them. -/
private def diagnose (all : List Module) (why : String) : Run α := do
  let told ← IO.mkRef {}
  match ← (liftM ((assessing all true).follow (tell told)) : Run (Err (Except Refused Built))) with
  | .error e => throw e
  | .ok (.error r) =>
    -- What is wrong may be that one of these did not do what it was written for.
    for m in idle (r.faults.foldl (fun w f => w.learn f.1) {}) do IO.eprintln m
    let waiting := (r.faults.filterMap fun (_,h) => if h.kind matches .waiting _ then some h.pos else none).eraseDups
    throw s!"{(← told.get).faults.length} wrong, {waiting.length} waiting for them"
  | .ok (.ok _) => throw why

/-- Adopt, check and link the modules, as every use of a finished program needs. -/
private def withChoice (source : List Module) (choice : Choose.Choice)
    (use : Choose.Choice → {all : List Module} → CheckedWorld build all → Run UInt32)
    (session : Option Incremental.Session := none) : Run UInt32 := do
  let (all,others) := choice.forCheck
  let mut owed := []
  for ms in others do
    match ← (liftM (Incremental.inspect session ms) : Run (Err (List Hole))) with
    | .error e => return ← diagnose ms e
    | .ok holes => owed := owed ++ holes
  let some b ← (show Run (Option (CheckedWorld build all)) from do
    let c ← Incremental.prepare session all
    match made : c.result with
    | .error e => diagnose all e
    | .ok raw =>
      unless raw.owed.isEmpty && !choice.pending && owed.isEmpty do
        let lines := Choose.inventory source [] (owed ++ raw.owed)
        IO.println ("unfinished\n" ++ "\n".intercalate lines)
        return none
      return some (← Incremental.finish session c raw made)) | return 1
  use choice b

private def withChecked (source : List Module)
    (use : Choose.Choice → {all : List Module} → CheckedWorld build all → Run UInt32) : Run UInt32 := do
  withChoice source (← MonadExcept.ofExcept (Choose.choose source)) use

private def emit (choice : Choose.Choice) (all : List Module) (rest lines : List String) : Run UInt32 := do
  if rest.isEmpty then
    let missing := openHoles choice.program
    IO.println (if missing.isEmpty then "checked" else s!"checked, open: {", ".intercalate (missing.map Prod.snd)}")
  for line in lines do IO.println line
  if rest.isEmpty then
    if let .ok (some c) := contradiction (oneName all) 1 2 300 then
      IO.println s!"warning: {c.show}"
  return 0

private def ready (source : List Module) (choice : Choose.Choice) (rest : List String) : Run Unit := do
  if let f::_ := rest then
    if let some why := Choose.unready source choice f then throw why

private def display (source : List Module) (rest : List String) (choice : Choose.Choice)
    (session : Option Incremental.Session) {prepare : Builder} {all : List Module}
    (b : CheckedWorld prepare all) : Run UInt32 := do
  ready source choice rest
  if rest.drop 1 == ["-"] then
    runs all b rest
    return 0
  match e : Incremental.response b rest with
  | .error msg => throw msg
  | .ok lines =>
    if let some trial := session then
      trial.modify fun s =>
        let r : Incremental.Receipt := ⟨all,rest,lines,s.source,prepare,b,e⟩
        {s with history.recent := r :: s.history.recent.take 1}
    emit choice all rest lines

private def report (source : List Module) (rest : List String)
    (session : Option Incremental.Session := none) : Run UInt32 := do
  let choice ← MonadExcept.ofExcept (Choose.choose source)
  if let some trial := session then
    let s ← trial.get
    if s.enabled && !choice.pending then
      let (all,others) := choice.forCheck
      if others.isEmpty then
        if let some ⟨r,_⟩ := s.history.find all rest then
          if rest.head?.bind (Choose.unready source choice) |>.isNone then
            let now ← IO.monoNanosNow
            trial.set {s with history := s.history.touch r, whole := true, work := {reused := Incremental.count all}, accepted := some now}
            return ← emit choice all rest r.lines
        if let some ⟨_,b⟩ ← Incremental.attemptReplay trial all then
          -- 表示前に拒まれた場合も通常の診断を使う。
          try return ← display source rest choice session b
          catch _ => trial.set {s with attempted := true}
  withChoice source choice (session := session) fun choice {_all} b => display source rest choice session b

private def check (files rest : List String) : Run UInt32 := do
  report (← readAll files) rest

private def watch (files rest : List String) : Run UInt32 := do
  let paths := files.filter fun p => p != "--stdin" && p != "--off"
  if paths.isEmpty || rest.drop 1 == ["-"] then
    IO.eprintln "usage: yuta watch [--stdin] [--off] FILE.yuta ... [-- FUNCTION INPUT ...]"
    return 2
  Incremental.watch paths (files.contains "--stdin") (!files.contains "--off") fun session input start => do
    let source ← Incremental.readFiles session input start
    for warning in Choose.deferred source do IO.eprintln warning
    report source rest (some session)

private def executable (files : List String) (out : String) (fn : Option String) (forWorker := false) : Run UInt32 := do
  let given ← readAll files
  let own ← if fn.isNone then MonadExcept.ofExcept Outside.own else pure []
  let source := own ++ given
  withChecked source fun choice {all} b => do
    if let some why := fn.bind (Choose.unready source choice) then throw why
    -- An executable is a whole program, so every choice has to be made.
    if let (_,why)::_ := choice.unavailable then throw why
    if let (p,key)::_ := openHoles choice.program then throw s!"{p.show}: nothing fills {key}"
    let c ← MonadExcept.ofExcept b.close
    let name ← fn.mapM fun f => Prod.snd <$> MonadExcept.ofExcept (functionOf all b.world f)
    let made ← MonadExcept.ofExcept (Executable.make c name forWorker out)
    ExceptT.mk (Executable.save made)
    IO.eprintln "experimental: the WebAssembly translation has not been proved correct"
    return 0

private def windowStatus (result : String) : IO Unit :=
  IO.println ("// window: " ++ result ++ ". In theory this class is decidable " ++
    "(a nonempty implementation or a contradiction). This command is not proved to reach a decision.")

private def printChoices (notes : List String) : IO Unit := do
  let limit := 12
  for note in notes.take limit do IO.println ("// not decided by the laws: " ++ note)
  if notes.length > limit then IO.println s!"// remaining undecided choices: {notes.length - limit}"

/-- Fill holes, and Specs that nobody filled. Prints the modules that are new
or changed; nothing is written to a file. -/
private def fill (files : List String) (most : Nat) : Run UInt32 := do
  let all := oneName (← MonadExcept.ofExcept (Choose.decided (← readAll files)))
  -- Only to say what is wrong. Each answer below was checked by itself.
  let built ← MonadExcept.ofExcept (build all)
  let specOnly := all.all (·.role == .spec)
  let mut status := ""
  let mut inductionMiss := none
  if specOnly then
    match Window.Induction.search all built.world with
    | .ok (some (answer,notes)) =>
      IO.println "// induction window: checked solution"
      for note in notes do IO.println ("// " ++ note)
      IO.println (← printed (answer.program.drop all.length))
      return 0
    | .ok none => pure ()
    | .error why => inductionMiss := some why
    match Window.search all built.world with
    | .yes proposal answer =>
      windowStatus "checked solution"
      printChoices proposal.notes
      for line in proposal.fixed do IO.println ("// decided where tried: " ++ line)
      IO.println (← printed (answer.program.drop all.length))
      return 0
    | .no answer _ =>
      let refs := (answer.program.drop all.length).flatMap fun m => m.items.flatMap Item.refs
      let laws := all.flatMap fun m => m.items.filterMap fun
        | .fn f => if f.law && refs.contains f.name then some (m.name ++ "." ++ f.name) else none
        | _ => none
      IO.println ("contradiction: nothing can satisfy " ++ ", ".intercalate laws ++ " together")
      windowStatus "checked proof of Never"
      IO.println (← printed (answer.program.drop all.length))
      return 1
    | .limit =>
      windowStatus "work limit reached, no conclusion"
      return 1
    | .noStart laws =>
      windowStatus s!"no nonempty model found for {laws}, no closed starting state for a refutation, no conclusion"
      return 1
    | .unsupported reason =>
      status := "// not supported yet: " ++ reason.replace "\n" " " ++ ". Search is heuristic, a miss proves nothing.\n"
    | .outside reason =>
      status := "// outside window class: " ++ reason ++ ". Search is heuristic, a miss proves nothing.\n"
  if let some c ← MonadExcept.ofExcept (contradiction all) then
    IO.println (c.show ++ "\n\n" ++ status ++ (← printed (c.program.drop all.length)))
    return 1
  -- As comments, so that all of the output can be read as a file.
  IO.print status
  let laws := overlap all
  for (l,from_,proof) in laws.extra do
    IO.println s!"// redundant: {l} follows from {if from_.isEmpty then "no other law" else ", ".intercalate from_}: {" ".intercalate ((proof.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != ""))}"
  for (what,ls) in [("needed, some Impl of the others breaks it",laws.needed),("not known whether the others give it",laws.open_)] do
    unless ls.isEmpty do IO.println s!"// {what}: {", ".intercalate ls}"
  let (found,out) := fillSpecs all most
  if found.isEmpty then
    if let some why := inductionMiss then
      IO.println ("// induction window: " ++ why.replace "\n" " " ++ ", no conclusion")
    IO.println ((if out then "nothing found within the budget" else "nothing found") ++ ", no conclusion")
    return 1
  let told := choices all (found.head?.elim [] (·.program))
  printChoices (told.free.map fun (o,v,w) => s!"{o} may be {v} or {w}")
  for (f,os) in told.fixed do IO.println s!"// decided where tried: {f}: {", ".intercalate os}"
  unless told.open_.isEmpty do IO.println s!"// not known whether the laws decide it: {", ".intercalate told.open_}"
  let old := all.map Module.text
  IO.println ("\n---\n\n".intercalate (← found.mapM fun f => printed (f.program.filter fun m => !old.contains m.text)))
  return 0

private def compare (a b proofs : List String) : Run UInt32 := do
  let (a,b,proofs) ← readGroups a b proofs
  let (a,b) := (← MonadExcept.ofExcept (Choose.decided a true),← MonadExcept.ofExcept (Choose.decided b true))
  let (a,b) := (← MonadExcept.ofExcept (toCompare a),← MonadExcept.ofExcept (toCompare b))
  -- The Specs that a proof can fill include those named with @2. Both
  -- interfaces stay at the front: neither contains any filler.
  let versions ← MonadExcept.ofExcept (sideBySide a.toReadable b.toReadable true)
  MonadExcept.ofExcept (unfilled versions.old proofs "must stay unknown while the Specs are compared")
  let joint ← MonadExcept.ofExcept (Choose.decided (versions.all ++ proofs))
  -- Like exchange, read the whole third group in the joint context. Even
  -- when there are no laws left, every supplied body must check.
  unless proofs.isEmpty do
    let b ← MonadExcept.ofExcept (allAtOnce (oneName joint))
    let owed := b.owed.filter (!Requirements.delegated (fun _ => true) ·)
    unless owed.isEmpty do throw (unfinished owed)
  let proofs := joint.drop versions.all.length
  -- What is given proves the second Spec over the holes of the first. For the
  -- other direction, compare the other way round.
  let there ← MonadExcept.ofExcept (follows a b proofs {left := 800})
  let back ← MonadExcept.ofExcept (follows b a [] {left := 800})
  let no := fun | Verdict.fails .. | .separated | .lacks _ => true | _ => false
  IO.println (match there,back with
    | .follows _,.follows _ => "equivalent"
    | .follows _,v => if no v then "stronger: the first Spec gives more" else "undecided"
    | v,.follows _ => if no v then "weaker: the first Spec gives less" else "undecided"
    | u,v => if no u && no v then "incomparable" else "undecided")
  for (title,v) in [("the second from the first",there),("the first from the second",back)] do
    match v with
    | .follows [] => IO.println s!"{title}: no other law to prove"
    | .follows p => IO.println s!"{title}: proved\n{← printed p}"
    | .separated => pure ()
    | .fails l x m fits =>
      let at_ := if x.isEmpty then "" else " at " ++ x
      let model ← if m.isEmpty then pure "" else if fits then (" for\n" ++ ·) <$> printed m
        else (" for the functions of this Impl of the other Spec. Its words mean something else here, so it is no Impl to try here\n" ++ ·) <$> printed m
      IO.println s!"{title}: {l} is false{at_}{model}"
    | .unsettled ms => IO.println s!"{title}: still to be proved\n{← printed ms}"
    | .lacks x => IO.println s!"{title}: it has no {x}"
  -- The laws need not speak of all that others rely on.
  let changed := versions.changed ++ importsChanged (interface a.modules) (interface b.modules)
  IO.println ("This compares laws about the same operations. Whether an Impl of one fits the other was not checked" ++
    if changed.isEmpty then "." else s!"; besides laws, these differ: {", ".intercalate changed}")
  -- Everything follows from laws that contradict each other.
  for (title,s) in [("first",a),("second",b)] do
    if let .ok (some c) := contradiction (oneName (interface s.modules)) then
      IO.println s!"the {title} Spec contradicts itself: {", ".intercalate c.laws}"
  return match there,back with
    | .unsettled _,_ | _,.unsettled _ => 1
    | _,_ => 0

private def exchangeProgram (old new move : List Module) (rest : List String) : Run UInt32 := do
  let old ← MonadExcept.ofExcept (Choose.decided old true)
  let new ← MonadExcept.ofExcept (Choose.decided new true)
  let taken := fun (all : List Module) => return (release (← MonadExcept.ofExcept (certify build all))).readable
  let v ← MonadExcept.ofExcept (sideBySide (← taken old) (← taken new) false)
  let spec ← MonadExcept.ofExcept v.exchange
  if move.isEmpty then
    IO.println (← printed [spec])
    return 1
  MonadExcept.ofExcept (unfilled v.all move "belongs to a version; give it there")
  let all := oneName (← MonadExcept.ofExcept (Choose.decided (v.all ++ [spec] ++ move)))
  match made : allAtOnce all with
  | .error e => throw e
  | .ok b =>
    let ready ← if b.owed.isEmpty then do
        let checked := release (← MonadExcept.ofExcept (finishBuild allAtOnce all b made))
        pure (some (⟨all,checked⟩ : (ms : List Module) × CheckedWorld allAtOnce ms))
      else do
        let more ← MonadExcept.ofExcept (outline all (·.name == spec.name))
        let (found,_) ← MonadExcept.ofExcept (fillHoles all more 1 {look := allAtOnce, left := 1000} allAtOnce)
        pure (found.head?.map fun f => ⟨f.program,f.checked⟩)
    let some ⟨program,checked⟩ := ready | IO.println (unfinished b.owed); return 1
    if rest.isEmpty then
      unless b.owed.isEmpty do
        let old := all.map Module.text
        IO.println (← printed (program.filter fun m => !old.contains m.text))
      IO.println "exchangeable"
      IO.println "The same remaining work gives the same answers if it type-checks in every version you move to."
    unless v.uncompared.isEmpty do
      let m := s!"not compared, because the Library is another program now: {", ".intercalate v.uncompared}"
      -- Beside the value of a function, which has the output for itself.
      if rest.isEmpty then IO.println m else IO.eprintln m
    runs program checked rest
  return 0

private def exchange (old new move rest : List String) : Run UInt32 := do
  let (a,b,c) ← readGroups old new move
  let result ← exchangeProgram a b c rest
  let notices := (a ++ b).filterMap fun m => do
    let term ← m.adoption
    let p ← term.evidence.filter (·.startsWith "?")
    return s!"adoption ({term.first}, {p}) for {m.name} is unfinished"
  for msg in notices.eraseDups do IO.println msg
  return result

private def commands := ["run","build","fill","compare","exchange"]

/-- The first word selects what is done, and `--` stands between the groups. A
file with such a name is written `./run`. -/
def main (args : List String) : IO UInt32 := do
  let go : Option (Run UInt32) := match args with
    | c::rest =>
      let groups := rest.splitOn "--"
      match c,groups with
      | "build",["--worker"::fs@(_::_),[out]] => some (executable fs out none true)
      | "build",["--worker"::fs@(_::_),[out],[f]] => some (executable fs out (some f) true)
      | "build",[fs@(_::_),[out]] => some (executable fs out none)
      | "build",[fs@(_::_),[out],[f]] => some (executable fs out (some f))
      | "watch",[fs] => some (watch fs [])
      | "watch",[fs,call@(_::_)] => some (watch fs call)
      | "run",[fs@(_::_),call@(_::_)] => some (check fs call)
      | "fill",[fs@(_::_)] => some (fill fs 1)
      | "fill",[fs@(_::_),[n]] => n.toNat?.map (fill fs)
      | "compare",[a@(_::_),b@(_::_)] => some (compare a b [])
      | "compare",[a@(_::_),b@(_::_),c@(_::_)] => some (compare a b c)
      | "exchange",[a@(_::_),b@(_::_)] => some (exchange a b [] [])
      | "exchange",[a@(_::_),b@(_::_),c@(_::_)] => some (exchange a b c [])
      | "exchange",[a@(_::_),b@(_::_),c@(_::_),call@(_::_)] => some (exchange a b c call)
      | _,_ => if commands.contains c || c.startsWith "-" || groups.length > 1 then none else some (check args [])
    | [] => none
  let some go := go | IO.eprintln usage; return 2
  match ← go.run with
  | .ok code => return code
  | .error e => IO.eprintln e; return 1
