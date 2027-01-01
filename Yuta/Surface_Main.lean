import Yuta.Surface_Conflict
import Yuta.Surface_Compare
import Yuta.Surface_Closed
import Yuta.Surface_Derivation
open Surface Yuta.Term Yuta.Term.Expr

private abbrev Run := ExceptT String IO

private def readModules (files : List String) : Run (List Spec) := do
  return (← files.mapM fun (p : String) => do
    match ← (IO.FS.readFile p).toBaseIO with
    | .ok text => MonadExcept.ofExcept (parse p text)
    | .error e => throw s!"{p}: {e}").flatten

private def readAll (files : List String) : Run (List Spec) := do
  let all ← readModules files
  for warning in Choose.deferred all do IO.eprintln warning
  return all

/-- Check for deferred bodies before selection can remove them. -/
private def readGroups (left right extra : List String) :
    Run (List Spec × List Spec × List Spec) := do
  let (a,b,c) := (← readModules left, ← readModules right, ← readModules extra)
  let reasons := ([a,b,c].flatMap Choose.deferred).eraseDups
  unless reasons.isEmpty do throw ("\n".intercalate reasons)
  return (a,b,c)

/-- Modules as a file that says the same when it is read again. -/
private def printed (ms : List Spec) : Run String := do
  let text := "\n".intercalate (ms.map Spec.text)
  let again ← MonadExcept.ofExcept (reparse "output" text)
  unless again.length == ms.length && (again.zip ms).all fun (m,n) => m.same n do
    throw s!"this cannot be written as a file:\n{text}"
  return text

/-- Run a function of a checked program, written `f` or `Spec.f`. -/
private def runs {prepare : Builder} (all : List Spec) (b : CheckedWorld prepare all) : List String → Run Unit
  | [] => return
  | f::inputs => do
    let known := all.filter fun m => b.world.fns.any fun (k,_) => k == f && k.startsWith (m.name ++ ".") || k == m.name ++ "." ++ f
    let some home := known.head? | throw s!"unknown function {f}"
    if let ks@(_::_::_) := declaring all (known.map (·.name)) f then
      throw s!"{f} is declared in {" and in ".intercalate ks}; write {home.name}.{f}"
    let key := if (f.splitOn ".").length > 1 then f else home.name ++ "." ++ f
    -- `-` reads one call from each line, with a tab between its inputs.
    let mut calls := [inputs]
    if inputs == ["-"] then
      let text ← (← IO.getStdin).readToEnd
      calls := (text.splitOn "\n").filter (· != "") |>.map (·.splitOn "\t")
    -- Validate the whole batch before printing its first result.
    let parsed ← MonadExcept.ofExcept <| calls.mapM fun args => args.mapM fun src => do
      let term ← parseTerm src
      settled all home {file := "input", line := 1, col := 1} "the input"
        (term.resolve (.at all home)).names
      return term
    for c in parsed do IO.println (← MonadExcept.ofExcept (b.runParsed key c))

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

/-- Each `rewrite` that never changed a goal, in the order of the source. -/
private def idle (w : World) : List String :=
  let before := fun (p q : Pos) => p.file < q.file || p.file == q.file && (p.line < q.line || p.line == q.line && p.col ≤ q.col)
  ((w.rewrites.toList.filterMap fun (p,g) => g.map (p,·)).mergeSort fun a b => before a.1 b.1).map fun (p,g) =>
    s!"warning: {p.show}: this rewrite leaves the goal as it is: {g}"

/-- Tell what is wrong in modules that were refused with `why`. Each fault is
told as soon as its declaration was read, and the rest is read on. Nothing that
is found here can accept them. -/
private def diagnose (all : List Spec) (why : String) : Run α := do
  let told ← IO.mkRef {}
  match ← (liftM ((assessing all true).follow (tell told)) : Run (Err (Except Refused World))) with
  | .error e => throw e
  | .ok (.error faults) =>
    -- What is wrong may be that one of these did not do what it was written for.
    for m in idle (faults.foldl (fun w f => w.learn f.1) {}) do IO.eprintln m
    let waiting := (faults.filterMap fun (_,h) => if h.kind matches .waiting _ then some h.pos else none).eraseDups
    throw s!"{(← told.get).faults.length} wrong, {waiting.length} waiting for them"
  | .ok (.ok _) => throw why

private def inspectModules (ms : List Spec) : Run (List Hole) := do
  match Choose.inspect ms with
  | .ok holes => return holes
  | .error e => diagnose ms e

private def check (files rest : List String) (requireClosed : Bool) : Run UInt32 := do
  let source ← readAll files
  let choice ← MonadExcept.ofExcept (Choose.choose source)
  let (all,others) := choice.forCheck
  let missing := openHoles choice.program
  let open_ := missing.map fun (pos,key) => s!"{pos.show}: open declaration {key}"
  let owed := (← others.mapM inspectModules).flatten
  -- An unresolved choice cannot produce a runnable session. A failed
  -- verification may be explained by inspection, never overridden by it.
  let result := if choice.pending || !owed.isEmpty then none else some (Recheck.checked all)
  let some (.ok b) := result | do
    let holes ← inspectModules all
    if let some (.error why) := result then
      if holes.isEmpty then throw why
    let lines := Choose.inventory source [] (owed ++ holes)
    IO.println (unfinished (lines ++ open_))
    return 1
  if let f::_ := rest then
    if let some why := Choose.unready source choice f then throw why
  if requireClosed then
    -- forCheck can set blocked modules aside. Require the entire selection,
    -- including declarations that the requested function does not use.
    MonadExcept.ofExcept choice.checkAvailable
    unless open_.isEmpty do throw (unfinished open_)
    discard <| MonadExcept.ofExcept b.close
  if rest.isEmpty then
    IO.println (if missing.isEmpty then "checked" else s!"checked, open: {", ".intercalate (missing.map Prod.snd)}")
    for (_,why) in choice.unavailable do IO.println why
    for m in idle b.world do IO.println m
    -- A bounded search may warn about open obligations, never decide acceptance.
    unless requireClosed do
      if let .ok (some c) := contradiction (oneName all) 1 2 300 then
        IO.println s!"warning: {c.show}"
  else runs all b rest
  return 0

/-- Fill holes, and Specs that nobody filled. Prints the modules that are new
or changed; nothing is written to a file. -/
private def fill (files : List String) (most : Nat) : Run UInt32 := do
  let all := oneName (← MonadExcept.ofExcept (Choose.decided (← readAll files)))
  -- Only to say what is wrong. Each answer below was checked by itself.
  discard <| MonadExcept.ofExcept (build all)
  if let some c ← MonadExcept.ofExcept (contradiction all) then
    IO.println (c.show ++ "\n\n" ++ (← printed (c.program.drop all.length)))
    return 1
  -- As comments, so that all of the output can be read as a file.
  let laws := overlap all
  for (l,from_,proof) in laws.extra do
    IO.println s!"// redundant: {l} follows from {if from_.isEmpty then "no other law" else ", ".intercalate from_}: {" ".intercalate ((proof.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != ""))}"
  for (what,ls) in [("needed, some Impl of the others breaks it",laws.needed),("not known whether the others give it",laws.open_)] do
    unless ls.isEmpty do IO.println s!"// {what}: {", ".intercalate ls}"
  let (found,out) := fillSpecs all most
  if found.isEmpty then
    IO.println ((if out then "nothing found within the budget" else "nothing found") ++ ": neither a way to fill it nor a contradiction")
    return 1
  let told := choices all (found.head?.elim [] (·.program))
  for (o,v,w) in told.free do IO.println s!"// not decided by the laws: {o} may be {v} or {w}"
  for (f,os) in told.fixed do IO.println s!"// decided where tried: {f}: {", ".intercalate os}"
  unless told.open_.isEmpty do IO.println s!"// not known whether the laws decide it: {", ".intercalate told.open_}"
  let old := all.map Spec.text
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
    let owed := b.holes.filter (!Requirements.delegated (fun _ => true) ·)
    unless owed.isEmpty do throw (unfinished (owed.map Hole.show))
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

private def exchangeProgram (old new move : List Spec) (rest : List String) : Run UInt32 := do
  let old ← MonadExcept.ofExcept (Choose.decided old true)
  let new ← MonadExcept.ofExcept (Choose.decided new true)
  let taken := fun (all : List Spec) => return (release (← MonadExcept.ofExcept (certify build all))).readable
  let v ← MonadExcept.ofExcept (sideBySide (← taken old) (← taken new) false)
  let spec ← MonadExcept.ofExcept (v.exchange move)
  if move.isEmpty && spec.items.any isHole then
    IO.println (← printed [spec])
    return 1
  MonadExcept.ofExcept (unfilled v.all move "belongs to a version; give it there")
  let all := oneName (← MonadExcept.ofExcept (Choose.decided (v.all ++ [spec] ++ move)))
  match made : allAtOnce all with
  | .error e => throw e
  | .ok b =>
    let ready ← if b.holes.isEmpty then do
        let checked := release (← MonadExcept.ofExcept (finishBuild allAtOnce all b made))
        pure (some (⟨all,checked⟩ : (ms : List Spec) × CheckedWorld allAtOnce ms))
      else do
        let more ← MonadExcept.ofExcept (outline all (·.name == spec.name))
        let (found,_) ← MonadExcept.ofExcept (fillHoles all more 1 {look := allAtOnce, left := 1000} allAtOnce)
        pure (found.head?.map fun f => ⟨f.program,f.checked⟩)
    let some ⟨program,checked⟩ := ready | IO.println (unfinished (b.holes.map Hole.show)); return 1
    if rest.isEmpty then
      unless b.holes.isEmpty do
        let old := all.map Spec.text
        IO.println (← printed (program.filter fun m => !old.contains m.text))
      IO.println "exchangeable"
      IO.println "The same remaining work gives the same answers if it type-checks in every version you move to."
    unless v.uncompared.isEmpty do
      let m := s!"not compared, outside the exchange interface: {", ".intercalate v.uncompared}"
      -- Beside the value of a function, which has the output for itself.
      if rest.isEmpty then IO.println m else IO.eprintln m
    runs program checked rest
  return 0

private def exchange (old new move rest : List String) : Run UInt32 := do
  let (a,b,c) ← readGroups old new move
  let result ← exchangeProgram a b c rest
  let notices := (a ++ b).filterMap fun m => do
    let term ← m.adoption
    let p ← term.rest.getLast?.filter (·.startsWith "?")
    return s!"adoption ({", ".intercalate (term.first :: term.rest.dropLast)}, {p}) for {m.name} is unfinished"
  for msg in notices.eraseDups do IO.println msg
  return result

private def usage :=
  let call := "FUNCTION [INPUT ... | -]"
  s!"usage: yuta [--closed] FILE.yuta ... [-- {call}]\n" ++
  "       yuta fill FILE.yuta ... [-- N]\n" ++
  "       yuta compare SPEC.yuta ... -- SPEC.yuta ... [-- PROOF.yuta ...]\n" ++
  s!"       yuta exchange OLD.yuta ... -- NEW.yuta ... [-- MOVE.yuta ... [-- {call}]]\n\n" ++
  "Check the files, then run the optional function. Use - for tab-separated calls on stdin.\n" ++
  "--closed requires a unique selection, all declarations filled and all laws proved."

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then IO.println usage; return 0
  let go : Option (Run UInt32) := do
    let (closed,words) := match args with
      | "--closed"::xs => (true,xs)
      | xs => (false,xs)
    guard (!words.any fun x => x.startsWith "--" && x != "--")
    let first::rest := words | none
    let (cmd,files) := if ["fill","compare","exchange"].contains first then (some first,rest) else (none,words)
    guard (!closed || cmd.isNone)
    let groups := files.splitOn "--"
    guard (!groups.any List.isEmpty)
    match cmd,groups with
    | none,[fs] => some (check fs [] closed)
    | none,[fs,call] => some (check fs call closed)
    | some "fill",[fs] => some (fill fs 1)
    | some "fill",[fs,[n]] => n.toNat?.map (fill fs)
    | some "compare",[a,b] => some (compare a b [])
    | some "compare",[a,b,c] => some (compare a b c)
    | some "exchange",[a,b] => some (exchange a b [] [])
    | some "exchange",[a,b,c] => some (exchange a b c [])
    | some "exchange",[a,b,c,call] => some (exchange a b c call)
    | _,_ => none
  let some go := go | IO.eprintln usage; return 2
  match ← go.run with
  | .ok code => return code
  | .error e => IO.eprintln e; return 1
