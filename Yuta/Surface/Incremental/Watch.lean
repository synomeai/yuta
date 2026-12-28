import Yuta.Surface.Incremental.Session
import Std.Internal.UV.System

/-! 監視中だけ、承認した応答をプロセス内に置く。時刻の単位は ns。 -/
namespace Surface.Incremental

abbrev Run := ExceptT String IO

structure Trial where
  history : History
  enabled : Bool := true
  typeHits : Nat := 0
  typeMisses : Nat := 0
  bodyHits : Nat := 0
  bodyMisses : Nat := 0
  source : Option Origin := none
  pending : Option Previous := none
  work : Work := {}
  aux : Work := {}
  inspected : List (Entry Choose.inspect) := []
  kernelReused : Nat := 0
  attempted : Bool := false
  replayed : Nat := 0
  whole : Bool := false
  parseTime : Nat := 0
  splitTime : Nat := 0
  linkTime : Nat := 0
  readTime : Nat := 0
  parsed : Nat := 0
  accepted : Option Nat := none

abbrev Session := IO.Ref Trial

def readFiles (trial : Session) (input : Files) (start : Nat) : Run (List Module) := do
  let a := scan (← trial.get).history.files input
  let t ← IO.monoNanosNow
  trial.modify fun s =>
    {s with history.files := a.rows, parsed := a.parsed, parseTime := t-start}
  MonadExcept.ofExcept a.modules

/-- 選ばれなかった候補も、同じ入力での検査に成功していなければ調べ直す。 -/
def inspect (session : Option Session) (ms : List Module) : IO (Err (List Hole)) := do
  let some trial := session | return Choose.inspect ms
  let s ← trial.get
  let a := lookup Choose.inspect s.history.others.head? ms
  let aux := s.aux.add (count ms) a.hit
  match e : a.value with
  | .error msg =>
    trial.set {s with aux}
    return .error msg
  | .ok holes =>
    let inspected := ⟨ms,holes,a.valid.trans e⟩ :: s.inspected
    trial.set {s with aux, inspected, history.others := s.history.others.tail}
    return .ok holes

def prepare (session : Option Session) (ms : List Module) : IO (Candidate ms) := do
  let some trial := session | return ⟨build ms,rfl⟩
  let start ← IO.monoNanosNow
  let history := (← trial.get).history
  let old := history.previous
  let all := oneName ms
  let batch := split old all
  let t ← IO.monoNanosNow
  let b := combine all batch.parts
  let u ← IO.monoNanosNow
  trial.modify fun s => {s with pending := batch.next, work := batch.work, splitTime := t-start, linkTime := u-t}
  return ⟨b,(build_eq old ms).symm⟩

def finish (session : Option Session) {ms : List Module} (c : Candidate ms) (b : Built)
    (h : c.result = .ok b) : Run (CheckedWorld build ms) := do
  let some trial := session | return release (← MonadExcept.ofExcept (c.finish b h))
  let start ← IO.monoNanosNow
  let s ← trial.get
  let batch := if s.enabled && b.owed.isEmpty then
      s.history.memo.refresh b.world
    else {rows := s.history.memo}
  let result := if s.enabled then
      finishCached batch.rows build ms b (c.correct.trans h)
    else c.finish b h
  let stop ← IO.monoNanosNow
  trial.modify fun s => {s with readTime := stop-start}
  let out ← MonadExcept.ofExcept result
  trial.modify fun s =>
    {s with history.memo := batch.rows, bodyHits := batch.hits, bodyMisses := batch.misses,
            typeHits := batch.typeHits, typeMisses := batch.typeMisses,
            source := if s.enabled then origin ms out.val else none,
            history.previous := remaining s.pending, history.others := s.inspected.reverse, accepted := some stop}
  return release out

/-- 拒まれた候補からはメッセージも状態も引き継がず、通常経路に戻す。 -/
def attemptReplay (trial : Session) (ms : List Module) :
    IO (Option ((p : Builder) × CheckedWorld p ms)) := do
  let s ← trial.get
  let start ← IO.monoNanosNow
  let some src := s.history.recent.head?.bind (·.source) | return none
  let before := src.modules
  let after := ms.filter (·.of.isNone)
  unless supports before after do return none
  if ms.length != after.length && decide (before = after) then return none
  if (before.zip after).all (fun (a,b) => a.role != .spec || a.same b) &&
      src.base.any (fun base => !plausible base before after) then return none
  let s := {s with attempted := true}
  trial.set s
  let old := src.terms
  match h : replayParts old ms with
  | .error _ => return none
  | .ok (all,ps,plan) =>
    let n := plan.rows.length
    let t ← IO.monoNanosNow
    match e : combine all (.ok ps) with
    | .error _ => return none
    | .ok b =>
      let u ← IO.monoNanosNow
      let batch := s.history.memo.refresh b.world
      let .ok out := finishCached batch.rows (replay old) ms b (replay_made h e) | return none
      let stop ← IO.monoNanosNow
      trial.set {s with
        history.memo := batch.rows, bodyHits := batch.hits, bodyMisses := batch.misses,
        typeHits := batch.typeHits, typeMisses := batch.typeMisses,
        source := origin ms out.val, history.others := [],
        splitTime := t-start, linkTime := u-t, readTime := stop-u, accepted := some stop,
        kernelReused := plan.transferred, replayed := n, work := ⟨count ms - n,n,plan.probes⟩}
      return some ⟨replay old,release out⟩

def collect (files : List String) : IO Files :=
  files.mapM fun (path : String) => do return (path,← IO.FS.readFile path)

def watch (paths : List String) (script enabled : Bool)
    (check : Session → Files → Nat → Run UInt32) : IO UInt32 := do
  let mut enabled := enabled
  let mut history : History := {}
  let mut prior : Option Files := none
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    if script then
      match (← stdin.getLine).trimAscii.toString with
      | "" | "quit" => break
      | "on" => enabled := true; continue
      | "off" => enabled := false; continue
      | "clear" => history := {}; continue
      | "check" => pure ()
      | _ => IO.eprintln "watch: check | clear | on | off | quit"; return 2
    else
      if prior.isSome then IO.sleep 300
    let start ← IO.monoNanosNow
    let trial ← IO.mkRef ({enabled, history := if enabled then history else {}} : Trial)
    let mut code : UInt32 := 1
    try
      let input ← collect paths
      if !script && prior == some input then continue
      prior := some input
      match ← (check trial input start).run with
      | .error msg => IO.eprintln msg
      | .ok c => code := c
    catch e =>
      if !script && prior == some [] then continue
      prior := some []
      IO.eprintln e
    let s ← trial.get
    if enabled && code == 0 then history := s.history.retain
    let endTime ← IO.monoNanosNow
    let total := s.accepted.getD endTime - start
    let rss := (← Std.Internal.UV.System.getrusage).maxRSS
    (← IO.getStderr).flush
    IO.println s!"@watch {code} total {total} parse {s.parseTime} split {s.splitTime} link {s.linkTime} read {s.readTime} checked {s.work.checked} reused {s.work.reused} probes {s.work.probes} parsed {s.parsed} whole {s.whole} auxChecked {s.aux.checked} auxReused {s.aux.reused} attempted {s.attempted} replayed {s.replayed} kernelReused {s.kernelReused} typeHits {s.typeHits} typeMisses {s.typeMisses} bodyHits {s.bodyHits} bodyMisses {s.bodyMisses} rows {history.rows} elapsed {endTime-start} rss {rss}"
    stdout.flush
  return 0

end Surface.Incremental
