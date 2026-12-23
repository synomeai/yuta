import YutaLang.Goals

/- B4.4. The receiver owns the basis and active decisions. Rebuild all
   joint rows on each edit. Inferred answers never enter the decision list. -/
namespace YutaLang.Draft
open Lean (Json toJson fromJson?)

structure Basis where
  spec : String
  source : String
  path : String
  protect : List String := []
  maxRows : Nat := 100000

abbrev Decisions := List (String × List String)

def remove (ds : Decisions) (id : String) := ds.filter (·.1 != id)

def inspect (b : Basis) (ds : Decisions) : Except String Json := do
  let pins ← Goals.parsePins (ds.flatMap Prod.snd)
  Goals.inspect b.spec b.source b.path pins

-- No dependence on the location of the decision within the active list.
theorem removeAt (pre post : Decisions) (id : String) (flags : List String)
    (fresh : ∀ d ∈ pre ++ post, d.1 ≠ id) :
    remove (pre ++ [(id,flags)] ++ post) id = pre ++ post := by
  have h : remove (pre ++ post) id = pre ++ post :=
    List.filter_eq_self.mpr (fun d hd => by simp [fresh d hd])
  have e : remove (pre ++ [(id,flags)] ++ post) id = remove (pre ++ post) id := by
    simp [remove, List.filter_append]
  rw [e,h]

private def field (j : Json) (key : String) : Except String (Array Json) := do
  (← j.getObjVal? key).getArr?

-- A binding is a branch-level choice. Protect it once via any hole of
-- that branch. Distinct branches are independent in Goals.inspect.
private def bindings (report : Json) (name : String) : Except String (List String) := do
  for g in ← field report "groups" do
    for h in ← field g "holes" do
      if (← h.getObjValAs? String "hole") == name then
        let values ← (← field g "rows").toList.mapM (fun r => r.getObjValAs? String "binding")
        return values.eraseDups
  throw s!"unknown protected hole {name}"

private def basisKey (b : Basis) : Json :=
  Json.arr #[toJson "draft-v1",toJson b.spec,toJson b.source,toJson b.protect]

private def checkpoint (b : Basis) (ds : Decisions) : Json :=
  Json.arr #[basisKey b,toJson ds]

private def valid (ds : Decisions) : Except String Unit := do
  let ids := ds.map Prod.fst
  if ids.eraseDups.length != ids.length then throw "duplicate decision id"
  for (id,flags) in ds do
    if id.isEmpty || flags.isEmpty then throw "empty decision"
    let _ ← Goals.parsePins flags

private def restore (b : Basis) (j : Json) : Except String Decisions := do
  let [key,data] := (← j.getArr?).toList | throw "invalid checkpoint"
  unless key == basisKey b do throw "stale basis"
  let ds : Decisions ← fromJson? data
  valid ds
  return ds

private def checked (b : Basis) (root : Json) (ds : Decisions) : Except String Json := do
  valid ds
  let report ← inspect b ds
  for x in b.protect do
    let before ← bindings root x
    let after ← bindings report x
    for v in before do
      unless after.contains v do throw s!"protected binding lost: {x} {v}"
  return report

-- The actual acceptance guard is also replayed, not just its projected rows.
theorem guardedWithdraw (b : Basis) (root : Json) (pre post : Decisions)
    (id : String) (flags : List String) (fresh : ∀ d ∈ pre ++ post, d.1 ≠ id) :
    checked b root (remove (pre ++ [(id,flags)] ++ post) id) = checked b root (pre ++ post) := by
  rw [removeAt pre post id flags fresh]

-- Any sequence of withdrawals is equivalent to starting with the
-- surviving decisions only. No commutativity of the decisions is assumed.
theorem removeMany (ds : Decisions) (ids : List String) :
    ids.foldl remove ds = ds.filter (fun d => !(ids.contains d.1)) := by
  induction ids generalizing ds with
  | nil => simp; exact (List.filter_eq_self.mpr (by simp)).symm
  | cons id rest ih =>
    rw [List.foldl_cons, ih]
    simp [remove, List.filter_filter, Bool.and_comm, bne]
    congr 1

theorem replayMany (b : Basis) (root : Json) (ds : Decisions) (ids : List String) :
    checked b root (ids.foldl remove ds) =
      checked b root (ds.filter (fun d => !(ids.contains d.1))) := by
  rw [removeMany]

private def response (status : String) (detail : String := "") : Json :=
  Json.mkObj [("status", toJson status), ("detail", toJson detail)]

private def issue (e : String) : Json :=
  if e.contains "budget exhausted" || e.contains "budget exceeded" ||
     e.contains "depth exhausted" || e.contains "undecided" || e.contains "unresolved:" then
    response "unknown" e
  else if e.startsWith "protected binding lost:" then response "blocked" e
  else response "rejected" e

private def edit (ds : Decisions) : List String → Except String (String × Decisions)
  | ["inspect"] => pure ("pending",ds)
  | ["withdraw",id] => do
    unless ds.any (·.1 == id) do throw "unknown decision"
    return ("withdrawn",remove ds id)
  | op::id::flags => do
    unless op == "check" || op == "commit" do throw "expected inspect, check, commit or withdraw"
    let next := ds ++ [(id,flags)]
    valid next
    return (if op == "check" then "admissible" else "committed", next)
  | _ => throw "invalid command"

private def parseArgs (b : Basis) (saved : Option String) : List String →
    Except String (Basis × Option String)
  | [] => pure (b,saved)
  | "--resume"::file::xs => do
    if saved.isSome then throw "duplicate checkpoint"
    parseArgs b (some file) xs
  | "--protect-binding"::x::xs => parseArgs { b with protect := b.protect ++ [x] } saved xs
  | "--max-rows"::n::xs => do
    let some k := n.toNat? | throw "expected row bound"
    parseArgs { b with maxRows := k } saved xs
  | _ => throw "invalid draft options"

private def send (j : Json) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn j.compress
  out.flush

private def stop (j : Json) : IO UInt32 := do
  send j
  return if (j.getObjValAs? String "status").toOption == some "unknown" then 3 else 1

def cli (args : List String) : IO UInt32 := do
  let spec::src::rest := args | return ← stop (response "invalid" "expected SPEC IMPL")
  try
    let basis : Basis := {spec := ← IO.FS.readFile spec, source := ← IO.FS.readFile src, path := src}
    let .ok (b,saved) := parseArgs basis none rest | return ← stop (response "invalid" "draft options")
    let result := inspect b []
    if let .error e := result then return ← stop (issue e)
    let .ok root := result | return 1
    let .ok groups := field root "groups" | return ← stop (response "invalid" "missing groups")
    let mut count := 0
    for g in groups do
      let .ok rows := field g "rows" | return ← stop (response "invalid" "missing rows")
      count := count + rows.size
    if count > b.maxRows then return ← stop (response "unknown" "joint row limit")
    let mut ds : Decisions := []
    if let some path := saved then
      let raw ← IO.FS.readFile path
      match Json.parse raw >>= restore b with
      | .ok rows => ds := rows
      | .error e => return ← stop (response (if e == "stale basis" then "stale" else "invalid") e)
    if let .error e := checked b root ds then return ← stop (issue e)
    let input ← IO.getStdin
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      match (Json.parse line >>= fromJson? (α := List String)) >>= edit ds with
      | .error e => send (response "invalid" e)
      | .ok (status,next) =>
        match checked b root next with
        | .error e => send (issue e)
        | .ok report =>
          if status != "admissible" then ds := next
          send (Json.mkObj [("status",toJson status),("checkpoint",checkpoint b ds),
            ("report",report)])
    return 0
  catch e => stop (response "io" e.toString)
end YutaLang.Draft
