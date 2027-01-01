import Yuta.Surface_Pool

namespace Surface.Wasm.PoolCheck

def callers (r : Pool.Report) (infos : Array IR.Info) :=
  Pool.users r.bodies fun i => infos[r.origin i]?.any (·.sig.role == .closure)

-- Propagate a single witness per excluded vertex. Each vertex enters
-- the queue at most once, including the indirect-call vertex.
def propagate (users : Array (List Nat)) (errors : Array (Option String)) :
    Array (Option Nat) := Id.run do
  let mut bad := Array.replicate users.size none
  let mut todo := #[]
  for i in [:errors.size] do
    if errors[i]?.join.isSome then
      bad := bad.setIfInBounds i (some i)
      todo := todo.push i
  for k in [:users.size] do
    let some i := todo[k]? | break
    for j in users[i]?.getD [] do
      if bad[j]?.join.isNone then
        bad := bad.setIfInBounds j (bad[i]?.join)
        todo := todo.push j
  return bad

private def quoted (s : String) :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n"
    |>.replace "\t" "\\t" |>.replace "\r" "\\r") ++ "\""

def details (names : Array String) (i : Nat) (reason : String) :=
  s!"\{\"id\":{i},\"name\":{quoted (names[i]?.getD "?")},\"reason\":{quoted reason}}"

def exclusions (r : Pool.Report) (infos : Array IR.Info)
    (direct : Array Bool) (globalError : Option String) (errors : Array (Option String)) :=
  r.originals.mapIdx fun i j =>
    if direct[j]?.getD false then some "direct reuse"
    else if infos[j]?.any (fun f => !f.rows.isEmpty || !f.tables.isEmpty) then some "rows or tables"
    else globalError <|> errors[i]?.join

def summary (r : Pool.Report) (exports : List (String × Nat)) (names : Array String)
    (excluded : Array (Option String)) (bad : Array (Option Nat))
    (removed : Array (Nat × String)) : String := Id.run do
  let labels := r.originals.map fun i => names[i]?.getD "?"
  let mut functions := #[]
  let mut entries := #[]
  for i in [:r.bodies.size] do
    let some j := bad[i]?.join | continue
    let reason := if i == j then excluded[j]?.join.getD "unknown"
      else s!"reaches {j} ({labels[j]?.getD "?"})"
    functions := functions.push (details labels i reason)
  for (name,i) in exports do
    let some j := bad[i]?.join | continue
    entries := entries.push s!"\{\"name\":{quoted name},\"id\":{i},\"reason\":{quoted (excluded[j]?.join.getD "unknown")},\"at\":{j}}"
  let dropped := removed.map fun (i,why) => details names i why
  return s!"\{\"removed\":[{String.intercalate "," dropped.toList}],\"excluded\":[{String.intercalate "," functions.toList}],\"entries\":[{String.intercalate "," entries.toList}]}"

end Surface.Wasm.PoolCheck
