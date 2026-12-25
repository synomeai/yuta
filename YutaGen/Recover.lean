import YutaGen.Generate

/-! Derive descriptive laws for the Store calling convention from checked
implementations. Only the ordinary checker is trusted for the emitted laws. -/
namespace YutaGen.Recover
open YutaCore YutaUsage YutaLang

/-- Retain exactly the observations shared by every sample. -/
def common [DecidableEq α] (first : List α) (rest : List (List α)) :=
  first.filter fun a => rest.all fun xs => decide (a ∈ xs)

theorem mem_common [DecidableEq α] {x : α} {first : List α} {rest : List (List α)} :
    x ∈ common first rest ↔ ∀ xs ∈ first :: rest, x ∈ xs := by
  simp [common, List.mem_filter, List.all_eq_true]

theorem greatest [DecidableEq α] {laws first : List α} {rest : List (List α)} :
    laws ⊆ common first rest ↔ ∀ xs ∈ first :: rest, laws ⊆ xs := by
  constructor
  · intro h xs hx a ha
    exact mem_common.mp (h ha) xs hx
  · intro h a ha
    exact mem_common.mpr fun xs hx => h xs hx ha

structure Fact where
  reply : String
  spare : String
  left : String
  right : String
  deriving DecidableEq

private def call (op reply : String) := s!"{op}(A,C,{reply},t,v,pack(Cells(A),l,r))"

-- Symbols in the abstract call, in reverse binder order. No test integers.
private def leaf : Term 6 → E String
  | .var i => match i.val with
    | 0 => return "r"
    | 1 => return "l"
    | 2 => return "v"
    | _ => throw "unexpected data source"
  | _ => throw "unsupported symbolic output"

private def observe (fuel : Nat) (ds : Defs) (op reply : String) : E Fact := do
  let raw ← Std.Internal.Parsec.String.Parser.run (expr <* Std.Internal.Parsec.eof) (call op reply)
  let t ← lower ds ["r","l","v","t","C","A"] 6 raw
  let nf ← (YutaCheck.norm fuel t).mapError reprStr
  let .pack _ (.var token) (.pack _ x (.pack _ y z)) := nf.val
    | throw "unsupported State normal form"
  unless token.val == 3 do throw "changed ticket"
  let a ← leaf x
  let b ← leaf y
  let c ← leaf z
  unless [a,b,c].Nodup do throw "non-permutation"
  return ⟨reply,a,b,c⟩

private def Fact.result (f : Fact) :=
  s!"pack(State(A,C),t,pack(Receipt(A),{f.spare},pack(Cells(A),{f.left},{f.right})))"

private def describe (fuel : Nat) (base : Block) (op src : String) :
    E (Term 0 × List Fact) := do
  let [.provider p] ← parse src | throw "expected one Impl"
  unless p.role == .impl do throw "expected Impl"
  let pkg ← load fuel [base,.provider p] "Store"
  let _ ← assemble fuel pkg [p.label]
  let ds ← resolve pkg [p.label]
  let [i] := List.finRange pkg.spec.tel.n | throw "expected one operation"
  let t := (ds i).stamp.image
  let obs ← ["Granted","Denied"].mapM (observe fuel ((op,t)::pkg.spec.defs) op)
  return (t,obs)

private def contract (base op : String) (facts : List Fact) : String :=
  let params := facts.map fun f =>
    if f.reply == "Granted" then "pi index ok: State(A,C)." else "pi index no: State(A,C)."
  let expected := String.intercalate ",\n                                " (facts.map (·.result))
  let actual := String.intercalate "," (facts.map fun f => call op f.reply)
  (base.trimAsciiEnd.dropEnd 1).trimAsciiEnd.toString ++
    "\n\n  fn erase outcomes(index A: U0, index C: U0, index t: C, index v: A, index l: A, index r: A,\n" ++
    "                    index P: " ++ String.intercalate " " params ++ " U0,\n" ++
    "                    linear h: P(" ++ expected ++ ")):\n    P(" ++ actual ++ ");\n}\n"

-- A richer vocabulary than whole-output equality. These are diagnostics,
-- not extra laws silently inserted into the receiver's contract.
private def properties (facts : List Fact) : List String := Id.run do
  let fields := facts.flatMap fun f =>
    [(f.reply ++ ".spare",f.spare),(f.reply ++ ".left",f.left),(f.reply ++ ".right",f.right)]
  let mut result := fields.map fun (key,v) => key ++ "=" ++ v
  for (a,x) in fields do
    for (b,y) in fields do
      if a.startsWith "Granted." && b.startsWith "Denied." && x == y then
        result := result ++ [a ++ "=" ++ b]
  return result

private def inspectSources (base : String) (sources : List String) (fuel : Nat) :
    E (String × List (Term 0 × List Fact)) := do
  let [.spec "Store" fields] ← parse base | throw "expected Spec Store interface"
  let [op] := fields.filter (·.mode.isSome) | throw "supply only the operation signature"
  unless op.mode == some (.pass .reuse) do throw "expected reusable operation"
  let samples ← sources.mapM (describe fuel (.spec "Store" fields) op.name)
  return (op.name,samples)

def compareSources (base : String) (sources : List String) (fuel : Nat) : E (List String) := do
  let (_,samples) ← inspectSources base sources fuel
  let first::others := samples.map (fun s => properties s.2) | throw "missing implementation"
  return common first others

def recover (base : String) (sources : List String) (fuel : Nat) : E (String × Report) := do
  let (op,samples) ← inspectSources base sources fuel
  let first::others := samples | throw "missing implementation"
  let facts := common first.2 (others.map Prod.snd)
  if facts.isEmpty then throw "no shared whole-branch law"
  let src := contract base op facts
  let mut stats := ["descriptive only: " ++ String.intercalate "," (facts.map (·.reply))]
  for f in first.2 do
    unless facts.contains f do stats := stats ++ [s!"disagreement: {f.reply}"]
  let mut results := []
  for sample in samples, original in sources, i in [1:samples.length+1] do
    -- An external review criterion, never a constraint on descriptive inference.
    for f in sample.2 do
      if f.reply == "Denied" && (f.left != "l" || f.right != "r") then
        stats := stats ++ [s!"input {i}: Denied violates cell preservation: left={f.left} right={f.right}"]
    let report ← complete src fuel (some (original,sample.1))
    let [solution] := report.results | throw "could not obtain a unique witness"
    results := solution :: results
  return (src,⟨[],stats,results.reverse⟩)

end YutaGen.Recover
