import research.Receive
import Lean.Data.Json

/- A small external proposal language. The receiver (not the submitted
   line) chooses the body, context, argument modes and fuel. -/
open YutaCore YutaUsage YutaCheck
open Lean (Json)
open InternalCompletion Receive.Tests

namespace Proposal

-- No raw indices: resolve names in the recipient's scope. Fresh names avoid
-- accidental capture; de Bruijn indices cannot wrap around.
private def parse : Nat → {m : Nat} → (Fin m → String) → Json → Except String (Term m)
  | 0, _, _, _ => throw "depth"
  | _+1, n, env, .str x => do
    let some i := (List.finRange n).find? (fun i => env i == x) | throw "scope"
    return .var i
  | k+1, n, env, .arr items => do
    match items.toList with
    | [.str "lam",.str x,ty,b] =>
      if x.isEmpty || (List.finRange n).any (fun i => env i == x) then throw "shadow"
      return .lam .once lin (← parse k env ty) (← parse k (Fin.cases x env) b)
    | [.str "app",f,x] => return .app (← parse k env f) (← parse k env x)
    | _ => throw "term"
  | _, _, _, _ => throw "term"

private def decode (slots : Vector String n) (env : Vector String m) (j : Json) :
    Except String (Option (YutaCore.Sub n m)) := do
  let mut images : List (String × Term m) := []
  for row in ← j.getArr? do
    let [.str name,expr] := (← row.getArr?).toList | throw "entry"
    unless slots.toList.contains name do throw "slot"
    if (images.lookup name).isSome then throw "duplicate"
    images := (name,← parse 32 env.get expr)::images
  let get := fun i => images.lookup (slots.get i)
  if complete : ∀ i, (get i).isSome then
    return some fun i => (get i).get (complete i)
  return none

private def audit {g : Ctx n} {t A : Term n} {p : Plan n}
    (a : Accepted g t A p) (h : Ctx m) (slots : Vector String n)
    (env : Vector String m) (fuel : Nat) (j : Json) : Except String String := do
  -- Optional test harness: compare the actual scoped images, including proofs.
  if let .arr #[.str "compare",l,r] := j then
    let some left ← decode slots env l | return "pending"
    let some right ← decode slots env r | return "pending"
    return if (List.finRange n).all (fun i => left i == right i) then "same-images" else "different-images"
  let some s ← decode slots env j | return "pending"
  let verdict := Receive.instantiate fuel a h s
  -- Independent check of the fully substituted term, as a regression oracle.
  let fresh := check 32 h (sub s t) (sub s A)
  match verdict with
  | .error .unknown => return "unknown"
  | .error (.rejected e) => return "rejected " ++ reprStr e ++
      (if fresh.isOk then " fresh-ok" else " fresh-failed")
  | .ok q =>
    match fresh with
    | .ok p' =>
      if p' != q.val then throw "audit-plan"
      return "accepted " ++ ((reprStr (YutaRun.emit p')).replace "\n" " ")
    | .error _ => throw "audit-recheck"

def run (task : String) (fuel : Nat) (src : String) : Except String String := do
  let j ← Json.parse src
  match task with
  | "narrow" => audit onceUsed (singleton lin) #v["shared"] #v["linear"] fuel j
  | "pair" | "erased" =>
    let h := if task == "pair" then two lin else two era
    audit pairOk h #v["queued","running","Thread"] #v["ready","current","T"] fuel j
  | "extra" =>
    audit pairOk extra #v["queued","running","Thread"] #v["unused","ready","current","T"] fuel j
  | "dispatch" =>
    audit exactPair (source era) #v["permit","queued","running","Policy","Thread"]
      #v["ticket","current","ready","R","T"] fuel j
  | "policy" =>
    audit OpenPolicy.Core.accepted OpenPolicy.Core.gamma
      #v["post","pre","inv","advance","start","State"]
      #v["next","base","P","step","seed","C"] fuel j
  | _ => throw "task"
end Proposal

def main (args : List String) : IO UInt32 := do
  let [task,fuel] := args | return 2
  let some n := fuel.toNat? | return 2
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Proposal.run task n line with
    | .ok status => IO.println status
    | .error e => IO.println ("invalid " ++ (e.replace "\n" " "))
  return 0
