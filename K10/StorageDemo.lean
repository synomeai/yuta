import K10.StorageProviders
import K10.RetryDemo

namespace Yuta.K10.Storage
open Retry

-- No unverified device escapes into the runnable package.
structure Image where
  ticket : Certificate
  run : Host → Records → Except String Observation
  correct : ∀ h xs, run h xs =
    (execute ticket h).map (fun r => Observation.mk r (xs ++ r.journal))

def select (first second : String) (x : Request) : Except String (Provider → Verified) := do
  let a ← admit (← catalog first) prior x
  let z ← admit (← catalog second) prior x
  return fun p => match p with
    | .blue => a
    | .green => z

def link (src first second : String) : Except String Image := do
  let target := if first == second then fixed else switched
  let cert ← certify src target
  let b ← bindImage cert (← parseClient.run src) target
  match select first second target.request with
  | .error msg => throw msg
  | .ok registry =>
    let v := deploy registry b
    return ⟨b,observe v.device b,client v b⟩

def display (xs : Records) :=
  "[" ++ String.intercalate ", " (xs.map fun x => s!"({x.id}, {x.content})") ++ "]"

def demo (src : String) (args : List String) : Except String String := do
  match args with
  | ["check",a,z] =>
    let img ← link src a z
    return s!"checked Impl.{img.ticket.verified.client.label}.deliver"
  | ["run",a,z,x,y] =>
    let img ← link src a z
    let o ← img.run (scripted (← reply x) (← reply y)) prior
    return s!"{printReport o.receipt}\nsaved={display o.saved}"
  | _ => throw "expected check FIRST SECOND or run FIRST SECOND REPLY REPLY"

end Yuta.K10.Storage
