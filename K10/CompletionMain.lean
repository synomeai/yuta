import K10.Completion
open Yuta.K10 Retry Storage.Completion

def main (args : List String) : IO UInt32 := do
  let cmd :: file :: a :: b :: rest := args
    | IO.eprintln "usage: k104 check|acquire|run FILE FIRST SECOND [REPLY REPLY] MODE RULES..."
      return 2
  try
    let src ← IO.FS.readFile file
    let grant : Research.K70.Rights.Ticket := ⟨fixed.key,.owner⟩
    let result := match cmd,rest with
      | "check",rs => demo src a b rs none none
      | "acquire",rs => demo src a b rs (some grant) none
      | "run",x :: y :: rs => do
        demo src a b rs (some grant) (some (scripted (← reply x) (← reply y)))
      | _,_ => .error "expected check, acquire or run with two replies"
    match result with
    | .ok msg => IO.println msg; return 0
    | .error msg => IO.eprintln msg; return 1
  catch e =>
    IO.eprintln e.toString
    return 1
