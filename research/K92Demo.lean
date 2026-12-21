import K92

open Yuta.K92 Yuta.K92.Examples
def outcome (t : T) : String :=
  match check ds t with
  | .ok _ => "accepted"
  | .error e => reprStr e
def value (t : T) : String :=
  match execute ds t with
  | .ok v => reprStr v
  | .error e => reprStr e

def main : IO Unit := do
  IO.println s!"program    {outcome program}"
  for n in [3,4] do
    IO.println s!"n={n}"
    IO.println s!"  run(false)   {value (executeFlip n false)}"
    IO.println s!"  wp(id,false) {value (wpFlip n false false)}"
    IO.println s!"  prove true   {outcome (certify (wpFlip n false false))}"
  IO.println s!"retry with returned ticket   {outcome (retry false)}"
  IO.println s!"retry with stale ticket      {outcome (retry true)}"
