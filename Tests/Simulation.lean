import research.Simulation
import Tests.Candidate
import research.Cost

namespace Tests.Simulation
open Yuta Yuta.Pilot Yuta.Pilot.Examples Yuta.Pilot.Checker
open Yuta.Pilot.Simulation Tests.Candidate

-- Distinguishable fields of the same type. One is a constant function.
def op := Code.pi .unrestricted live .nat fn
def fstOp := Code.lam .unrestricted live .nat (.lam .unrestricted live .nat (.var 1))
def sndOp := Code.lam .unrestricted live .nat (.lam .unrestricted live .nat (.var 0))
def unpackOps (l r : Binder) (body : Code) :=
  Code.unpack (.pair (.sigma l r op op) fstOp sndOp) op body

def verify (source expected : Code) : Bool :=
  match project 32 source, project 32 expected with
  | .ok (a,some start), .ok (b,some finish) =>
    let rec run : Nat → Expr → Bool
      | 0, e => e == finish
      | n+1, e => match reduce e with
        | some t => run n t.val
        | none => e == finish
    a == b && run 4 start
  | _,_ => false

#guard verify (unpackOps live live (.var 1)) fstOp
#guard verify (unpackOps live live (.var 0)) sndOp
#guard !verify (unpackOps live live (.var 0)) fstOp
#guard verify (unpackOps live idx (.var 1)) fstOp
#guard verify (unpackOps idx live (.var 0)) sndOp
#guard verify (unpackOps idx idx fstOp) fstOp
#guard emitted (unpackOps idx live (.var 1)) none
#guard emitted (unpackOps live idx (.var 0)) none

-- An erased beta step under unpack, followed by pair elimination.
def mk := Code.pair (.sigma idx live op op) fstOp sndOp
def base := Code.app (.lam .unrestricted idx fn mk) idN
def nested := Code.unpack base op (.var 0)
#guard verify nested sndOp
example : Runs (raw nested) (raw sndOp) :=
  .more (.pkg .beta) (.more .split .done)
def call := Code.app (unpackOps idx live (.var 0)) idN
#guard fails call .mismatch
#guard fails (Cost.linear 32 false) .exhausted 32
#guard (check 64 (Cost.linear 32 false)).isOk
#guard (check 64 (Cost.linear 32 true)).isOk
#guard (check 32 (Cost.batch 128)).isOk

end Tests.Simulation
