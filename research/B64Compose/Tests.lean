import research.B64Compose.Network

namespace B64Compose.Tests
open YutaCore YutaUsage YutaRun B64Derive

def ctx : Ctx 1 := .bind .nil .index (.univ 0)
def ty : Term 1 := .sigma lin lin (.var 0) (.var 1)
def swap : Stage ctx ty ty where
  fuel := 64
  term := .split (.var 0) (wk (wk ty)) (.pack (wk (wk (wk ty))) (.var 0) (.var 1))
  plan := .split lin lin (.var 0) (.pack lin lin (.var 0) (.var 1))
  code := .split (.slot 0) (.pair (.slot 0) (.slot 1))
  ok := rfl
  emitted := rfl
  gate := rfl

def twice : Chain ctx ty ty := .cons swap (.cons swap .nil)
def two := Shape.pair lin lin .other .other
example : predict [.other] twice two = some two := rfl
example : predict [.other] twice .other = none := rfl
def run : Run := fun k => Chain.drive k [.absent] twice
example (a b : UInt8) : run 8 (.pair (.atom .left a) (.atom .right b)) = .ok (.pair (.atom .left a) (.atom .right b)) := rfl
example : run 8 (.atom .left 1) = .error "not a pair" := rfl
example (a b c d : UInt8) : parallel run run 8 (.pair (.pair (.atom .left a) (.atom .right b)) (.pair (.atom .left c) (.atom .right d))) =
    .ok (.pair (.pair (.atom .left a) (.atom .right b)) (.pair (.atom .left c) (.atom .right d))) := rfl

example : run 8 (.pair .absent (.atom .right 2)) = .error "read of erased slot" := rfl

def bad : List (Fin 2) := [0,0]
example : mass bad (fun _ => 1) = mass (List.finRange 2) (fun _ => 1) := rfl
example : ¬ bad.Perm (List.finRange 2) := by
  intro p
  have h : 0 = 1 := massPerm p (fun i => i.val)
  contradiction
end B64Compose.Tests
