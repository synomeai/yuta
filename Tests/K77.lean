import research.K77Frame
import research.K77Linear
import research.K77Observe

namespace Research.K77.Tests
open K71 K72 K70.Rights K76.Shares Frame
def w : World := ⟨sample,.loan,42⟩
def second : Key := { sample with address := 4 }
def side : Current := fun _ => second
def held : Part 2 := full second
def s : StorePlus := ⟨primary.erase w,7⟩

theorem initial : Safe side held w := by
  intro k j
  change (add (full sample) held k j ≤ 1 ∧
    (0 < add (full sample) held k j → install side sample k.address = k))
  have ne : sample ≠ second := by decide
  have addr : second.address ≠ sample.address := by decide
  by_cases a : k = sample
  · subst k; simp [add,held,full,ne,install]
  by_cases b : k = second
  · subst k; simp [add,held,full,ne.symm,install,addr,side]
  simp [add,held,full,a,b]

example : ¬ Safe side (full sample : Part 2) w := by
  intro ok
  have e : 1 = (0 : Nat) := exclusive _ _ _ ok 0
  contradiction

example (a : Allow) (p : Plan .loan) :
    let x := run spec a w (lower p)
    let y := execute counted a s (emit (erase (lower p)))
    x.log = y.log ∧ x.state.phase = x.result ∧ Rep x.state y.state ∧ Safe side held x.state :=
  product countedOK a p (s := s) rfl initial

example : Safe side held ⟨next sample,.owned,42⟩ :=
  (liftRun countedOK allowAll (lower (recover 3)) (s := s) rfl initial).2.2.2
example : (execute counted allowAll s (emit (erase (lower (recover 3))))).state.calls = 8 := rfl
example : (execute counted (deny .close) s (emit (erase (lower (recover 3))))).state = s := rfl
example : (execute counted allowAll s (emit (erase (lower (recover 4))))).state = s := rfl
example : ¬ Safe side (full sample : Part 2) ⟨next sample,.owned,42⟩ := by
  intro h
  have e := (h sample 0).2 (by decide)
  exact (by decide : install side (next sample) sample.address ≠ sample) e

open Observe K74.State
example : possible w (onceOK 3).1 = possible w (retryOK 3).1 := possibilities sample 42
example : (drive transient 0 w (onceOK 3).1).result ≠
    (drive transient 0 w (retryOK 3).1).result := by
  obtain ⟨a,b⟩ := policyMatters sample 42
  intro e
  have bad : Phase.loan = Phase.owned := a.symm.trans (e.trans b)
  contradiction
example : ¬ partialOK (· = .stuck) (fun _ => True) :=
  fun h => h.2 .stuck rfl
example : ¬ partialOK (fun _ => False) (fun _ => True) := fun h => h.1.choose_spec
end Research.K77.Tests

namespace Research.K77.Tests
open K71 K72 Frame Linear
example (a : Allow) :
    let t := either keep
    let x := run spec a w (lower (control t))
    let y := execute counted a s (emit (erase (lower (control t))))
    ∃ v, K76.run (runner spec a) t w = some (y.log,x.state.phase,v) ∧
      ready x.state.phase v ∧ Rep x.state y.state ∧ Safe side held x.state :=
  checkedRun countedOK a (either keep) (s := s) rfl initial bothOnce
end Research.K77.Tests
