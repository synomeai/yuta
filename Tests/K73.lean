import research.K73
open Research.K73 Yuta.K7
#guard cases4.length = 512
#guard accepted.length = 73
#guard failures.isEmpty
#guard (check 8 (fields .erased .reuse) (delayed .erased .reuse .many)).isNone
#guard (check 8 (fields .erased .reuse) (delayed .erased .reuse .once)).isSome
#guard (check 8 (fields .linear .linear) (delayed .reuse .linear .once)).isNone
#guard (check 8 (fields .reuse .linear) (delayed .reuse .linear .many)).isNone

-- A raw beta loop does not justify total normalization of arbitrary input.
namespace Research.K73.Tests
def self : Term 1 := .app (.var 0) (.var 0)
def loop : Term 0 := .lam .once .linear (.univ 0) self
def omegaTerm : Term 0 := .app loop loop
example : Conv.Path omegaTerm omegaTerm := .beta
#guard (infer .nil omegaTerm).isNone
example : infer .nil (.univ 0) = some (.univ 1) := rfl
#guard (check 12 .nil (.app (.lam .once .linear (.univ 0) (.var 0)) (.univ 0))).isNone
end Research.K73.Tests
