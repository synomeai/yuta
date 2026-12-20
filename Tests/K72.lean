import research.K72

namespace Research.K72.Tests
open K71

def w : World := ⟨sample,.free,42⟩
def tree := lower (client 3)
def machine := emit (erase tree)
def result (a : Allow) := execute primary.run a (primary.erase w) machine

#guard valid .free tree
#guard !valid .free (.ask .acquire 3 (.ret .owned) (.ret .owned))
#guard !valid .loan (.ask .close 3 (.ret .owned) (.ret .owned))
#guard !valid .loan (forged 3)
#guard !valid .owned (.ask .acquire 3 (.ret .owned) (.ret .free))
#guard !valid .loan (.ask .close 3 (.ret .owned) (lower (once .lend 3)))

#guard (result allowAll).state.p == .owned
#guard (result (deny .acquire)).state.p == .free
#guard (result (deny .lend)).state.p == .owned
#guard (result (deny .peek)).state.p == .loan
#guard (result (deny .close)).state.p == .loan
#guard (result (deny .peek)).log =
  [(.acquire,3,some none),(.lend,3,some none),(.peek,3,none)]
#guard (result (deny .close)).log =
  [(.acquire,3,some none),(.lend,3,some none),(.peek,3,some (some 42)),(.close,3,none)]
#guard (result allowAll).log =
  (execute secondary.run allowAll (secondary.erase w) machine).log

-- Phase validation alone does not check addresses.
#guard valid .free (lower (client 4))
#guard (run spec allowAll w (lower (client 4))).log = [(.acquire,4,none)]

-- Merging exits early loses a caller's retry. Keeping the request twice
-- unconditionally would also be wrong on success.
def retryCode := emit (linkCode (fun q => erase (exits q)) (lower (recover 3)))
def loan : Store := ⟨3,.loan,42⟩
#guard (execute direct allowAll loan retryCode).log = [(.close,3,some none)]
#guard (execute direct (deny .close) loan retryCode).log = [(.close,3,none),(.close,3,none)]
#guard (execute direct (deny .close) loan (emit (erase (lower (recover 3))))).log =
  [(.close,3,none)]

end Research.K72.Tests
