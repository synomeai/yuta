import research.K71

namespace Research.K71.Tests
open Yuta.K7

#guard (check 16 (ctx true) (client true false)).isSome
#guard (check 16 (ctx false) (client false false)).isSome
#guard source false ≠ route false
#guard source true = route true
#guard (decode (call 3 0) [.address]).isNone
#guard (decode (.split (call 1 1) (.pack (some (.var 0)) none)) [.value,.op .lend]).isNone
#guard (linked primary firstOK false sample 42).isNone
#guard (linked secondary secondOK false sample 42).isNone
#guard (linked primary firstOK true sample 42).map Trace.final = some ⟨3,.owned,42⟩
#guard (linked secondary secondOK true sample 42).map Trace.final = some (3,some false,42)
#guard (trace direct 4 ⟨3,.owned,42⟩ round).events = [(.lend,none)]
#guard (trace direct 3 ⟨3,.free,42⟩ [.acquire,.acquire]).events =
  [(.acquire,some none),(.acquire,none)]
#guard (trace repeatAcquire.run 3 ⟨3,.free,42⟩ [.acquire,.acquire]).events =
  [(.acquire,some none),(.acquire,some none)]

end Research.K71.Tests
