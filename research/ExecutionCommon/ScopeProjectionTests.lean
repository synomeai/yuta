import ScopeProjection

namespace UnifiedRelease.Tests
open ReadSub

-- Only position 2 remains, renamed to 0. Owner 1 is absent as a name,
-- but its value is reachable through 2. Owner 3 has no surviving reader.
private def aliases : ReadSub.Sub
  | 1 => [(1,false),(2,true)]
  | 3 => [(3,false)]
  | _ => []

private def before : Need := ⟨(· == 2),fun _ _ => false⟩
private def after : Need := ⟨(· == 0),fun _ _ => false⟩
private def reduced := compose (endpoints (· == 2) (fun _ => 0)) aliases

#guard reduced 1 == [(0,true)]
#guard reduced 3 == []
#guard drops before aliases [1,3] == [3]
#guard drops after reduced [1,3] == [3]
-- Replacing the interior route by a direct route changes the answer.
#guard drops after (fun _ => [(0,false)]) [1,3] == [1,3]

end UnifiedRelease.Tests
