import YutaCore.Matrix

/-! The K1 experiments use the grades and substitution matrices of YutaCore. -/
namespace Yuta.K1

export YutaCore (Q Rig rank addMono mulMono Grade D pair six pairEta
  Vec Mat total totalZero totalPlus factor swapSum act mul basis eye
  act_add act_scale select act_basis identity compose assoc total_get channel)

namespace Q
export YutaCore.Q (none once many)
end Q

namespace Rig
export YutaCore.Rig (za ac aa zm om mc ma dist)
end Rig

namespace Grade
export YutaCore.Grade (ext)
end Grade

abbrev Refined := Grade 3

end Yuta.K1
