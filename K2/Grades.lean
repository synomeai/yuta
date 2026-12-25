import YutaUsage.Matrix

/-! The K1 experiments use the grades and substitution matrices of YutaUsage. -/
namespace Yuta.K1

export YutaUsage (Q Rig rank addMono mulMono Grade D pair six pairEta
  Vec Mat total totalZero totalPlus factor swapSum act mul basis eye
  act_add act_scale select act_basis identity compose assoc total_get channel)

namespace Q
export YutaUsage.Q (none once many)
end Q

namespace Rig
export YutaUsage.Rig (za ac aa zm om mc ma dist)
end Rig

namespace Grade
export YutaUsage.Grade (ext)
end Grade

abbrev Refined := Grade 3

end Yuta.K1
