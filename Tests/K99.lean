import K99
namespace Yuta.K99.Tests
open Store K96

def sample : Verified Weak := ⟨broken,weakBroken⟩
#guard (findDamage broken).isSome
#guard (findDamage spec).isNone
#guard observe broken == some (some (.found none))
#guard observe spec == some (some (.found (some true)))
#guard observe (guardRefusal.apply sample).val == observe spec
#guard pages.all fun p => requests.all fun q =>
  (generated sample).val p q == some (spec p q)

-- Testing just one key is not a proof of sufficiency.
def hiddenBug : Op
  | p,.put true _ false => (none,p.swap)
  | p,q => spec p q
#guard (findDamage hiddenBug).isNone
#guard (hiddenBug (none,some true) (.put true true false)).2 != (none,some true)
#guard (mismatch hiddenBug).isSome
#guard (mismatch spec).isNone
#guard (mismatch (synthesize sample).val).isNone
end Yuta.K99.Tests
