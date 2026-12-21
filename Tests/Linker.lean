import K11.Linker
namespace Yuta.K11.Linker.Tests

def spec := include_str "../Examples/Link/Identity.yuta"
def good := include_str "../Examples/Link/Return.yuta"
def link (s : String) := (prepare spec "keep" [("Same","keep")]).bind (· s)
def passes (s : String) := (link s).toOption.isSome

#guard passes good
#guard !passes (good.replace "Proof" "Impl")
#guard !passes (good.replace "Impl" "Proof")
#guard !passes (good.replace "Proof" "Spec")
#guard !passes (spec ++ good)
#guard !passes (good ++ good)
#guard !passes (good.replace "same : Same(keep)" "same : Id")
#guard (prepare spec "keep" []).toOption.isNone
#guard (prepare spec "keep" [("Same","other")]).toOption.isNone
#guard (prepare spec "keep" [("Missing","keep")]).toOption.isNone
#guard !passes (good.replace "Same(keep)" "Same(missing)")
-- A well-typed proof of the same law about another function is insufficient.
def other := "Impl { fn other : Id = lam many index A:U0. lam once linear x:A. x; }"
#guard !passes (other ++ good.replace "Same(keep)" "Same(other)")
#guard !passes (good ++ "Impl { fn leak : Id = same; }")
#guard !passes (good ++ "Impl { fn leak : Same(keep) = same; }")
#guard (do
  let c ← (link good).toOption
  let f ← K7.run 32 [] c.code
  let .atom x ← K7.run 32 [f,.atom 17] (.app (.var 0) (.var 1)) | none
  return x) == some 17

end Yuta.K11.Linker.Tests

namespace Yuta.K11.Linker.Tests
-- The same file can be checked against two independently prepared scopes.
-- Changing the trusted goal must not reuse success by declaration name.
def different := spec.replace "P(f(A,x))" "A"
#guard (prepare different "keep" [("Same","keep")]).toOption.isSome
#guard ((prepare different "keep" [("Same","keep")]).bind (· good)).toOption.isNone
#guard passes (good.replace "fn same" "fn evidence")
#guard passes (good.replace "fn same" "fn evidence" ++
  "Proof { fn again : Same(keep) = evidence; }")
#guard (do
  let c ← (link good).toOption
  let d ← (link (good.replace "fn same" "fn evidence")).toOption
  return decide (c.term = d.term)) == some true
end Yuta.K11.Linker.Tests
