import research.CheckerRuleCanonical

namespace UK3.Canonical.Tests
open UK2 Expr

def N := fam "N" []
def E := fam "E" []
def zero := intro "N" 0 []
def one := intro "N" 1 [zero]

def table : UK2.E Env := do
  let d ← declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let d ← declare d "E" ⟨[],[]⟩
  let d ← equality d "R" N
  d.extend ⟨"c",⟨.pass .reuse,N⟩,.definition zero⟩

-- The theorems speak about an environment the audit accepts, with an empty
-- family, an equality family and a definition.
def accepted : UK2.E Bool := do
  let d ← table
  d.audit
  Request.check ⟨[],N⟩ d (global "c")
  Request.check ⟨[],fam "R" [one,one]⟩ d (reflAt "R" one)
  Request.check ⟨[],pi .once lin E (fam "R" [zero,one])⟩ d
    (lam .once lin E (elim "E" [] (lam .many .index E (fam "R" [zero,one])) [] (var 0)))
  let some (_,f) := d.families.lookup "E" | return false
  return f.rows.isEmpty && !(Request.check ⟨[],fam "R" [zero,one]⟩ d (reflAt "R" one)).isOk

#guard accepted.toOption == some true

-- Expansion cannot be dropped: a definition is stuck for 'computeAt' and is not
-- a constructor, although it is a closed term of type N.
example : computeAt 5 (global "c") = .ok (global "c") := rfl
example : normal false (global "c") = false := by simp [normal]
#guard (do return (← computeAt 5 (expanded (← table) (global "c"))) == zero : UK2.E Bool).toOption == some true

example : ¬ Join zero one := fun h =>
  absurd (h.unique (allowGlobals := false) (by simp [zero,normal]) (by simp [zero,one,normal])) (by simp [zero,one])
end UK3.Canonical.Tests
