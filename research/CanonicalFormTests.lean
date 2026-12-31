import research.EnvironmentCanonical

namespace Yuta.Metatheory.Canonical.Tests
open Yuta.Term Expr

def N := fam "N" []
def E := fam "E" []
def zero := intro "N" 0 []
def one := intro "N" 1 [zero]

def table : Yuta.Term.E Env := do
  let d ← declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let d ← declare d "E" ⟨[],[]⟩
  let d ← equality d "R" N
  d.extend ⟨"c",⟨.pass .reuse,N⟩,.definition zero⟩

-- The theorems speak about an environment the audit accepts, with an empty
-- family, an equality family and a definition.
def accepted : Yuta.Term.E Bool := do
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
example : normal (global "c") = false := by simp [normal]
#guard (do return (← computeAt 5 (expanded (← table) (global "c"))) == zero : Yuta.Term.E Bool).toOption == some true

example : ¬ Join zero one := fun h =>
  absurd (h.unique (by simp [zero,normal]) (by simp [zero,one,normal])) (by simp [zero,one])
end Yuta.Metatheory.Canonical.Tests
