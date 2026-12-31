import Tests.SourceProof.Approval

/-! Boundary checks for the linked reader. -/
namespace Right.Boundary17
open Surface Reread

/-- The log of a kernel contains no assertion about an independently
supplied elaborator dictionary. Even the underlying kernel is unchanged. -/
def extra (w : World) : World :=
  {w with fns := [], defs := [(freshName 0, .univ 0)]}

theorem logInsufficient (w : World) (qs : List Site) :
    (extra w).env.kernel = w.env.kernel ∧
      ¬ Worlds.Base w.env.kernel qs (site [] (extra w) w.env.kernel {} {}) := by
  refine ⟨rfl,fun h => ?_⟩
  have p := h.made.known.defs (freshName 0) (.univ 0) (by
    change (running (extra w)).lookup (freshName 0) = _
    simp [running,extra])
  exact p.1.1 0 rfl

#print axioms logInsufficient
#print axioms Surface.Reread.entryScope
#print axioms Surface.Reread.addressSub_eq
#print axioms Surface.Reread.shareEntries_eq
#print axioms Surface.Reread.placedMember?
#print axioms Surface.Reread.fitAddresses?
#print axioms Surface.Reread.acceptedWith
#print axioms Surface.accepted

def linked := "Spec Q { data N { Z; S(N); } fn make: N; }
Impl I : Q { fn make { Z } }
Spec U { use Q; fn get: N { make } }"

def run : IO Unit := do
  let ms ← IO.ofExcept (parse "parts" linked)
  let b ← IO.ofExcept (Surface.build ms)
  unless !b.substitutions.isEmpty && b.core.env.kernel.module.items.all (·.body.isSome) do
    throw (.userError "expected completed link")
  IO.ofExcept (everything ms b)
  let dup := ms ++ ms
  unless (Surface.build dup).isOk == false do throw (.userError "duplicate admitted by build")
  -- A trace of the original source no longer covers a doubled input.
  if (everything dup b).isOk then throw (.userError "duplicate scope replayed")
  let other ← IO.ofExcept (parse "changed" (linked.replace "{ Z }" "{ S(Z) }"))
  unless !(everything other b).isOk do throw (.userError "changed implementation")
  if (everything (ms ++ other) b).isOk || (everything (other ++ ms) b).isOk then
    throw (.userError "conflicting copies replayed")
  for src in ["fn refl(n: N): N { n }", "fn F(n: N): N { n }",
              "fn f(refl: N): N { Z }", "fn f(F: N): N { Z }"] do
    if (parse "name" ("Spec M { data N { Z; } " ++ src ++ " }")).isOk then
      throw (.userError s!"unexpected parsed name: {src}")

#eval run
end Right.Boundary17
