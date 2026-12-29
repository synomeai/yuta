import Tests.SourceProof.Approval

/-! Boundary checks for the linked reader. -/
namespace Right.Boundary17
open Surface Reread

/-- The log of a kernel contains no assertion about an independently
supplied elaborator dictionary. Even the underlying kernel is unchanged. -/
def extra (w : World) : World :=
  {w with bySource := ⟨_,rfl⟩, fns := [], defs := [(freshName 0, .univ 0)]}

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
Library U { use Q; fn get: N { make } }"

def run : IO Unit := do
  let ms ← IO.ofExcept (parse "parts" linked)
  let b ← IO.ofExcept (Surface.build ms)
  unless !b.parts.isEmpty && b.world.env.kernel.module.items.all (·.body.isSome) do
    throw (.userError "expected completed link")
  IO.ofExcept (everything ms b)
  let dup := ms ++ ms
  unless (Surface.build dup).isOk == false do throw (.userError "duplicate admitted by build")
  -- Comparison concerns the written list, even when build would reject it.
  IO.ofExcept (everything dup b)
  let other ← IO.ofExcept (parse "changed" (linked.replace "{ Z }" "{ S(Z) }"))
  unless !(everything other b).isOk do throw (.userError "changed implementation")
  IO.println s!"conflicting copies, original first={(everything (ms ++ other) b).isOk}, changed first={(everything (other ++ ms) b).isOk}"
  for src in ["fn refl(n: N): N { n }", "fn F(n: N): N { n }",
              "fn f(refl: N): N { Z }", "fn f(F: N): N { Z }"] do
    if (parse "name" ("Library M { data N { Z; } " ++ src ++ " }")).isOk then
      throw (.userError s!"unexpected parsed name: {src}")

#eval run
end Right.Boundary17
