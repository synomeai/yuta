import research.ClientTree
import Tests.Strategy
import Tests.K4Open
import Tests.K4Reuse

namespace Yuta.K2.Tests.ClientTree
open Conv Conv.Strategy Resources Mixed Head

-- One client, three closed implementations of the same interface.
def api := Ctx.bind .nil .linear onceTy
def client : Term 1 := .app (.lam .once .linear (wk onceTy) (.var 0)) (.var 0)
def cached := mark 8 api client
def linked (x : Term 0) := link (fun _ => mark 8 .nil x) cached
def build (s : Policy) (x : Term 0) := rebuild s 8 .nil (inst client x) (linked x)
#guard (Conv.check 8 api client).isSome
#guard (Conv.verify 8 .nil pass onceTy).isSome
#guard build .name idOnce == some (.app rid rid)
#guard build .name pass == some (.app rid (.app rid rid))
#guard build .value pass == generate .value 8 .nil (inst client pass)
#guard (recheck 8 .nil (inst client Boundaries.noCode) (linked Boundaries.noCode)).isSome
#guard build .name Boundaries.noCode == none
#guard build .value Boundaries.noCode == none

-- Same interface is insufficient to authenticate the provider tree.
-- A stale tree bypasses the real code-generation failure.
#guard rebuild .name 8 .nil (inst client Boundaries.noCode) (linked idOnce) == some (.app rid rid)
#guard generate .name 8 .nil (inst client Boundaries.noCode) == none

-- Retain the old client under a binder, but recompute resource usage.
-- The provider returns a reusable function by consuming a linear slot.
def sharedApi := Ctx.bind .nil .reuse Reuse.manyTy
def twice : Term 1 := .lam .once .linear (.univ 0)
  (.app (.var 1) (.app (.var 1) (.var 0)))
def joined := sub (fun _ => Reuse.get) twice
def joinedTree := link (fun _ => mark 8 Reuse.ctx Reuse.get) (mark 8 sharedApi twice)
#guard (Conv.check 8 sharedApi twice).isSome
#guard (Conv.compile 8 Reuse.ctx Reuse.get).isSome
#guard (Conv.infer 8 Reuse.ctx joined).isSome
#guard (recheck 8 Reuse.ctx joined joinedTree).isNone
#guard (Conv.check 8 Reuse.ctx joined).isNone

-- Replacing an erased index leaves code unchanged, but invalidates
-- a client's old result type. Keep the original environment slots.
def plug (x : Term 2) := link (Fin.cases (mark 8 Open.make x) Tree.var)
  (mark 8 Open.scope Open.build)
def indexedBuild (x : Term 2) :=
  rebuild .name 8 Open.make (inst Open.build x) (plug x)
#guard indexedBuild Open.value == some Open.kept
#guard indexedBuild Open.alt == some Open.kept
#guard (Conv.verify 8 Open.make (inst Open.build Open.alt) (inst Open.indexed Open.value)).isNone

-- A valid tree obtained at a different budget cannot force acceptance.
#guard (recheck 2 .nil Boundaries.budgetCase (mark 1 .nil Boundaries.budgetCase)).isNone
#guard (recheck 3 .nil Boundaries.budgetCase (mark 1 .nil Boundaries.budgetCase)).isSome

theorem staleDenied : ¬ Resolved .nil (inst client Boundaries.noCode) (linked idOnce) := by
  intro bad
  have real := resolvedMark (fuel := 8) (Γ := .nil) (t := inst client Boundaries.noCode)
    (A := onceTy) rfl
  have e := bad.unique real
  change Tree.app _ _ (.bind _ _ _) = Tree.app _ _ (.app _ _ _) at e
  cases e

end Yuta.K2.Tests.ClientTree
