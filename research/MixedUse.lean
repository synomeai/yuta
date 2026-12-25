import research.GradeCases

namespace GradeContracts.MixedUse
open YutaCore YutaUsage YutaRun

theorem exactly (d : D) : Accept mix d ↔ d.get 1 = 1 := by
  rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem repeated (d : D) : Repeatable mix d ↔ d.get 1 = 0 := by
  unfold Repeatable
  rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- A supplier must meet every permitted use, even if today's consumer
-- happens to use only the live path.
theorem supply (q d : D) :
    (∀ v, Accept mix v → Accept q (v * d)) ↔
    Accept q d ∧ Accept q (mix * d) := by
  constructor
  · intro h
    exact ⟨by simpa only [Rig.om] using h 1 (by decide), h mix (by decide)⟩
  · intro h v hv
    rcases casesD v with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact h.2 | rw [Rig.om]; exact h.1 | exact absurd hv (by decide)

theorem noExclusive (d : D) (q : D) (h : q = 1 ∨ q = erased)
    (ok : ∀ v, Accept mix v → Accept q (v * d)) : False := by
  have x := (supply q d).mp ok
  rcases h with rfl|rfl <;>
    rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> exact absurd x (by decide)

-- Two local contributions to a mixed demand. Exactly one supplies
-- the live path, the other can carry arbitrary erased demand.
theorem route (a b : D) : Accept mix (a + b) ↔
    (Accept mix a ∧ Accept ghost b) ∨ (Accept ghost a ∧ Accept mix b) := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem forward (a b : D) : Accept mix (a * b) ↔ Accept mix a ∧ Accept mix b := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- x : reusable A → A. Return a closure y ↦ x y, with either call policy.
def wrap (k : Calls) : Term 2 := .lam k l (.var 1) (.app (.var 1) (.var 0))
def arrow (k : Calls) : Term 2 := .pi k l (.var 1) (.var 2)
def body : Plan 3 := .app l (.var 1) (.var 0)
def plan : Plan 2 := .lam l body
def code := Code.lam true (.app (.slot 1) (.slot 0))

theorem identical (k : Calls) :
    YutaCheck.check 64 shared (wrap k) (arrow k) = .ok plan ∧
    Accept mix (plan.demand 0) ∧ emit plan = some code := by
  cases k <;> exact ⟨rfl,by decide,rfl⟩

theorem distinct (k : Calls) :
    (k = .many → Repeatable mix (body.demand 1)) ↔ k = .once := by
  rw [repeated]; cases k <;> decide

-- Use a concrete identity closure for x. Evaluate the wrapper once;
-- invoke the result twice with different arguments.
def idVal := Value.closure true (.slot 0) []
def arg (n : UInt8) := Value.atom .request n
def call (i : Nat) := Code.app (.slot 0) (.slot i)
theorem twiceVM (a b : UInt8) :
    (do
      let w ← eval 8 [idVal, .absent] code
      eval 8 [w, arg a, arg b] (.pair (call 1) (call 2))) =
      .ok (.pair (arg a) (arg b)) := rfl

-- Conversely a single syntactic slot passed to a reusable argument
-- is charged many even when its particular callee is the identity.
def viaId : Term 2 := .app (.lam .many u (wk fn) (.var 0)) (.var 0)
def viaPlan : Plan 2 := .app u (.lam u (.var 0)) (.var 0)
theorem conservative :
    YutaCheck.check 64 shared viaId (wk fn) = .ok viaPlan ∧
    ¬ Accept mix (viaPlan.demand 0) ∧
    YutaCheck.check 64 shared (.var 0) (wk fn) = .ok (.var 0) ∧
    Accept mix ((Plan.var (0 : Fin 2)).demand 0) := ⟨rfl,by decide,rfl,by decide⟩

-- A checked client binds the returned wrapper as reusable and passes
-- it both inputs. 'once' fails the same client's interface check.
def clientCtx := Ctx.bind (.bind (.bind base l (.var 0)) l (.var 1)) u
  (.pi .many l (.var 2) (.var 3))
def result : Term 4 := .sigma l l (.var 3) (.var 4)
def invoke (i : Fin 4) : Term 4 := .app (.var 0) (.var i)
def both : Term 4 := .pack result (invoke 1) (invoke 2)
def invokePlan (i : Fin 4) : Plan 4 := .app l (.var 0) (.var i)
def bothPlan : Plan 4 := .pack l l (invokePlan 1) (invokePlan 2)
theorem client :
    YutaCheck.check 64 clientCtx both result = .ok bothPlan ∧
    emit bothPlan = some (.pair (call 1) (call 2)) ∧
    (YutaCheck.check 64 shared (wrap .once) (arrow .many)).toOption = none :=
  ⟨rfl,rfl,rfl⟩

end GradeContracts.MixedUse
