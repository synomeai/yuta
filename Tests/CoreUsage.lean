import YutaCore.UsageLaws

namespace YutaCore.UsageTests
open YutaUsage
def lin : Mode := .pass .linear
def gone : Mode := .pass .erased
def ghost : Mode := .pass .ghostReuse
def shared : Mode := .pass .reuse

-- Independent table in order 00, 10, 11, ω0, ω1, ωω.
def grades : List D := [0,pair 1 0 (by decide),1,pair .many 0 (by decide),
  pair .many 1 (by decide),pair .many .many (by decide)]
def row (b : Mode) := grades.map fun d => decide (Fits b d)
#guard row .index == [true,false,false,false,false,false]
#guard row gone   == [false,true,false,false,false,false]
#guard row lin    == [false,false,true,false,false,false]
#guard row ghost  == [true,true,false,true,false,false]
#guard row shared == [true,true,true,true,true,true]

theorem singleUse : Fits lin 1 := by decide
theorem erasedUse : Fits gone (pair 1 0 (by decide)) := by decide
theorem zeroUse : Fits .index 0 := by decide

-- The type parameter is both a domain and a result type. Neither consumes it.
def polyId : Term 0 := .lam .many .index (.univ 0) (.lam .once lin (.var 0) (.var 0))
def idTy : Term 0 := .pi .many .index (.univ 0) (.pi .once lin (.var 0) (.var 1))
theorem polyOk : Accepted .nil polyId idTy (.lam .index (.lam lin (.var 0))) := by
  have h : Typed .nil polyId idTy :=
    .lam .univ .refl (.lam (.var 0) .refl (.var 0))
  refine ⟨h.inContext .nil,.nil,?_,?_,.lam (.lam .var singleUse ?_) zeroUse ?_,?_⟩
  · simp [polyId,lin,Valid,Allows,PassMode.many]
  · simp [idTy,lin,Valid,Allows,PassMode.many]
  · intro h; cases h
  · exact fun _ i => Fin.elim0 i
  · exact fun i => Fin.elim0 i

-- Typed but consumes its linear argument zero times.
def dropArg : Term 0 := .lam .once lin (.univ 0) (.univ 0)
example : HasType .nil dropArg (.pi .once lin (.univ 0) (.univ 1)) :=
  (Typed.lam .univ .refl .univ).inContext .nil

theorem dropRejected : ¬ Uses .nil true dropArg p := by
  intro h
  cases h with
  | lam t fit _ =>
    cases t
    exact (by decide : ¬ Fits lin 0) fit

-- Same variable supplied twice to linear fields.
def one (b : Mode) := Ctx.bind .nil b (.univ 0)
def two : Term 1 := .sigma lin lin (.univ 0) (.univ 0)
def duplicate : Term 1 := .pack two (.var 0) (.var 0)
theorem oneWF (b : Mode) : WellFormed (one b) := .bind .nil ⟨1,_,.univ,Path.refl.join⟩
example : HasType (one lin) duplicate two := by
  have h : Typed (one lin) duplicate two :=
    .pack (.sigma .univ .refl .univ .refl) .refl .refl
      (.var 0) Path.refl.join (.var 0) Path.refl.join
  exact h.inContext (oneWF _)

theorem duplicateRejected : ¬ Accepted (one lin) duplicate two p := by
  intro h
  have d : Uses (one lin) true duplicate (.pack lin lin (.var 0) (.var 0)) :=
    .pack .refl .var .var
  have f := h.budget 0
  rw [h.usage.agree (Maps.identity _) d] at f
  exact (by decide : ¬ Fits lin (1+1)) f

-- A single reference passes the outer budget, but could be replayed.
def closure (k : Calls) : Term 1 := .lam k .index (.univ 0) (.var 1)
example : HasType (one lin) (closure .many) (.pi .many .index (.univ 0) (.univ 0)) := by
  have h : Typed (one lin) (closure .many) (.pi .many .index (.univ 0) (.univ 0)) :=
    .lam .univ .refl (.var 1)
  exact h.inContext (oneWF _)
example : Budget (one lin) (Plan.lam .index (.var 1)).demand := by
  intro i
  have e : i = 0 := by omega
  subst i
  exact singleUse
example : Uses (one lin) true (closure .once) (.lam .index (.var 1)) :=
  .lam .var zeroUse (by intro h; cases h)
example : ¬ Uses (one lin) true (closure .many) p := by
  intro h
  cases h with
  | lam t _ cap =>
    cases t
    rcases cap rfl 0 with e|e <;> contradiction

-- Runtime extraction of erased evidence fails even at a single occurrence.
example : ¬ Uses .nil true (.lam .once gone (.univ 0) (.var 0)) p := by
  intro h
  cases h with
  | lam t fit _ =>
    cases t
    exact (by decide : ¬ Fits gone 1) fit

-- An argument passed to an erased parameter is logically consumed once.
def sink : Term 0 := .pi .once gone (.univ 0) (.univ 0)
def env := Ctx.bind (.bind .nil lin sink) gone (.univ 0)
def applied : Term 2 := .app (.var 1) (.var 0)
def plan : Plan 2 := .app gone (.var 1) (.var 0)
theorem sinkOk : Accepted env applied (.univ 0) plan := by
  have wf : WellFormed env := .bind (.bind .nil
    ⟨1,_,.pi .univ .refl .univ .refl,Path.refl.join⟩) ⟨1,_,.univ,Path.refl.join⟩
  have h : Typed env applied (.univ 0) :=
    .app (B := .univ 0) (.var 1) .refl (.var 0) Path.refl.join
  refine ⟨h.inContext wf,.bind (.bind .nil ?_ ?_) ?_ ?_,?_,?_,.app (.var 1) .refl .var .var,?_⟩
  all_goals try simp [sink,lin,gone,Valid,Allows,PassMode.many,applied]
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · decide
  · decide
example : plan.demand 0 = pair 1 0 (by decide) := sinkOk.exact 0 rfl
example : plan.demand 1 = 1 := sinkOk.exact 1 rfl
example : plan.reads 0 = false := sinkOk.silent 0 rfl
example : plan.reads 1 = true := by rfl

-- When both fields are erased the same witness still cannot fill both.
def erasedPair : Term 1 := .sigma gone gone (.univ 0) (.univ 0)
def twice : Term 1 := .pack erasedPair (.var 0) (.var 0)
def bothGone : Plan 1 := .pack gone gone (.var 0) (.var 0)
theorem twiceUsage (b : Mode) : Uses (one b) true twice bothGone :=
  .pack .refl .var .var
example : ¬ Accepted (one gone) twice erasedPair p := by
  intro h
  have f := h.budget 0
  rw [h.usage.agree (Maps.identity _) (twiceUsage _)] at f
  exact (by decide : ¬ Fits gone (bothGone.demand 0)) f
example : Budget (one ghost) bothGone.demand := by
  intro i
  have e : i = 0 := by omega
  subst i
  decide

-- An erased capture cannot be replayed just because its runtime demand is zero.
def bundled : Term 2 :=
  .pack (.sigma gone .index (.univ 0) (.univ 0)) (.var 1) (.var 0)
def bundledPlan : Plan 2 := .pack gone .index (.var 1) .missing
theorem bundles : Uses (.bind (one gone) .index (.univ 0)) true bundled bundledPlan :=
  .pack .refl .var .skip
example : bundledPlan.reads 1 = false := by rfl
example : Uses (one gone) true (.lam .once .index (.univ 0) bundled)
    (.lam .index bundledPlan) := .lam bundles (by decide) (by intro h; cases h)
example : ¬ Uses (one gone) true (.lam .many .index (.univ 0) bundled) p := by
  intro h
  cases h with
  | lam t _ cap =>
    have e := t.agree (Maps.identity _) bundles
    rw [e] at cap
    rcases cap rfl 0 with z|z <;> contradiction

-- Unpacking a dependent pair. The body repacks the two slots in order.
def sigTy : Term n := .sigma .index lin (.univ 2) (.var 0)
def repack : Term 1 := .split (.var 0) sigTy (.pack sigTy (.var 1) (.var 0))
def repackPlan : Plan 1 := .split .index lin (.var 0) (.pack .index lin .missing (.var 0))
def pairEnv := Ctx.bind .nil lin sigTy

theorem repackOk : Accepted pairEnv repack sigTy repackPlan := by
  have s {n : Nat} (g : Ctx n) : Typed g sigTy (.univ 3) :=
    .sigma (i := 3) (j := 2) .univ .refl (.var 0) .refl
  have h : Typed pairEnv repack (inst sigTy (.var 0)) :=
    .split (.var 0) .refl (s _) .refl
      (.pack (s _) .refl .refl (.var 1) Path.refl.join (.var 0) Path.refl.join)
      Path.refl.join
  refine ⟨h.inContext (.bind .nil ⟨3,_,s _,Path.refl.join⟩),
    .bind .nil ?_ ?_,?_,?_,
    .split (.var 0) .refl .var (.pack .refl .skip .var) (by decide) (by decide),?_⟩
  all_goals try simp [repack,sigTy,lin,Valid,Allows,PassMode.many]
  intro i
  have e : i = 0 := by omega
  subst i
  decide

-- Even with the correct type, the first slot of an index pair is not a value.
def hiddenPair : Term 0 := .sigma .index .index (.univ 0) (.univ 0)
def hiddenEnv := Ctx.bind .nil lin hiddenPair
def leak : Term 1 := .split (.var 0) (.univ 0) (.var 1)
example : HasType hiddenEnv leak (.univ 0) := by
  have h : Typed hiddenEnv leak (inst (.univ 0) (.var 0)) :=
    .split (.var 0) .refl .univ .refl (.var 1) Path.refl.join
  exact h.inContext (.bind .nil ⟨1,_,.sigma .univ .refl .univ .refl,Path.refl.join⟩)
example : ¬ Uses hiddenEnv true leak p := by
  intro h
  cases h with
  | split r head _ body left _ =>
    cases r
    obtain ⟨rfl,_,_,_⟩ := (confluence (Path.refl (t := wk hiddenPair)) head).sigmaParts
    cases body
    exact (by decide : ¬ Fits .index 1) left

-- Invalid sharing permission remains visible even within a type-only subtree.
def badTy : Term 0 := .pi .many shared (.pi .once lin (.univ 0) (.univ 0)) (.univ 0)
example : Uses .nil true badTy .missing := .pi
example : ¬ Valid badTy := by
  intro h
  obtain ⟨_,p,k⟩ := h.1 rfl
  obtain ⟨_,_,rfl,_,_⟩ := piHead p
  contradiction

end YutaCore.UsageTests
