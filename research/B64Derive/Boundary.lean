import YutaRun.Eliminate
import research.B64Derive.Simulation
import research.B64Derive.Conservation

namespace B64Derive
open YutaCore YutaUsage YutaRun YutaRun.Meaning

-- A decidable gate on the returned plan, independent of evaluation.
def fragment : {n : Nat} → Plan n → Bool
  | _, .missing | _, .var _ => true
  | _, .lam b p => b != .pass .reuse && fragment p
  | _, .app b f x => b != .pass .reuse && fragment f && (!b.live || fragment x)
  | _, .pack b d x y => b != .pass .reuse && d != .pass .reuse &&
      (!b.live || fragment x) && (!d.live || fragment y)
  | _, .split b d x y => b == .pass .linear && d == .pass .linear && fragment x && fragment y

theorem fragmentIff {n : Nat} (p : Plan n) : fragment p = true ↔ Plain p := by
  induction p with
  | missing | var => simp [fragment,Plain]
  | lam _ _ l => simp [fragment,Plain,l]
  | app b _ _ l r => cases e : b.live <;> simp [fragment,Plain,e,l,r,and_assoc]
  | pack b d _ _ l r =>
    cases e : b.live <;> cases f : d.live <;> simp [fragment,Plain,e,f,l,r,and_assoc]
  | split _ _ _ _ l r => simp [fragment,Plain,l,r,and_assoc]

theorem acceptedAutomatic {n : Nat} {Γ : Ctx n} {t A : Term n} {p : Plan n}
    {c g x h} (ok : Accepted Γ t A p) (em : emit p = some c)
    (gate : fragment p = true) (input : Represents Γ g h) (r : Before g p x) :
    ∃ v, Sim true x v ∧ (∃ m, ∀ k ≥ m, eval k h c = .ok v) ∧
      ∀ μ ρ, Admitted Γ μ h ρ → Own μ v (total ρ n) := by
  obtain ⟨v,run,sim⟩ := eraseChecked ok em input r
  exact ⟨v,sim,run.eventually,fun _ _ env => conserved ok em ((fragmentIff p).mp gate) env run⟩

theorem automatic {n fuel : Nat} {Γ : Ctx n} {t A : Term n} {p : Plan n}
    {c g x h} (ok : YutaCheck.check fuel Γ t A = .ok p) (em : emit p = some c)
    (gate : fragment p = true) (input : Represents Γ g h) (r : Before g p x) :
    ∃ v, Sim true x v ∧ (∃ m, ∀ k ≥ m, eval k h c = .ok v) ∧
      ∀ μ ρ, Admitted Γ μ h ρ → Own μ v (total ρ n) :=
  acceptedAutomatic (YutaCheck.sound ok) em gate input r

-- The actual dependent elimination interface already supplies both
-- premises about core acceptance and the emitted program.
theorem branchAutomatic {l : Direct.Elim.Local} (b : Direct.Elim.Branch l)
    {g x h} (gate : fragment b.plan = true) (input : Represents l.ctx g h)
    (r : Before g b.plan x) :
    ∃ v, Sim true x v ∧ (∃ m, ∀ k ≥ m, eval k h b.code = .ok v) ∧
      ∀ μ ρ, Admitted l.ctx μ h ρ → Own μ v (total ρ l.n) :=
  acceptedAutomatic b.checked b.emitted gate input r

namespace Examples
abbrev lin := Mode.pass .linear
abbrev ghost := Mode.pass .erased

-- A : U0, M : A → U0, x : A, proof : M(x). A checked dependent pair.
def base : Ctx 2 := .bind (.bind .nil .index (.univ 0)) lin (.var 0)
def ctx : Ctx 4 :=
  .bind (.bind (.bind (.bind .nil .index (.univ 0)) .index
    (.pi .many .index (.var 0) (.univ 0))) lin (.var 1)) ghost (.app (.var 1) (.var 0))
def ty : Term 4 := .sigma lin ghost (.var 3) (.app (.var 3) (.var 0))
def src : Term 4 := .pack ty (.var 1) (.var 0)
def plan : Plan 4 := .pack lin ghost (.var 1) (.var 0)
def code : Code := .pair (.slot 1) .absent
theorem checked : YutaCheck.check 64 ctx src ty = .ok plan := rfl
theorem erased : emit plan = some code := rfl

def fullEnv (x proof : UInt8) : List Full := [.atom .right proof,.atom .left x,.opaqueVal,.opaqueVal]
def runtime (x : UInt8) : List Value := [.absent,.atom .left x,.absent,.absent]
def weights (m : Measure) (x : UInt8) : Weights := fun i => if i = 1 then m .left x else 0

theorem concrete (x proof : UInt8) (m : Measure) :
    ∃ v, Sim true (.pair lin ghost (.atom .left x) (.atom .right proof)) v ∧
      (∃ k, ∀ i ≥ k, eval i (runtime x) code = .ok v) ∧ Own m v (m .left x) := by
  have linked : Represents ctx (fullEnv x proof) (runtime x) := by
    intro i
    match i with
    | ⟨0,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => intro h; contradiction
    | ⟨1,_⟩ => intro _; exact .atom
  have srcRun : Before (fullEnv x proof) plan
      (.pair lin ghost (.atom .left x) (.atom .right proof)) := .pair .var .var
  have valid : Admitted ctx m (runtime x) (weights m x) := by
    refine ⟨?_,rfl,?_⟩
    · intro i
      match i with
      | 0 => exact .absent
      | 1 => exact .atom
      | 2 => exact .absent
      | 3 => exact .absent
      | j+4 =>
        rw [show read (runtime x) (j+4) = .absent by simp [YutaRun.Meaning.read,runtime]]
        exact .absent
    · intro i
      match i with
      | ⟨0,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => intro h; exact absurd rfl h
      | ⟨1,_⟩ => intro _; rfl
  obtain ⟨v,h,r,b⟩ := automatic checked erased rfl linked srcRun
  refine ⟨v,h,r,?_⟩
  simpa [total,weights] using b m _ valid

-- A closed universe is accepted logically, but has no executable term.
theorem notEveryTerm :
    YutaCheck.check 64 .nil (.univ 0) (.univ 1) = .ok .missing ∧
    emit (.missing (n := 0)) = none := by exact ⟨rfl,rfl⟩

-- A function closure can retain an inaccessible proof value in its
-- backing list, so literal VM equality is strictly stronger than observation.
def arrow : Term 2 := .pi .once lin (.var 1) (.var 2)
def hidden : Ctx 2 := .bind (.bind .nil .index (.univ 0)) (.pass .ghostReuse) (.univ 0)
def idTerm : Term 2 := .lam .once lin (.var 1) (.var 0)
def idPlan : Plan 2 := .lam lin (.var 0)
def idCode : Code := .lam true (.slot 0)

theorem rawDifferent :
    YutaCheck.check 64 hidden idTerm arrow = .ok idPlan ∧ emit idPlan = some idCode ∧
    eval 1 [.absent,.absent] idCode ≠ eval 1 [.atom .left 0,.absent] idCode := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  change Except.ok (ε := String) (Value.closure true (.slot 0) [.absent,.absent]) =
    .ok (.closure true (.slot 0) [.atom .left 0,.absent]) at h
  cases h

-- The client is well typed. The injected closure is not a checked
-- implementation of its declaration: it ignores the argument and reads
-- its own capture. Merely checking that its calling mode is live won't do.
def client : Ctx 3 := .bind base lin arrow
def applyTerm : Term 3 := .app (.var 0) (.var 1)
def applyPlan : Plan 3 := .app lin (.var 0) (.var 1)
def applyCode : Code := .app (.slot 0) (.slot 1)
def foreignFn : Value := .closure true (.slot 1) [.atom .right 9]
def injected : List Value := [foreignFn,.atom .left 8,.absent]
theorem uncheckedInput :
    YutaCheck.check 64 client applyTerm (.var 2) = .ok applyPlan ∧
    emit applyPlan = some applyCode ∧ fragment applyPlan = true ∧
    eval 3 injected applyCode = .ok (.atom .right 9) ∧
    ∀ μ ρ, ¬ Admitted client μ injected ρ := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro μ ρ env
  have h : Own μ foreignFn (ρ 0) := env.1 0
  generalize ρ 0 = k at h
  cases h with
  | closure _ ok _ => exact absurd (ok.2 rfl) (by decide)
-- A successful, conserving split outside the sufficient syntax gate.
def simple : Ctx 2 := .bind (.bind .nil .index (.univ 0)) lin
  (.sigma lin .index (.var 0) (.var 1))
def first : Term 2 := .split (.var 0) (.var 2) (.var 1)
def fstPlan : Plan 2 := .split lin .index (.var 0) (.var 1)
def fstCode : Code := .split (.slot 0) (.slot 1)

theorem sufficientOnly (x : UInt8) :
    YutaCheck.check 64 simple first (.var 1) = .ok fstPlan ∧
    emit fstPlan = some fstCode ∧ fragment fstPlan = false ∧
    eval 2 [.pair (.atom .left x) .absent,.absent] fstCode = .ok (.atom .left x) := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end Examples
end B64Derive
