import research.CSZ.OriginCases
import research.CSZ.PermissionCases
import YutaRun.Binary

-- Two source-checked inhabitants, not arbitrary VM callbacks.
namespace Z1
open YutaCore YutaUsage YutaRun Obligation
abbrev lin := Mode.pass .linear
abbrev ctx := Ctx.bind (.bind (Family.params 1) lin (.var 0)) lin (.var 1)
def output : Term 3 := .sigma lin lin (.var 2) (.var 3)
def term (i j : Fin 3) : Term 3 := .pack output (.var i) (.var j)
def plan (i j : Fin 3) : Plan 3 := .pack lin lin (.var i) (.var j)
def code (i j : Fin 3) : Code := .pair (.slot i.val) (.slot j.val)

theorem direct : Accepted ctx (term 0 1) output (plan 0 1) :=
  YutaCheck.sound (fuel := 32) (by rfl)
theorem flipped : Accepted ctx (term 1 0) output (plan 1 0) :=
  YutaCheck.sound (fuel := 32) (by rfl)
theorem demandEq : (plan 0 1).demand = (plan 1 0).demand := by
  funext i
  simp only [plan,Plan.demand]
  exact Rig.ac _ _
theorem emitPair (i j : Fin 3) : emit (plan i j) = some (code i j) := rfl

abbrev x := Value.atom .left 9
abbrev y := Value.atom .right 6
abbrev env := [x,y,Value.absent]
abbrev a := Cargo.ticket (0 : Fin 2)
abbrev b := Cargo.ticket (1 : Fin 2)
abbrev rights := Cargo.pair a (.pair b (.pair .zero .zero))
abbrev data := Permission.View.data false
def scope := Permission.cons data (Permission.cons data (fun _ => .off))
def sameView (c : Code) := Permission.Checks scope c (.pair data data)
theorem views : sameView (code 0 1) ∧ sameView (code 1 0) :=
  ⟨.pair (.var (i := 0) rfl) (.var (i := 1) rfl),
   .pair (.var (i := 1) rfl) (.var (i := 0) rfl)⟩

theorem audits :
    Audit rights env (code 0 1) (.pair x y) (.pair a b) ∧
    Audit rights env (code 1 0) (.pair y x) (.pair b a) :=
  ⟨.pair (.left (.right (.share rfl .nil))) (.slot (.here rfl) rfl rfl)
      (.slot (.next (.here rfl)) rfl rfl),
   .pair (.right (.left (.share rfl .nil))) (.slot (.next (.here rfl)) rfl rfl)
      (.slot (.here rfl) rfl rfl)⟩

theorem conserved :
    (bag rights).Perm (bag (.pair a b)) ∧ (bag rights).Perm (bag (.pair b a)) :=
  ⟨Obligation.transfer audits.1,Obligation.transfer audits.2⟩

def KeepsOrder (p : Plan 3) := ∃ c, emit p = some c ∧ Meaning.Runs env c (.pair x y)
theorem contrast : KeepsOrder (plan 0 1) ∧ ¬ KeepsOrder (plan 1 0) := by
  refine ⟨⟨_,emitPair _ _,Obligation.run audits.1⟩,?_⟩
  rintro ⟨c,e,h⟩
  rw [emitPair] at e
  cases e
  have bad := Meaning.unique h (Obligation.run audits.2)
  contradiction

theorem cannotRecover : ¬ ∃ classify : Demand 3 → Prop,
    ∀ p t, Accepted ctx t output p → (classify p.demand ↔ KeepsOrder p) := by
  rintro ⟨classify,h⟩
  have yes := (h _ _ direct).mpr contrast.1
  rw [demandEq] at yes
  exact contrast.2 ((h _ _ flipped).mp yes)

-- Observable order differs already at concrete finite VM depth.
example : eval 2 env (code 0 1) = .ok (.pair x y) ∧
    eval 2 env (code 1 0) = .ok (.pair y x) := ⟨rfl,rfl⟩
#print axioms cannotRecover
end Z1

namespace Z1
open YutaCore YutaUsage OriginGrades OriginCases YutaRun UsageTrace.VM

-- One more yes/no question separates the only two grades merged by Fits.
def atMostOnce (d : D) := rank (d.get 1) ≤ 1

theorem sixNeeded (u v : D) :
    ((∀ b, Fits b u ↔ Fits b v) ∧ (atMostOnce u ↔ atMostOnce v)) ↔ u = v := by
  refine ⟨?_,fun h => by subst v; simp⟩
  rintro ⟨f,h⟩
  obtain ⟨i,rfl⟩ := covers u
  obtain ⟨j,rfl⟩ := covers v
  have e := (exactFits _ _).mpr f
  have separate : ∀ i j : Fin 6, brief (grade i) = brief (grade j) →
      (rank ((grade i).get 1) ≤ 1 ↔ rank ((grade j).get 1) ≤ 1) → i = j := by
    decide +kernel
  exact congrArg grade (separate i j e h)

theorem encoding {A : Type} (encode : D → A) (fit : Mode → A → Prop) (one : A → Prop)
    (f : ∀ b d, fit b (encode d) ↔ Fits b d)
    (r : ∀ d, one (encode d) ↔ atMostOnce d) :
    Function.Injective encode := by
  intro x y eq
  apply (sixNeeded x y).mp
  exact ⟨fun b => by rw [← f,← f b y,eq],by rw [← r,← r y,eq]⟩

abbrev first := Code.pair (.slot 0) .absent
abbrev both := Code.pair (.slot 0) (.slot 0)

theorem actualPlans : attempt L E U = .ok mixed ∧ attempt L L U = .ok twice ∧
    emit mixed = some first ∧ emit twice = some both ∧
    (∀ b, Fits b (mixed.demand 0) ↔ Fits b (twice.demand 0)) := by
  exact ⟨rfl,rfl,rfl,rfl,(exactFits _ _).mp rfl⟩

theorem loadContrast : Limit [x] first 0 1 ∧ ¬ Limit [x] both 0 1 := by
  refine ⟨boundedLoads mixed 0 rfl,?_⟩
  intro h
  have bad := h (.pair x x) [0,0] (.pair (.slot rfl rfl) (.slot rfl rfl))
  exact (by decide : ¬ (2 ≤ 1)) bad

#print axioms encoding
#print axioms loadContrast
end Z1
