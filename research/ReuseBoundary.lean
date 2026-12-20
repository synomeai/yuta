import K2

/-! K4a. Reusing an image in an otherwise unchanged resource environment. -/
namespace Yuta.K2.Conv.ReuseBoundary
open Mixed K1
variable {n : Nat} {G : Env n} {v : Demand n} {b : Mode} {A : Term n}

def Fits (G : Env n) (b : Mode) (v : Demand n) :=
  Maps (extendEnv b G) G (plugMatrix v)

theorem fitsIff : Fits G b v ↔
    ∀ u, OK G u → ∀ q, Within b q → OK G (fun i => u i + q * v i) := by
  constructor
  · intro fit u ok q w
    have h : OK (extendEnv b G) (Fin.cases q u) := by
      constructor <;> intro i c <;> cases i using Fin.cases with
      | zero => first | exact (w c).1 | exact (w c).2
      | succ i => first | exact ok.1 i c | exact ok.2 i c
    have a := fit _ h
    rw [plugAct] at a
    exact a
  · intro fit u ok
    rw [plugAct]
    exact fit (outer u) ⟨fun i => ok.1 i.succ,fun i => ok.2 i.succ⟩
      (u 0) (fun c => ⟨ok.1 0 c,ok.2 0 c⟩)

theorem liveIff : Fits G .reuse v ↔ Repeatable G v := by
  rw [fitsIff]
  constructor
  · intro h u ok q
    apply h u ok q
    intro c
    generalize q.get c = a
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases a <;> decide
  · exact fun h u ok q _ => h u ok q

theorem ghostIff : Fits G .ghostReuse v ↔ Dup G v := by
  constructor
  · intro h
    exact safeOfMaps h 0 rfl
  · intro dup
    apply fitsIff.mpr
    intro u ok q w
    have z : q.get 1 = 0 := by
      have l : rank (q.get 1) ≤ 0 := (w 1).2
      generalize q.get 1 = a at *
      cases a <;> first | rfl | contradiction
    have free : Free G (fun i => q * v i) := by
      intro i c
      change _ ∨ q.get c * (v i).get c = 0
      rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
      · rcases dup i with top|zero
        · exact .inl top
        · right; rw [zero,Rig.mc,Rig.zm]
      · right; rw [z,Rig.zm]
    simpa only [Rig.om] using (repeat_iff _ _).mpr free u ok 1

theorem liveGhost : Fits G .reuse v ↔ Fits G .ghostReuse v ∧ Visible G v := by
  rw [liveIff,repeat_iff,splitFree,ghostIff]

-- One type permission suffices in both phases.
def Share (A : Term n) := Allows .reuse A

theorem shareGhost : Share A ↔ Allows .ghostReuse A := by
  rfl

theorem shareHead : Share A ↔
    (∃ i, Path A (.univ i)) ∨ (∃ u X Y, Path A (.pi .many u X Y)) := by
  constructor
  · rintro ⟨z,p,h⟩
    cases z with
    | univ => exact .inl ⟨_,p⟩
    | pi k => cases k with
      | once => contradiction
      | many => exact .inr ⟨_,_,_,p⟩
    | _ => contradiction
  · rintro (⟨_,p⟩|⟨_,_,_,p⟩) <;> exact ⟨_,p,rfl⟩

theorem onceDenied {B : Term (n+1)} : ¬ Share (.pi .once b A B) := by
  rintro ⟨_,p,h⟩
  obtain ⟨_,_,rfl⟩ := p.piHead
  contradiction

-- Any accepted summary survives insertion into an arbitrary compatible
-- open body. The ambient resources may already be used by that body.
theorem insert {Γ : Ctx n} {x X : Term n} {t T : Term (n+1)}
    {d : Demand (n+1)} {p : Plan (n+1)} {q : Plan n}
    (h : Summary (.bind Γ b A) t T d p)
    (ty : Typed Γ x X) (eq : Join X A) (f : Flow Γ x v q)
    (fit : Fits (modes Γ) b v) :
    ∃ U, Join U (inst T x) ∧
      Summary Γ (inst t x) U (act (plugMatrix v) d) (p.sub (Fin.cases q Plan.var)) := by
  have ctx : Context Γ := by cases h.context; assumption
  exact h.subst ctx (plugTransport (plugImages ty eq) f (safeOfMaps fit 0)) (fit _ h.ok)

end Yuta.K2.Conv.ReuseBoundary
