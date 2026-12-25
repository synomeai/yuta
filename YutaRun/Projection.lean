import YutaRun.Machine

namespace YutaRun
open YutaCore YutaUsage

def Code.reads : Code → Nat → Bool
  | .absent, _ => false
  | .slot j, i => i == j
  | .lam _ t, i => t.reads (i+1)
  | .pair a b, i | .app a b, i => a.reads i || b.reads i
  | .split p t, i => p.reads i || t.reads (i+2)

theorem emitReads {p : Plan n} {c : Code} (h : emit p = some c) (i : Fin n) :
    c.reads i.val = p.reads i := by
  induction p generalizing c with
  | missing => contradiction
  | var j =>
    cases h
    rfl
  | lam b p ih =>
    cases e : emit p <;> simp [emit,e] at h
    subst c
    exact ih e i.succ
  | app b f x l r =>
    cases a : emit f <;> cases z : b.live <;> cases d : emit x <;>
      simp [emit,a,z,d] at h
    all_goals subst c; simp [Plan.reads,Code.reads,z,l a] <;> rw [r d]
  | pack b d x y l r =>
    cases a : emit x <;> cases e : emit y <;> cases z : b.live <;> cases w : d.live <;>
      simp [emit,a,e,z,w] at h
    all_goals subst c; simp [Plan.reads,Code.reads,z,w] <;> try rw [l a]
    all_goals try rw [r e]
  | split b d x y l r =>
    cases a : emit x <;> cases e : emit y <;> simp [emit,a,e] at h
    subst c
    rw [Code.reads,Plan.reads,l a i,← r e i.succ.succ]
    rfl

theorem erasedSilent {g : Ctx n} {t a : Term n} {p : Plan n} {c : Code}
    (typed : Accepted g t a p) (compiled : emit p = some c)
    (i : Fin n) (off : (modes g i).live = false) : c.reads i.val = false :=
  (emitReads compiled i).trans (typed.silent i off)

end YutaRun
