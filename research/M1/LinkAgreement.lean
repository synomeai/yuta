import research.M1.Abstract
import Surface.Link

namespace M1.External
open UK2 UK3

def viaSlots (f : Names) (xs : Table) (t : Expr) :=
  run (plug (xs.map Prod.snd)) (walk f xs.length (expose xs) 0 t)

-- Only the first visible binding of each name matters.
def Stable (xs : Table) :=
  ∀ k v, xs.lookup k = some v → ∀ d, lift d v = v

theorem closed (xs : Table) (ok : ∀ k v, xs.lookup k = some v → fixedAt 0 v = true) :
    Stable xs := by
  intro k v h d
  rw [← runShift]
  exact fixedRun (ok k v h) _

theorem direct (f : Names) (xs : Table) (ok : Stable xs) (t : Expr) (d : Nat) :
    walk f 0 (resolve xs) d t = Surface.rename f xs t := by
  induction t using Expr.rec
    (motive_2 := fun ts => ∀ d, ts.map (walk f 0 (resolve xs) d) =
      ts.map (Surface.rename f xs)) generalizing d with
  | global k =>
    simp only [walk,resolve,Surface.rename]
    cases e : xs.lookup k with
    | none => simp [lift,mapVars]
    | some v => exact ok k v e d
  | var i => simp [walk,Surface.rename]
  | _ => simp_all only [walk,Surface.rename,List.map_nil,List.map_cons]

-- Probe every possible depth with a tower of lambdas.
def tower : Nat → Expr → Expr
  | 0,t => t
  | n+1,t => .lam .many .index (.univ 0) (tower n t)

theorem probe (f : Names) (xs : Table) (k : String) (v : Expr)
    (e : xs.lookup k = some v) (n d : Nat)
    (h : walk f 0 (resolve xs) d (tower n (.global k)) =
      Surface.rename f xs (tower n (.global k))) : lift (d+n) v = v := by
  induction n generalizing d with
  | zero => simpa [tower,walk,Surface.rename,resolve,e] using h
  | succ n ih =>
    simp only [tower,walk,Surface.rename,Expr.lam.injEq,true_and] at h
    rw [show d+n.succ = d+1+n by omega]
    exact ih (d+1) h

theorem exactBoundary (f : Names) (xs : Table) :
    (∀ t, viaSlots f xs t = Surface.rename f xs t) ↔ Stable xs := by
  constructor
  · intro h k v e d
    have a := h (tower d (.global k))
    rw [viaSlots,applySlots] at a
    simpa using probe f xs k v e d 0 a
  · intro ok t
    rw [viaSlots,applySlots,direct f xs ok]

theorem family (f : Names) (xs : Table) (ok : Stable xs) (a : Family) :
    Surface.renameFamily (viaSlots f xs) a = Surface.renameFamily (Surface.rename f xs) a :=
  congrArg (fun go => Surface.renameFamily go a) (funext ((exactBoundary f xs).mpr ok))

-- A closedness guard makes the replacement transparent even to rejecting clients.
def guarded (f : Names) (xs : Table) :=
  if xs.all (fun e => fixedAt 0 e.2) then viaSlots f xs else Surface.rename f xs

theorem guardEq : guarded = Surface.rename := by
  funext f xs
  unfold guarded
  split
  · rename_i h
    apply funext
    apply (exactBoundary f xs).mpr
    apply closed
    intro k v e
    suffices (k,v) ∈ xs from List.all_eq_true.mp h (k,v) this
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      obtain ⟨j,t⟩ := x
      simp only [List.lookup] at e
      cases eq : k == j with
      | true =>
        rw [eq] at e
        have kj := eq_of_beq eq
        simp_all
      | false =>
        rw [eq] at e
        exact List.mem_cons_of_mem _ (ih (by simp only [List.all_cons,Bool.and_eq_true] at h; exact h.2) e)
  · rfl

theorem openFailure : ¬ Stable [("x",.var 0)] := by
  intro ok
  have h := ok "x" (.var 0) (by simp [List.lookup]) 1
  simp [lift,mapVars] at h

#print axioms exactBoundary
#print axioms guardEq
end M1.External
