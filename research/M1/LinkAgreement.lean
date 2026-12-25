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

/-- One constructor at a time, as the proofs below need it. -/
theorem renameEq (f : Names) (xs : Table) (t : Expr) : Surface.rename f xs t = match t with
    | .univ l => .univ l
    | .var i => .var i
    | .global k => (xs.lookup k).getD (.global k)
    | .pi k b a t => .pi k b (Surface.rename f xs a) (Surface.rename f xs t)
    | .lam k b a t => .lam k b (Surface.rename f xs a) (Surface.rename f xs t)
    | .app t x => .app (Surface.rename f xs t) (Surface.rename f xs x)
    | .sigma b c a t => .sigma b c (Surface.rename f xs a) (Surface.rename f xs t)
    | .pack s x y => .pack (Surface.rename f xs s) (Surface.rename f xs x) (Surface.rename f xs y)
    | .split x m t => .split (Surface.rename f xs x) (Surface.rename f xs m) (Surface.rename f xs t)
    | .fam k ts => .fam ((f.lookup k).getD k) (ts.map (Surface.rename f xs))
    | .intro k j ts => .intro ((f.lookup k).getD k) j (ts.map (Surface.rename f xs))
    | .elim k r m bs x => .elim ((f.lookup k).getD k) r (Surface.rename f xs m) (bs.map (Surface.rename f xs)) (Surface.rename f xs x) := by
  cases t <;> simp [Surface.rename,SigMap.act,place] <;> rfl

theorem direct (f : Names) (xs : Table) (ok : Stable xs) (t : Expr) (d : Nat) :
    walk f 0 (resolve xs) d t = Surface.rename f xs t := by
  induction t using Expr.rec
    (motive_2 := fun ts => ∀ d, ts.map (walk f 0 (resolve xs) d) =
      ts.map (Surface.rename f xs)) generalizing d with
  | global k =>
    simp only [walk,resolve,renameEq]
    cases e : xs.lookup k with
    | none => simp [lift,mapVars]
    | some v => exact ok k v e d
  | var i => rw [renameEq]; simp [walk]
  | nil => rfl
  | cons _ _ h t => simp only [List.map_cons,h,t]
  | _ => rw [renameEq]; simp_all only [walk]

-- Probe every possible depth with a tower of lambdas.
def tower : Nat → Expr → Expr
  | 0,t => t
  | n+1,t => .lam .many .index (.univ 0) (tower n t)

theorem probe (f : Names) (xs : Table) (k : String) (v : Expr)
    (e : xs.lookup k = some v) (n d : Nat)
    (h : walk f 0 (resolve xs) d (tower n (.global k)) =
      Surface.rename f xs (tower n (.global k))) : lift (d+n) v = v := by
  induction n generalizing d with
  | zero => rw [tower,renameEq] at h; simpa [walk,resolve,e] using h
  | succ n ih =>
    rw [tower,renameEq] at h
    simp only [walk,Expr.lam.injEq,true_and] at h
    rw [show d+n.succ = d+1+n by omega]
    exact ih (d+1) h.2

theorem exactBoundary (f : Names) (xs : Table) :
    (∀ t, viaSlots f xs t = Surface.rename f xs t) ↔ Stable xs := by
  constructor
  · intro h k v e d
    have a := h (tower d (.global k))
    rw [viaSlots,applySlots] at a
    simpa using probe f xs k v e d 0 a
  · intro ok t
    rw [viaSlots,applySlots,direct f xs ok]

def mapFamily (go : Expr → Expr) (a : Family) : Family :=
  ⟨a.indices.map go,a.rows.map fun r => ⟨r.fields.map (fun
    | .stored b => .stored {b with ty := go b.ty}
    | .child m ix => .child m (ix.map go)),r.result.map go⟩⟩

theorem family (f : Names) (xs : Table) (ok : Stable xs) (a : Family) :
    mapFamily (viaSlots f xs) a = mapFamily (Surface.rename f xs) a :=
  congrArg (fun go => mapFamily go a) (funext ((exactBoundary f xs).mpr ok))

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
