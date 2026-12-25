import Tests.Link
import research.UK1.Boundary

namespace UK1.Identity
open YutaCore YutaUsage YutaLink YutaLink.Tests ModuleBoundary

-- Closed products forget external keys when interpreted as substitutions.
-- Distinct allocation worlds do not change the checked term or plan.
def inspect (w : Nat) : Result (Term 0 × Plan 0 × Option Key) := do
  let sig := Term.sigma (n := 2) lin lin (.univ 1) (.univ 1)
  let x ← prepare 0 slots (.pack sig (.var 1) (.var 0)) sig
  let alloc : Allocation := fun i => some ⟨w,i⟩
  let p ← link 0 x store (choose 1 2) alloc
  let f := fromProduct p
  let _ := f.fill x.checked
  return (sub f.term x.entry,x.plan.replace f.plan,key alloc p.table 0)

def differentWorlds : Result Bool := do
  let (x,p,a) ← inspect 1
  let (y,q,b) ← inspect 2
  return x == y && p == q && a != b

#guard differentWorlds.toOption == some true

-- One public signature. Identical entry checks do not authorize
-- substitution of stale evidence, and fresh pins alone are insufficient.
#guard (YutaCheck.convert 5 (n := 0) update wrapped).isOk
#guard status (attempt 5 (choose 11 20)) == some .stale
#guard status (attempt 5 (choose 11 21)) == none
#guard !(YutaCheck.convert 5 (n := 0) update rebuild).isOk
#guard status (attempt 5 (choose 13 28)) == none
#guard status (attempt 5 (choose 12 22)) == some (.checker (.rejected .mismatch))

-- Component certification: the second arrow is harmless in isolation,
-- but aliasing before it is not legal. A final closed composite passing
-- the checker must not license either intermediate arrow.
def two : Interface where
  n := 2
  ctx := .bind one.ctx lin (.univ 1)
  formed := .bind one.formed ⟨2,_,.univ,_,.refl,.refl⟩
  valid := .bind one.valid trivial (fun _ => ⟨_,.refl,rfl⟩)

def duplicate : Sub 2 1 := fun _ => .var 0

#guard (certify 8 one one Term.var).isOk
#guard (match certify 8 one two duplicate with
  | .error (.checker (.rejected .budget)) => true | _ => false)
#guard (certify 8 ModuleBoundary.empty two (sub closed.term ∘ duplicate)).isOk

-- A dependency appearing only in the public result type still needs
-- its provider pinned. Nothing in this check requires emitting a call.
theorem signaturePin {x : Client n} {env choice alloc}
    (p : Product x env choice alloc) (i j : Fin n)
    (h : mentions (lookup x.contract i) j = true) :
    i < j ∧ (p.table i).pins j = some (p.table j).stamp :=
  p.dependency i j (by simp [h])

-- Transparency of a public body is safe for a particular visible
-- set when all visible references are themselves visible.
theorem reachable {ds : Table n} {allowed : Fin n → Prop}
    (closedUnder : ∀ i j, allowed i → mentions (ds i).source j = true → allowed j)
    {i j : Fin n} (hi : allowed i) (path : BodyPath ds i j) : allowed j := by
  induction path with
  | direct e => exact closedUnder _ _ hi e
  | step _ _ ih jk => exact jk (ih hi)
end UK1.Identity
