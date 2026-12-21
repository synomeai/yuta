import K97.Shared
import K97.Ledger

namespace Yuta.K97
open K96
variable {I A : Type} [DecidableEq I] {a b : Layout}

def migrate (ad : Adapter a b) (h : Heap I Page) : Heap I Page :=
  fun i => (h i).bind (convert ad.code)

omit [DecidableEq I] in
theorem migrationView (ad : Adapter a b) (h : Heap I Page) :
    project (transform b) (migrate ad h) = project (transform a) h := by
  funext i
  unfold project migrate
  cases h i <;> simp [migrated ad.valid,move,inverse]

theorem replacementRun (old : Engine a) (new : Engine b) (ad : Adapter a b)
    (p : Client I A) (h : Heap I Page) :
    exec (invoke new.code) p (migrate ad h) =
      (exec (invoke old.code) p h).map (Prod.map id (Prod.map id (migrate ad))) :=
  liftRun (exchange old new ad) p h

-- Reuse the original abstract proof and any independent frame after migration.
theorem replacementFrame (new : Engine b) (ad : Adapter a b)
    {p : Client I A} {P Q} (ok : Triple standard p P Q)
    (F : Assertion I Page) (h : Heap I Page) (pre : star P F (project (transform a) h)) :
    ∃ l v t, exec (invoke new.code) p (migrate ad h) = some (l,v,t) ∧
      star (Q l v) F (project (transform b) t) := by
  exact transport (decodeEngine new) ok F (migrate ad h) (by rwa [migrationView])
end Yuta.K97
