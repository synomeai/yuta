import Yuta.Surface_ContextExchange_Fibres
import Yuta.Kernel_Closure_Separation

namespace Yuta.ContextExchange.Resources
open YutaUsage Closure

/- One slot, no change to representation and no charge for conversion.
Any demand admitted on the result must be permitted by the input contract. -/
def plain : Schema := ⟨Unit,fun _ => Unit,fun _ _ => Empty⟩
def rule : Rules plain := ⟨fun _ _ => Empty⟩
def slot (b : Grant) : World rule where
  X := fun _ => Unit
  view := fun _ _ => ()
  run := fun o => nomatch o
  forget := fun w => nomatch w
  permits := fun _ _ => Fits b

theorem boundary (a b : Grant) :
    Migrate (slot a) (slot b) ↔ ∀ u, Fits b u → Fits a u := by
  constructor
  · rintro ⟨f,h,_⟩
    exact h.budget () ()
  · intro p
    exact ⟨fun _ _ => (),⟨(fun w => nomatch w),fun _ _ => p⟩,
      (noCalls (S := plain) (fun o => nomatch o) _ _ _).mpr (fun _ _ => rfl)⟩

theorem sameValue :
    Exchange (slot (.linear)).toModel (slot (.reuse)).toModel ∧
    ¬ Migrate (slot (.linear)) (slot (.reuse)) := by
  refine ⟨(universal _ _).mpr (fun _ h => h),?_⟩
  rw [boundary]
  intro h
  exact (by decide : ¬ Fits (.linear) (1+1)) (h _ (by decide))

/-- Two uses of the same slot must be aggregated before checking Fits. -/
theorem shared : Fits (.linear) 1 ∧ ¬ Fits (.linear) (1+1) ∧
    ¬ Fits (.linear) 0 := by decide

/-- The two single-transfer grants differ on a mixed bill. -/
theorem distinguishes (b : Grant) :
    (Fits b 1 ∧ ¬ Fits b 0 ∧ ¬ Fits b Grant.mixed.weight) ↔ b = .linear := by
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The actual final UK-H67 judgment differs despite a common reduction. -/
theorem kernelGap :
    Holds (.step (Separation.drop .index) (.univ 0)) ∧
    Holds (.step (Separation.drop (.linear)) (.univ 0)) ∧
    Separation.accepts .index ∧ ¬ Separation.accepts (.linear) :=
  ⟨Separation.sameStep _,Separation.sameStep _,Separation.difference.1,
    Separation.difference.2.2.1⟩

/- Lift any many-sorted schema to track the demand on one shared free
slot. A result at an inadmissible total is unobservable, but its demand
is retained when plugging it into a larger context. -/
variable (S : Schema)
structure Charged {k : Nat} (d : Fin k → S.I × D) (i : S.I × D) where
  op : S.Op (fun j => (d j).1) i.1
  bill : i.2 = (List.finRange k).foldr (fun j u => (d j).2 + u) 0

def graded : Schema :=
  ⟨S.I × D,fun i => Option (S.Obs i.1),@Charged S⟩

def liftModel (M : Model S) (mode : Grant) : Model (graded S) where
  X := fun i => M.X i.1
  view := fun i x => if Fits mode i.2 then some (M.view i.1 x) else none
  run := fun o xs => M.run o.op xs

/-- Actual additive use of each argument occurrence, not a test on the
normal form. This fragment has unit coefficients and no branch join. -/
theorem two {d : Fin 2 → S.I × D} {i} (o : Charged S d i) :
    i.2 = (d 0).2 + (d 1).2 := by
  rw [o.bill]
  change (d 0).2 + ((d 1).2 + 0) = _
  rw [Rig.ac (d 1).2,Rig.za]

variable (M N : Model S) (m : Grant) {V : (graded S).I → Type}
  (a : Env (liftModel S M m) V) (b : Env (liftModel S N m) V)

theorem legalClients :
    Compatible (liftModel S M m) (liftModel S N m) a b ↔
      ∀ i (t : Client (graded S) V i), Fits m i.2 →
        M.view i.1 (eval (liftModel S M m) a t) =
        N.view i.1 (eval (liftModel S N m) b t) := by
  rw [local_iff]
  constructor
  · intro h i t p
    have eq := congrFun (congrFun h i) t
    simp [profile,liftModel,p] at eq
    exact Option.some.inj eq
  · intro h
    funext i t
    by_cases p : Fits m i.2
    · simp [profile,liftModel,p]
      exact congrArg some (h i t p)
    · simp [profile,liftModel,p]
      rfl

end Yuta.ContextExchange.Resources
