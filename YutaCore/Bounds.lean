import YutaCore.Integration

namespace YutaCore
open YutaUsage

structure Bounds (n : Nat) where
  lo : Demand n
  hi : Demand n
  ordered : Below lo hi

variable {n m : Nat}

def Bounds.point (d : Demand n) : Bounds n := ⟨d,d,fun _ _ => Nat.le_refl _⟩

def Bounds.map (b : Bounds n) (M : Mat D m n) : Bounds m :=
  ⟨act M b.lo,act M b.hi,monotone M b.ordered⟩

def Bounds.fits (b : Bounds n) (g : Ctx n) :=
  Below (Mode.low ∘ modes g) b.lo ∧ Below b.hi (Mode.weight ∘ modes g)

theorem Bounds.point_iff (d : Demand n) (g : Ctx n) :
    (point d).fits g ↔ Budget g d :=
  ⟨fun h i c => ⟨h.1 i c,h.2 i c⟩,fun h => ⟨fun i c => (h i c).1,fun i c => (h i c).2⟩⟩

def Plan.bounds (p : Plan n) := Bounds.point p.demand

theorem Plan.bounds_replace (p : Plan n) (s : Plan.Images n m) :
    (p.replace s).bounds = p.bounds.map (Plan.columns s) := by
  unfold bounds
  rw [replaceDemand]
  rfl

theorem Plan.bounds_silent (p : Plan n) (i : Fin n) (h : (p.bounds.hi i).get 1 = 0) :
    p.reads i = false := p.silent i h

theorem Bounds.safe {g : Ctx n} {h : Ctx m} {M : Mat D m n}
    (s : Safe g h M) (b : Bounds n) (ok : b.fits g) : (b.map M).fits h :=
  ⟨(endpoints.mp s).1.trans (monotone _ ok.1),
    (monotone _ ok.2).trans (endpoints.mp s).2⟩

-- The existing acceptance judgment can use the projected interval
-- without changing the witness plan or the accepted source terms.
theorem accepted_bounds {g : Ctx n} {t a : Term n} {p : Plan n} :
    Accepted g t a p ↔ HasType g t a ∧ ValidCtx g ∧ Valid t ∧ Valid a ∧
      Uses g true t p ∧ p.bounds.fits g := by
  constructor
  · intro h
    exact ⟨h.typed,h.context,h.source,h.expected,h.usage,(Bounds.point_iff _ _).mpr h.budget⟩
  · rintro ⟨ty,c,v,w,u,b⟩
    exact ⟨ty,c,v,w,u,(Bounds.point_iff _ _).mp b⟩

end YutaCore
