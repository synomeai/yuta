import research.GeneratedBoundary.Least

namespace GeneratedBoundary
open CoGeneration CoGeneration.Simultaneous CompositionOrigin.Incidence Locality
variable {g : World} {x : Raw} {a : Fam g} {v : SectionOf a} {r : Demand g}

def footprint (l : Layout g) (x : Raw) := onBits (close l (reads x))
def result (_t : Tm g x a v r) (d : g.Env) := (pack (a d) (v d), Wiring.load (r d))

theorem static (l : Layout g) (t : Tm g x a v r) :
    Good l (fun d => (pack (a d) (v d),r d)) (footprint l x) := by
  obtain ⟨cut,sub,_⟩ := hull l (reads x)
  refine ⟨admissible l cut,fun d e same => ?_⟩
  have eq := stable x (d := g.read d) (e := g.read e) (fun i h => same i (sub i h))
  rw [t.sound,t.sound] at eq
  exact Option.some.inj eq

theorem start (l : Layout g) (t : Tm g x a v r) :
    ∃ A, Good l (result t) A := by
  obtain ⟨cut,u⟩ := static l t
  exact ⟨_,cut,fun d e eq => congrArg (fun p : Value × Trace => (p.1,Wiring.load p.2)) (u d e eq)⟩

/-- Canonical observational boundary for all successful value and remainder tests. -/
def boundary (t : Tm g x a v r) := least (ofTm t) (result t)

theorem bounded (t : Tm g x a v r) : ∀ i, boundary t i → footprint (ofTm t) x i := by
  intro i h
  obtain ⟨c,u⟩ := static (ofTm t) t
  exact h _ ⟨c,fun d e k => congrArg (fun p : Value × Trace => (p.1,Wiring.load p.2)) (u d e k)⟩

theorem testEq (t : Tm g x a v r) (d e : g.Env) :
    (∀ k Q, Budget.check g x (d,k,Q) → Budget.check g x (e,k,Q)) ↔
      result t d = result t e := by
  constructor
  · intro h
    let Q : Value → Stock → Prop := fun w k => pack (a d) (v d) = w ∧ ∀ i, k i = 0
    have ok := (Budget.observe (t.sound d) (Wiring.load (r d)) Q).mpr
      ⟨fun _ => Nat.le_refl _,rfl,fun i => Nat.sub_self _⟩
    obtain ⟨fit,eq,z⟩ := (Budget.observe (t.sound e) _ Q).mp (h _ Q ok)
    exact Prod.ext eq (funext fun i => Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp (z i)) (fit i))
  · intro eq k Q
    obtain ⟨w,u⟩ := Prod.mk.inj (show (pack (a d) (v d),Wiring.load (r d)) =
      (pack (a e) (v e),Wiring.load (r e)) from eq)
    have bal : rest k (r d) = rest k (r e) := by funext i; simp only [rest,u]
    rw [Budget.observe (t.sound d),Budget.observe (t.sound e),w,bal]
    simp only [Wiring.fits,u,imp_self]

theorem criterion (t : Tm g x a v r) {A : Mask} (c : Cut (ofTm t) A) :
    (∀ d e, Agree A (g.read d) (g.read e) →
      ∀ k Q, Budget.check g x (d,k,Q) → Budget.check g x (e,k,Q)) ↔
      ∀ i, boundary t i → A i := by
  simp only [testEq t]
  exact exactCut (start _ t) c

/-- Typed sharing, change of hidden inputs, implementation refinement
and an arbitrary stock frame in one statement. -/
theorem joint {h : World} {f : g.Env → h.Env} {s : Demand g}
    (l : Link g h f s) {y z : Raw} {b : Fam h} {w : SectionOf b} {q : Demand h}
    (t : Tm h y b w q) (upgrade : le (Budget.check h) y z)
    (d e : g.Env) (same : Agree (boundary (l.subst t)) (g.read d) (g.read e))
    (k outside : Stock) (paid : Wiring.fits (s d ++ q (f d)) k) :
    b (f d) = b (f e) ∧
    execute (l.plug z) (g.read e) (Budget.add k outside) =
      some (pack (b (f d)) (w (f d)),Budget.add (rest k (s d ++ q (f d))) outside) := by
  have eq := (minimum (start (ofTm (l.subst t)) (l.subst t))).2 d e same
  change (pack (b (f d)) (w (f d)),Wiring.load (s d ++ q (f d))) =
    (pack (b (f e)) (w (f e)),Wiring.load (s e ++ q (f e))) at eq
  obtain ⟨val,bill⟩ := Prod.mk.inj eq
  have pay : Wiring.fits (s e ++ q (f e)) k := by simpa only [Wiring.fits,bill] using paid
  have bal : rest k (s d ++ q (f d)) = rest k (s e ++ q (f e)) := by
    funext i; simp only [rest,bill]
  refine ⟨(Simultaneous.tagged _ _).symm.trans ((congrArg tag val).trans (Simultaneous.tagged _ _)),?_⟩
  rw [val,bal]
  exact Budget.reuse l t upgrade e k pay outside
end GeneratedBoundary
