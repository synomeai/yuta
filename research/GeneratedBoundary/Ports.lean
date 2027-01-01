import research.GeneratedBoundary.Joint

namespace GeneratedBoundary
open CoGeneration CoGeneration.Simultaneous Locality
variable {g : World} {x : Raw} {a : Fam g} {v : SectionOf a} {r : Demand g}

/-- The input stock is visible only through admission and the returned
value. Full residual stocks also reveal untouched external components. -/
def admits (g : World) (x : Raw) (d : g.Env) (k : Stock) (z : Value) :=
  Budget.check g x (d,k,fun w _ => z = w)

def ports (_t : Tm g x a v r) : Mask := fun i => ∃ d, 0 < Wiring.load (r d) i
def sameStock (B : Mask) (k j : Stock) := ∀ i, B i → k i = j i

def Enough (g : World) (x : Raw) (A B : Mask) :=
  ∀ d e, Agree A (g.read d) (g.read e) → ∀ k j, sameStock B k j →
    ∀ z, admits g x d k z → admits g x e j z

theorem admission (t : Tm g x a v r) (d : g.Env) (k : Stock) (z : Value) :
    admits g x d k z ↔ Wiring.fits (r d) k ∧ z = pack (a d) (v d) :=
  Budget.observe (t.sound d) k _

/-- Joint minimality of the variable cut and resource ports. -/
theorem split (t : Tm g x a v r) {A B : Mask} (cut : Cut (ofTm t) A) :
    Enough g x A B ↔ (∀ i, boundary t i → A i) ∧ (∀ i, ports t i → B i) := by
  constructor
  · intro good
    have compare (d e : g.Env) (h : Agree A (g.read d) (g.read e)) :=
      (admission t e (Wiring.load (r d)) (pack (a d) (v d))).mp
        (good d e h _ _ (fun _ _ => rfl) _
          ((admission t d _ _).mpr ⟨fun _ => Nat.le_refl _,rfl⟩))
    constructor
    · apply (exactCut (start (ofTm t) t) cut).mp
      intro d e h
      have p := compare d e h
      have q := compare e d (fun i u => (h i u).symm)
      exact Prod.ext p.2 (funext fun i => Nat.le_antisymm (q.1 i) (p.1 i))
    · rintro i ⟨d,hit⟩
      apply Classical.byContradiction
      intro absent
      let k := Wiring.load (r d)
      let j : Stock := fun p => if p = i then 0 else k p
      have agree : sameStock B k j := by
        intro p hp
        have ne : p ≠ i := by rintro rfl; contradiction
        simp [j,ne]
      have paid := (admission t d j _).mp (good d d (fun _ _ => rfl) k j agree _
        ((admission t d k _).mpr ⟨fun _ => Nat.le_refl _,rfl⟩))
      have bad := paid.1 i
      simp [j] at bad
      omega
  · rintro ⟨inputs,stocks⟩ d e h k j same z ok
    have eq := (minimum (start (ofTm t) t)).2 d e (fun i u => h i (inputs i u))
    unfold result at eq
    obtain ⟨val,bill⟩ := Prod.mk.inj eq
    obtain ⟨paid,out⟩ := (admission t d k z).mp ok
    refine (admission t e j z).mpr ⟨?_,out.trans val⟩
    intro i
    rw [← bill]
    by_cases u : 0 < Wiring.load (r d) i
    · rw [← same i (stocks i ⟨d,u⟩)]
      exact paid i
    · omega

/-- Even a literal with no requests reveals the whole initial stock
when arbitrary predicates of the raw remainder are allowed. -/
theorem residualLeak (B : Mask)
    (safe : ∀ k j, sameStock B k j → ∀ Q,
      Budget.check nil (.lit 0) ((),k,Q) → Budget.check nil (.lit 0) ((),j,Q)) :
    ∀ i, B i := by
  intro i
  apply Classical.byContradiction
  intro absent
  let j : Stock := fun p => if p = i then 1 else 0
  have agree : sameStock B (fun _ => 0) j := by
    intro p hp
    have ne : p ≠ i := by rintro rfl; contradiction
    simp [j,ne]
  let t := Tm.lit Con.empty 0
  have k := safe _ j agree (fun _ h => h i = 0)
    ((Budget.observe (t.sound ()) _ _).mpr ⟨fun _ => Nat.le_refl _,rfl⟩)
  have bad := ((Budget.observe (t.sound ()) _ _).mp k).2
  simp [rest,j,Wiring.load,Wiring.bill] at bad
/-- Under substitution only the reachable environments of the body
contribute to the external resource interface. -/
theorem linkPorts {h : World} {f : g.Env → h.Env} {s : Demand g}
    (l : Link g h f s) {y : Raw} {b : Fam h} {w : SectionOf b} {q : Demand h}
    (t : Tm h y b w q) (i : Nat) :
    ports (l.subst t) i ↔
      (∃ d, 0 < Wiring.load (s d) i) ∨ (∃ d, 0 < Wiring.load (q (f d)) i) := by
  simp only [ports,Wiring.load,Wiring.append]
  constructor
  · rintro ⟨d,p⟩
    by_cases k : 0 < Wiring.bill (Wiring.unitAt i) (s d)
    · exact .inl ⟨d,k⟩
    · exact .inr ⟨d,by omega⟩
  · rintro (⟨d,p⟩|⟨d,p⟩) <;> exact ⟨d,by omega⟩
end GeneratedBoundary
