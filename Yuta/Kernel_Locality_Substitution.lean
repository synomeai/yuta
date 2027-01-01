import Yuta.Kernel_Locality_Core
import Yuta.Kernel_CoGeneration_Shared

namespace Locality.Budget
open CoGeneration CoGeneration.Simultaneous CompositionOrigin.Incidence

def add (h f : Stock) : Stock := fun i => h i + f i

theorem executeLocal (x : Raw) (d : Store) : LocalRun add (execute x d) := by
  apply (exactFrame ..).mpr
  intro h v k e f
  unfold execute at *
  cases b : run x d with
  | none => simp [b] at e
  | some z =>
    simp only [b,Option.bind_some] at e
    split at e
    · rename_i ok
      have fits := (allIff ..).mp ok
      cases e
      rw [Option.bind_some,ite_eq_left ((allIff ..).mpr
        (show Wiring.fits z.2 (add h f) from
          fun i => Nat.le_trans (fits i) (Nat.le_add_right _ _)))]
      congr 2
      funext i
      have := fits i
      simp only [add]
      omega
    · contradiction

abbrev Test (g : World) := g.Env × Stock × (Value → Stock → Prop)
def check (g : World) (x : Raw) (c : Test g) :=
  accepts (execute x (g.read c.1) c.2.1) c.2.2

variable {g h : World} {f : g.Env → h.Env} {r : Demand g}

theorem observe {x : Raw} {d : g.Env} {v : Value} {s : Trace}
    (e : run x (g.read d) = some (v,s)) (k : Stock) (Q : Value → Stock → Prop) :
    check g x (d,k,Q) ↔ Wiring.fits s k ∧ Q v (rest k s) := by
  simp only [check,accepts,execute,e,Option.bind_some,← allIff]
  split
  · rename_i ok
    simp only [ok,true_and]
    constructor
    · rintro ⟨_,_,e,q⟩
      cases e
      exact q
    · exact fun q => ⟨_,_,rfl,q⟩
  · simp_all

theorem pay (a b : Trace) (k : Stock) :
    Wiring.fits (a ++ b) k ↔ Wiring.fits a k ∧ Wiring.fits b (rest k a) := by
  simp only [Wiring.fits,rest,Wiring.load,Wiring.append]
  constructor
  · intro e
    constructor <;> intro i <;> specialize e i <;> omega
  · rintro ⟨p,q⟩ i
    specialize p i
    specialize q i
    omega

/-- A failed prefix must make the entire pulled test impossible.
The body need not be well typed. -/
theorem back (l : Link g h f r) (x : Raw) (d : g.Env) (k : Stock)
    (Q : Value → Stock → Prop) :
    check g (l.plug x) (d,k,Q) ↔
      check h x (f d,rest k (r d),fun v j => Wiring.fits (r d) k ∧ Q v j) := by
  cases e : run x (h.read (f d)) with
  | none => simp [check,accepts,execute,l.eval,e]
  | some z =>
    rcases z with ⟨v,s⟩
    have u : run (l.plug x) (g.read d) = some (v,r d ++ s) := by rw [l.eval,e]; rfl
    rw [observe u,observe e,pay]
    have balance : rest k (r d ++ s) = rest (rest k (r d)) s := by
      funext i
      simp only [rest,Wiring.load,Wiring.append,Nat.sub_sub]
    rw [balance]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem pull (l : Link g h f r) : Pulls (check h) (check g) l.plug := by
  rintro ⟨d,k,Q⟩
  exact ⟨_,fun x => (back l x d k Q).symm⟩

theorem replace (l : Link g h f r) : Mono (check h) (check g) l.plug :=
  continuousMono _ _ (pullsContinuous _ _ (pull l))

/-- Verify the old typed body once. A replacement may be raw and its
implementation hidden. Every outside stock is restored on success. -/
theorem reuse (l : Link g h f r) {x y : Raw} {b : Fam h} {w : SectionOf b} {s : Demand h}
    (t : Tm h x b w s) (upgrade : le (check h) x y) (d : g.Env) (k : Stock)
    (paid : Wiring.fits (r d ++ s (f d)) k) (outside : Stock) :
    execute (l.plug y) (g.read d) (add k outside) =
      some (pack (b (f d)) (w (f d)),add (rest k (r d ++ s (f d))) outside) := by
  let Q := fun v j => v = pack (b (f d)) (w (f d)) ∧ j = rest k (r d ++ s (f d))
  have old := (observe ((l.subst t).sound d) k Q).mpr ⟨paid,rfl,rfl⟩
  obtain ⟨v,j,e,rfl',eq⟩ := replace l x y upgrade (d,k,Q) old
  subst v j
  exact (exactFrame ..).mp (executeLocal (l.plug y) (g.read d)) k _ _ e outside
end Locality.Budget
