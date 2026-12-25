import K11.H.Refine
import K11.H.Typed
import K11.Composition

namespace Yuta.K11.H
open Interaction Composition
variable {E S D U V C F : Type}

theorem layers {a : World C E S} {b : World D E U} {c : World F E V}
    {R : S → U → Prop} {Q : U → V → Prop} {f : C → List D} {g : D → List F}
    (p : Implements a b R f) (q : Implements b c Q g) :
    Implements a c (fun s v => ∃ u, R s u ∧ Q u v) (fun i => (f i).flatMap g) := by
  rintro i s v ⟨u,h,k⟩
  exact vertical (p i s u h) (compile q (f i) k)

-- K11-H3 + K11-H7: the continuation may observe private state through a
-- representation invariant. The command prefix is fully consumed.
def Result {X : Type} (R : S → U → Prop) (x : X × S) (y : X × U) :=
  x.1 = y.1 ∧ R x.2 y.2

theorem distCompile {X : Type} {a : World C E S} {b : World D E U}
    {R : S → U → Prop} {emit : C → List D} {x y}
    (sim : Implements a b R emit) (h : R x y) (cs : List C)
    (f : B E S X) (g : B E U X)
    (k : ∀ s u, R s u → Related (Result R) (f s) (g u)) :
    Related (fun l r => l.1.1 = [] ∧ l.1.2 = r.1.2 ∧
      r.1.1 = [] ∧ R l.2 r.2)
      (dist a (cs,f) x) (dist b (cs.flatMap emit,g) y) := by
  unfold dist
  apply horizontal (compile sim cs h)
  intro s u ok
  have v := k s u ok
  simp only [bm]
  generalize f s = i at *
  generalize g u = j at *
  cases v with
  | failed => exact .failed _
  | done _ z => exact .done _ ⟨rfl,z.1,rfl,z.2⟩

-- Replay starts only once the K11 trace has been obtained.
def replay (o : Object) (n : Nat) (w : World Nat E S) (s : S) : Option (Out E S) :=
  (Interaction.trace (2^(n+1)) o).map fun cs => audit w cs s

theorem exactReplay {o : Object} {n : Nat} (p : Checked o n) (w : World Nat E S) (s : S) :
    replay o n w s = some (audit w (expected n) s) := by
  rw [replay,p.traceEq]; rfl

theorem checkedLowering {o : Object} {n : Nat} {a : World Nat E S} {b : World D E U}
    {R : S → U → Prop} {emit : Nat → List D} {x y}
    (p : Checked o n) (sim : Implements a b R emit) (h : R x y) :
    ∃ out, replay o n a x = some out ∧ Related R out (audit b ((expected n).flatMap emit) y) :=
  ⟨_,exactReplay p a x,compile sim _ h⟩

end Yuta.K11.H
