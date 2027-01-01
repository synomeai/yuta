import Yuta.Kernel_Locality_Substitution

namespace Locality.Budget
open CoGeneration CoGeneration.Simultaneous CompositionOrigin.Incidence

/-- Recover the entire bill by probing with exactly the old minimum
budget and requiring a zero remainder. No finite support axiom needed. -/
theorem resolveAt {g h : World} {x y : Raw} {d : g.Env} {e : h.Env}
    {v : Value} {s : Trace} (old : run x (g.read d) = some (v,s)) :
    (∀ k Q, check g x (d,k,Q) → check h y (e,k,Q)) ↔
      ∃ t, run y (h.read e) = some (v,t) ∧ Wiring.load t = Wiring.load s := by
  constructor
  · intro l
    let Q : Value → Stock → Prop := fun w k => v = w ∧ ∀ i, k i = 0
    have new := l (Wiring.load s) Q ((observe old _ _).mpr
      ⟨fun _ => Nat.le_refl _,rfl,fun i => Nat.sub_self _⟩)
    cases u : run y (h.read e) with
    | none => simp [check,accepts,execute,u] at new
    | some z =>
      rcases z with ⟨w,t⟩
      obtain ⟨fit,rfl,zero⟩ := (observe u _ Q).mp new
      exact ⟨t,rfl,funext fun i => Nat.le_antisymm (fit i) (Nat.sub_eq_zero_iff_le.mp (zero i))⟩
  · rintro ⟨t,u,bill⟩ k Q ok
    apply (observe u _ _).mpr
    have eq : rest k t = rest k s := by funext i; simp only [rest,bill]
    simpa only [Wiring.fits,eq,bill] using (observe old k Q).mp ok

theorem resolution (g : World) (x y : Raw) :
    le (check g) x y ↔ ∀ d v s, run x (g.read d) = some (v,s) →
      ∃ t, run y (g.read d) = some (v,t) ∧ Wiring.load t = Wiring.load s := by
  refine ⟨fun l d v s e => (resolveAt e).mp fun k Q => l (d,k,Q),?_⟩
  rintro l ⟨d,k,Q⟩ old
  cases e : run x (g.read d) with
  | none => simp [check,accepts,execute,e] at old
  | some z => exact (resolveAt e).mpr (l d _ _ e) k Q old

/-- For a fixed environment map, replacing the producer for every
consumer is equivalent to the equality of its per-port bill. A single
constant consumer witnesses necessity. -/
theorem producer {g h : World} {f : g.Env → h.Env} {r s : Demand g}
    (l : Link g h f r) (m : Link g h f s) :
    (∀ x, le (check g) (l.plug x) (m.plug x)) ↔
    ∀ d, Wiring.load (s d) = Wiring.load (r d) := by
  constructor
  · intro all d
    have lit (u : Demand g) (n : Link g h f u) :
        run (n.plug (.lit 0)) (g.read d) = some (.num 0,u d) := by simp [n.eval,run]
    obtain ⟨t,e,b⟩ := (resolution ..).mp (all (.lit 0)) d _ _ (lit r l)
    rw [lit s m] at e
    cases e
    exact b
  · intro bills x
    apply (resolution ..).mpr
    intro d v t e
    rw [l.eval] at e
    rw [m.eval]
    cases u : run x (h.read (f d)) with
    | none => simp [u] at e
    | some z =>
      rw [u] at e
      cases e
      refine ⟨_,rfl,?_⟩
      funext i
      exact (Wiring.append _ _ _).trans
        ((congrArg (fun n => n + Wiring.load z.2 i) (congrFun (bills d) i)).trans
          (Wiring.append _ _ _).symm)

theorem both {g h : World} {f : g.Env → h.Env} {r s : Demand g}
    (l : Link g h f r) (m : Link g h f s) {x y : Raw}
    (bills : ∀ d, Wiring.load (s d) = Wiring.load (r d))
    (body : le (check h) x y) : le (check g) (l.plug x) (m.plug y) :=
  link _ _ body (replace l) ((producer l m).mpr bills)

private def pair (i j : Nat) : Raw :=
  .seq (.request i (.lit 1)) (.request j (.lit 1))

theorem orderInvisible :
    le (check nil) (pair 0 1) (pair 1 0) ∧
    ¬ le (Link.test nil) (pair 0 1) (pair 1 0) := by
  constructor
  · apply (resolution ..).mpr
    intro d v s e
    change some (Value.num 0,[0,1]) = some (v,s) at e
    cases e
    refine ⟨[1,0],rfl,?_⟩
    funext i
    exact Wiring.perm _ (List.Perm.swap 0 1 [])
  · intro l
    obtain ⟨v,s,e,u⟩ := l ((),fun _ s => s = [0,1]) ⟨_,[0,1],rfl,rfl⟩
    change some (Value.num 0,[1,0]) = some (v,s) at e
    cases e
    contradiction
end Locality.Budget
