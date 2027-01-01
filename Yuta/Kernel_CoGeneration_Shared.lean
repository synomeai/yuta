import Yuta.Kernel_CoGeneration_Simultaneous

/-! Acyclic sharing as let-bound producers with lexical scope. A link
extends or projects a telescope before entering the continuation. -/
namespace CoGeneration.Simultaneous

inductive Link : (g h : World) → (g.Env → h.Env) → Demand g → Type 1 where
  | stop {g} (c : Con g) : Link g g id (zero g)
  | push {g h x a v r f s} (t : Tm g x a v r) (l : Link (ext g a) h f s) :
      Link g h (fun d => f ⟨d,v d⟩) (fun d => r d ++ s ⟨d,v d⟩)
  | drop {g h a f r} (t : Ty g a) (l : Link g h f r) :
      Link (ext g a) h (fun z => f z.1) (fun z => r z.1)

namespace Link
def plug {g h f r} : Link g h f r → Raw → Raw
  | .stop _, y => y
  | .push (x := x) _ l, y => .bind x (plug l y)
  | .drop _ l, y => .wk (plug l y)

def family {g h f r} (l : Link g h f r) {b : Fam h} (u : Ty h b) : Ty g (fun d => b (f d)) :=
  match g,h,f,r,l with
  | _,_,_,_, .stop _ => u
  | _,_,_,_, .push t l => .inst t (family l u)
  | _,_,_,_, .drop t l => .wk t (family l u)

def subst {g h f r} (l : Link g h f r) {b : Fam h} {y w s} (u : Tm h y b w s) :
    Tm g (l.plug y) (fun d => b (f d)) (fun d => w (f d)) (fun d => r d ++ s (f d)) :=
  match g,h,f,r,l with
  | _,_,_,_, .stop _ => u
  | _,_,_,_, .push t l => by
    simp only [List.append_assoc]
    exact .bind t (subst l u)
  | _,_,_,_, .drop t l => .wk t (subst l u)

variable {g h k : World} {f : g.Env → h.Env} {r : Demand g}
  {j : h.Env → k.Env} {q : Demand h}

/-- Compose the producers once, concatenating their demands in order. -/
def compose {g h k f r j q} (l : Link g h f r) (m : Link h k j q) :
    Link g k (j ∘ f) (fun d => r d ++ q (f d)) :=
  match g,h,f,r,l with
  | _,_,_,_, .stop _ => m
  | _,_,_,_, @Link.push g h _ a v r f s t l =>
    cast (congrArg (Link g k (fun d => j (f ⟨d,v d⟩)))
      (funext fun d => (List.append_assoc (r d) (s ⟨d,v d⟩) (q (f ⟨d,v d⟩))).symm))
      (.push t (compose l m))
  | _,_,_,_, .drop t l => .drop t (compose l m)

private theorem plug_cast {s : Demand g} (eq : r = s) (l : Link g h f r) (x : Raw) :
    (cast (congrArg (Link g h f) eq) l).plug x = l.plug x := by
  subst s
  rfl

theorem plug_compose (l : Link g h f r) (m : Link h k j q) (x : Raw) :
    (l.compose m).plug x = l.plug (m.plug x) := by
  induction l with
  | stop => rfl
  | push t l ih => rw [compose,plug_cast,plug,plug,ih]; simp only [List.append_assoc]
  | drop t l ih => rw [compose,plug,plug,ih]

theorem associativity {w : World} {p : k.Env → w.Env} {s : Demand k}
    (l : Link g h f r) (m : Link h k j q) (n : Link k w p s) (x : Raw) :
    ((l.compose m).compose n).plug x = (l.compose (m.compose n)).plug x := by
  simp only [plug_compose]

/-- Pull a test of value and exact trace backwards through shared
substitution. Arbitrary output predicates include the impossible test. -/
def test (g : World) (x : Raw) (c : g.Env × (Value → Trace → Prop)) :=
  ∃ z l, run x (g.read c.1) = some (z,l) ∧ c.2 z l

theorem eval (l : Link g h f r) (d : g.Env) (y : Raw) :
    run (l.plug y) (g.read d) =
      (run y (h.read (f d))).map (fun z => (z.1,r d ++ z.2)) := by
  induction l with
  | stop => simp [plug,zero]
  | @push g h x a v r f s t l ih =>
    have b := ih ⟨d,v d⟩
    simp only [ext] at b
    simp [plug,run,t.sound d]
    erw [b]
    cases run y (h.read (f ⟨d,v d⟩)) <;> simp
  | drop t l ih => exact ih d.1

theorem pull (l : Link g h f r) :
    CompositionOrigin.Incidence.Pulls (test h) (test g) l.plug := by
  rintro ⟨d,Q⟩
  refine ⟨(f d,fun z s => Q z (r d ++ s)),fun y => ?_⟩
  simp only [test,l.eval]
  cases run y (h.read (f d)) <;> simp
  grind

theorem contracts (l : Link g h f r) :
    CompositionOrigin.Incidence.Continuous (test h) (test g) l.plug :=
  CompositionOrigin.Incidence.pullsContinuous _ _ l.pull

/-- Reify the pulled demand, including the prefix paid by the link. -/
def plan (l : Link g h f r) {y s} (p : Plan h y s) :
    Plan g (.request 0 (.bind (l.plug (.seq y (.lit 0))) (.lit 0)))
      (fun d => r d ++ s (f d)) :=
  (l.subst p.asTerm).toPlan

theorem paid (l : Link g h f r) {y : Raw} {z : Value} {s : Trace} (d : g.Env)
    (ok : run y (h.read (f d)) = some (z,s)) (stock : Stock) :
    (execute (l.plug y) (g.read d) stock).isSome = true ↔
    ∃ left right, Wiring.fits (r d) left ∧ Wiring.fits s right ∧
      ∀ i, left i + right i = stock i := by
  apply paidSplit (z := z)
  rw [l.eval,ok]
  rfl
end Link
end CoGeneration.Simultaneous
