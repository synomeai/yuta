import research.UKModel.Driver
import research.UK4.Certificate

/- Pre-P2 experiments. No new judgement, syntax, replay or runtime. -/
namespace UKModel.Unification
open UK2 UK2.Expr

-- Exact for the actual fuelled checker. No completeness of inference assumed.
theorem acceptance (d : Env) (q : Request) (t : Expr) :
    q.check d t = .ok () ↔
    ∃ u, q.measure d t true = .ok u ∧ UK3.InBudget (resources d q.ctx) u := by
  constructor
  · exact UK3.inventory
  · rintro ⟨u,h,b⟩
    let p : UK35.Checked d q.ctx ⟨q.expected,t⟩ := ⟨u,h⟩
    exact p.solo.mpr b

theorem sound {d : Env} {q : Request} (s : Solution d q) :
    d.audit true = .ok () ∧ UK3.Judges d q.ctx s.val q.expected ∧
    ∃ u, UK3.Spends d q.ctx s.val u ∧ UK3.InBudget (resources d q.ctx) u := by
  obtain ⟨u,h,b⟩ := (acceptance d q s.val).mp s.property
  let p : UK35.Checked d q.ctx ⟨q.expected,s.val⟩ := ⟨u,h⟩
  exact ⟨p.sound.1,p.sound.2.1,u,p.sound.2.2,b⟩

-- Exact image over all candidate suppliers. A single known witness suffices.
-- This says nothing about completeness without hints.
theorem searchImage (d : Env) (q : Request) (t : Expr) :
    q.check d t = .ok () ↔
    ∃ n hints fuel, ∃ (s : Solution d q), q.solve d n hints fuel = .ok (some s) ∧ s.val = t := by
  constructor
  · intro h
    obtain ⟨_,measure,_⟩ := UK3.inventory h
    have hf : q.form d true = .ok () := by
      unfold Request.measure Request.measureAt at measure
      cases he : q.form d true with
      | ok u => rfl
      | error msg => simp [he,Bind.bind,Except.bind] at measure
    let s : Solution d q := ⟨t,h⟩
    have fill : q.fill d t = .ok s := by
      unfold Request.fill
      split
      · rfl
      · grind
    refine ⟨0,[t],0,s,?_,rfl⟩
    simp [Request.solve,hf,fill,Bind.bind,Except.bind,pure,Except.pure]
  · rintro ⟨_,_,_,s,_,rfl⟩
    exact s.property

-- Two independently measured parts, before either has to exhaust the budget.
theorem together {d : Env} {g : Ctx} {p r : Part}
    (a : UK35.Checked d g p) (b : UK35.Checked d g r) :
    (∃ u, checkBatch d g [p,r] = .ok u) ↔
      UK3.InBudget (resources d g) (UK3.plus a.demand b.demand) := by
  exact (a.single.append b.single).accepted.trans
    ⟨And.right, fun h => ⟨by simp,h⟩⟩

-- Project the real public receipts. Quantification is over receiver names.
theorem publicSolutions {i : YutaLang.Model.Input} {w : Lower.World}
    (all : Lower.Covered i w) (n : {n // n ∈ Lower.publicNames i}) :
    ∃ a, w.goals.lookup n.val = some a ∧
      ∃ s : Solution w.d ⟨[],a⟩, Nonempty (Replay w.d a s.val) :=
  ⟨(all n).ty,(all n).required,(all n).solution,⟨(all n).normalized⟩⟩

-- A receiver can decide a property solely from a projection iff the
-- property is constant on every fibre. The predicate need not be computable.
theorem factors {X Y : Type} (view : X → Y) (valid : X → Prop) :
    (∀ x y, view x = view y → (valid x ↔ valid y)) ↔
    ∃ test : Y → Prop, ∀ x, valid x ↔ test (view x) := by
  constructor
  · intro h
    refine ⟨fun y => ∃ x, view x = y ∧ valid x, fun x => ?_⟩
    exact ⟨fun hx => ⟨x,rfl,hx⟩,fun ⟨z,e,hz⟩ => (h z x e).mp hz⟩
  · rintro ⟨test,h⟩ x y eq
    rw [h x,h y,eq]

open PolicyRefinement

-- Refine same_observations: closure only on certified reachable covers,
-- different private state types, and actions covered by transition images.
theorem exchange {C D S A O : Type} [DecidableEq C] [DecidableEq D]
    {p : Policy S A O} (det : Functional p)
    {f : Machine C A O} {g : Machine D A O} {v : C → S} {w : D → S}
    {c : C} {d : D} (start : v c = w d)
    {I : C → Prop} {J : D → Prop} [DecidablePred I] [DecidablePred J]
    {cs : List C} {ds : List D} {as bs : List A}
    (left : UK4.Certificate.check f c I cs as = true)
    (right : UK4.Certificate.check g d J ds bs = true)
    (lc : ∀ x ∈ cs, ∀ a, ∃ b ∈ as, (f x a).2 = (f x b).2)
    (rc : ∀ x ∈ ds, ∀ a, ∃ b ∈ bs, (g x a).2 = (g x b).2)
    (lp : ∀ x, I x → Preserves p f v x)
    (rp : ∀ x, J x → Preserves p g w x) (xs : List A) :
    observe f c xs = observe g d xs := by
  suffices ∀ x y, Reach f c x → Reach g d y → v x = w y →
      observe f x xs = observe g y xs from this c d .init .init start
  induction xs with
  | nil => intros; rfl
  | cons a tail ih =>
    intro x y rx ry eq
    have l := lp x (UK4.Certificate.soundBy lc left x rx) a
    have r := rp y (UK4.Certificate.soundBy rc right y ry) a
    rw [eq] at l
    obtain ⟨out,next⟩ := det _ _ _ _ _ _ l r
    simp only [observe,out,ih _ _ (.step rx a) (.step ry a) next]

-- A single tested input cannot determine the other observation, even
-- restricted to the two implementations satisfying f(true) = true.
theorem weakLaw :
    ¬ ∃ decideOutput : Bool → Bool, ∀ f : Bool → Bool,
      f false = decideOutput (f true) := by
  rintro ⟨read,h⟩
  have e : false = true := (h id).trans (h (fun _ => true)).symm
  contradiction

-- Missing actions are a real counterexample to promoting a finite check.
theorem omittedAction :
    ∃ (f : Machine Bool Bool Unit) (bad : Bool),
      UK4.Certificate.check f false (fun x => x = false) [false] [false] = true ∧
      Reach f false bad ∧ bad ≠ false := by
  let f : Machine Bool Bool Unit := fun _ a => ((),a)
  exact ⟨f,true,by decide +revert,Reach.step (f := f) .init true,by decide⟩

-- Sufficient, not necessary: unchanged expansion transports every
-- property that depends on the expansion alone, alongside opaque typing.
theorem fixedObservation {d e : Env} {q : Request} (s : Solution d q)
    (h : UK35.SameInterface d e) (fresh : e.audit true = .ok ())
    (body : expanded d s.val = expanded e s.val)
    (P : Expr → Prop) (valid : P (expanded d s.val)) :
    ∃ t : Solution e q, t.val = s.val ∧ P (expanded e t.val) := by
  refine ⟨UK35.replayOpaque h (sound s).1 fresh s,rfl,?_⟩
  change P (expanded e s.val)
  exact body ▸ valid

#print axioms weakLaw
#print axioms omittedAction
#print axioms fixedObservation

#print axioms acceptance
#print axioms sound
#print axioms searchImage
#print axioms together
#print axioms publicSolutions
#print axioms factors
#print axioms exchange
end UKModel.Unification
