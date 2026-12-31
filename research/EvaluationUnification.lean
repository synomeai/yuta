import research.ComponentWiring
import research.Information
import research.EvaluationReplay
import research.IncrementalProject
import research.ProgramCertificate
import research.EnvironmentNormalization
import research.ResourceReduction

open Yuta.Typing.Ordered (asSig)

/- Pre-P2 experiments. No new judgement, syntax, replay or runtime. -/
namespace Yuta.EvaluationModel.Unification
open Yuta.Term Yuta.Term.Expr

-- Exact for the actual fuelled checker. No completeness of inference assumed.
theorem acceptance (d : Env) (q : Request) (t : Expr) :
    q.check d t = .ok () ↔
    ∃ u, q.measure d t true = .ok u ∧ Yuta.Metatheory.InBudget (resources d q.ctx) u := by
  constructor
  · exact Yuta.Metatheory.inventory
  · rintro ⟨u,h,b⟩
    let p : Yuta.ProjectChecking.Checked d q.ctx ⟨q.expected,t⟩ := ⟨u,h⟩
    exact p.solo.mpr b

theorem sound {d : Env} {q : Request} (s : Solution d q) :
    d.audit true = .ok () ∧ Yuta.Typing.Types (asSig d) q.ctx s.val q.expected ∧
    ∃ u, Yuta.Metatheory.Spends d q.ctx s.val u ∧ Yuta.Metatheory.InBudget (resources d q.ctx) u := by
  obtain ⟨u,h,b⟩ := (acceptance d q s.val).mp s.property
  let p : Yuta.ProjectChecking.Checked d q.ctx ⟨q.expected,s.val⟩ := ⟨u,h⟩
  exact ⟨p.sound.1,p.sound.2.1,u,p.sound.2.2,b⟩

-- Exact image over all candidate suppliers. A single known witness suffices.
-- This says nothing about completeness without hints.
theorem searchImage (d : Env) (q : Request) (t : Expr) :
    q.check d t = .ok () ↔
    ∃ n hints fuel, ∃ (s : Solution d q), q.solve d n hints fuel = .ok (some s) ∧ s.val = t := by
  constructor
  · intro h
    obtain ⟨_,measure,_⟩ := Yuta.Metatheory.inventory h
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
    (a : Yuta.ProjectChecking.Checked d g p) (b : Yuta.ProjectChecking.Checked d g r) :
    (∃ u, checkBatch d g [p,r] = .ok u) ↔
      Yuta.Metatheory.InBudget (resources d g) (Yuta.Metatheory.plus a.demand b.demand) := by
  exact (a.single.append b.single).accepted.trans
    ⟨And.right, fun h => ⟨by simp,h⟩⟩

-- The checker normalizes the annotation and reserves one level of fuel
-- for pack. Expose both obligations before applying the shared budget.
open Yuta.Metatheory in
theorem packedSolution {d : Env} {g : Ctx} {s a e x y : Expr} {b c : YutaUsage.Grant}
    (shape : compute s = .ok (.sigma b c a e)) :
    Request.check ⟨g,s⟩ d (.pack s x y) = .ok () ↔
      Request.form ⟨g,s⟩ d true = .ok () ∧
      (∃ t l, infer d (limit-1) false g s = .ok t ∧ sortLevel t.ty = .ok l) ∧
      same s s = .ok () ∧
      ∃ p r, infer d (limit-1) b.consumes g x = .ok p ∧
        same p.ty (Yuta.Term.subst [] a) = .ok () ∧
        infer d (limit-1) c.consumes g y = .ok r ∧
        same r.ty (Yuta.Term.subst [x] e) = .ok () ∧
        InBudget (resources d g) (fun i => b.weight * p.use i + (c.weight * r.use i + 0)) := by
  rw [acceptance]
  unfold Request.measure Request.measureAt
  rw [show limit = (limit-1) + 1 from rfl]
  simp only [bindOK,pureOK]
  conv => lhs; enter [1, u, 1, 1, z, 2, 1, p, 1]; rw [infer]
  simp only [shape, checkArgs,checkArgsFrom,bindOK,pureOK,Binder.scale,Bool.true_and,
    discardOK,Except.ok.injEq, exists_eq_left']
  constructor
  · rintro ⟨_,⟨_,form,_,⟨_,⟨l,t,st,sl⟩,_,⟨p,h,_,a',_,⟨r,j,_,e',rfl⟩,rfl⟩,rfl⟩,_,ss,rfl⟩,fit⟩
    exact ⟨form,⟨t,l,st,sl⟩,ss,p,r,h,a',j,e',fit⟩
  · rintro ⟨form,⟨t,l,st,sl⟩,ss,p,r,h,a',j,e',fit⟩
    exact ⟨_,⟨(),form,_,⟨.unit,⟨l,t,st,sl⟩,_,⟨p,h,(),a',_,⟨r,j,(),e',rfl⟩,rfl⟩,rfl⟩,(),ss,rfl⟩,fit⟩

-- Hiding a field preserves a specified receiver predicate exactly when
-- that predicate cannot distinguish valid completions of the other fields.
theorem forgetField {X Y : Type} (ok law : X → Y → Prop) :
    (∀ x y z, ok x y → ok x z → (law x y ↔ law x z)) ↔
    ∃ test : X → Prop, ∀ x y, ok x y → (law x y ↔ test x) := by
  let view := fun t : {t : X × Y // ok t.1 t.2} => t.val.1
  let valid := fun t : {t : X × Y // ok t.1 t.2} => law t.val.1 t.val.2
  constructor
  · intro h
    obtain ⟨test,k⟩ := (Yuta.Information.factor view valid).mpr (by
      rintro ⟨⟨x,y⟩,p⟩ ⟨⟨x',z⟩,q⟩ (rfl : x = x')
      exact h x y z p q)
    exact ⟨test,fun x y p => (k ⟨(x,y),p⟩).symm⟩
  · rintro ⟨test,h⟩ x y z hy hz
    exact (h x y hy).trans (h x z hz).symm

-- Equal inputs to a classifier must give equal answers. Even knowing
-- the candidate and its entire local demand need not reveal its client.
theorem noLocalRole {X Y : Type} (localView : X → Y) (role : X → Prop)
    {x y : X} (h : localView x = localView y) (a : role x) (b : ¬role y) :
    ¬∃ test : Y → Prop, ∀ t, role t ↔ test (localView t) := by
  rintro ⟨test,k⟩
  exact b ((k y).mpr (h ▸ (k x).mp a))

-- Concrete obstruction. The same local request and mode accompany
-- two contracts. Even unique determination by the law is non-local.
theorem localAmbiguity (q : Request) (m : YutaUsage.Grant) (candidate : Expr) (u : Uses) :
    ¬∃ test : (Request × YutaUsage.Grant × Expr × Uses) → Prop,
      ∀ law : Bool → Prop, (∃ b, law b ∧ ∀ a, law a → a = b) ↔ test (q,m,candidate,u) := by
  apply noLocalRole (fun _ : Bool → Prop => (q,m,candidate,u))
    (fun law => ∃ b, law b ∧ ∀ a, law a → a = b) (x := fun b => b = false) (y := fun b => b = b) rfl
  · exact ⟨false,rfl,fun _ h => h⟩
  · rintro ⟨b,_,h⟩
    exact Bool.false_ne_true ((h false rfl).trans (h true rfl).symm)

section Completion
open Yuta.Metatheory

-- The same telescope checker is used for constructors, applications and
-- pairs. The residual problem remembers the prefix in de Bruijn order.
theorem cutArgs (check : Bool → Expr → E Info) (live : Bool)
    (seen : List Expr) (bs cs : Ctx) (xs ys : List Expr) (arity : bs.length = xs.length)
    (total : Uses) :
    checkArgsFrom check live seen (bs ++ cs) (xs ++ ys) = .ok total ↔
      ∃ u v, checkArgsFrom check live seen bs xs = .ok u ∧
        checkArgsFrom check live (xs.reverse ++ seen) cs ys = .ok v ∧
        plus u v = total := by
  induction bs generalizing seen xs total with
  | nil =>
    cases xs <;> simp only [List.length_cons,List.length_nil] at arity
    · simp only [List.nil_append,List.reverse_nil,checkArgsFrom,pureOK]
      constructor
      · intro h
        exact ⟨zero,total,rfl,h,zeroPlus total⟩
      · rintro ⟨_,v,rfl,h,rfl⟩
        simpa only [show (fun _ : Nat => (0 : YutaUsage.D)) = zero from rfl,zeroPlus] using h
    · contradiction
  | cons b bs ih =>
    cases xs with
    | nil => simp at arity
    | cons x xs =>
      have step := ih (x::seen) xs (by simpa using arity)
      simp only [List.cons_append,List.reverse_cons,List.append_assoc,
        checkArgsFrom,bindOK,pureOK]
      constructor
      · rintro ⟨p,h,z,k,w,hw,rfl⟩
        obtain ⟨u,v,a,c,rfl⟩ := (step w).mp hw
        exact ⟨_,v,⟨p,h,z,k,u,a,rfl⟩,c,plusAssoc (fun i => b.scale (p.use i)) u v⟩
      · rintro ⟨_,v,⟨p,h,z,k,u,a,rfl⟩,c,rfl⟩
        exact ⟨p,h,z,k,_,(step _).mpr ⟨u,v,a,c,rfl⟩,(plusAssoc (fun i => b.scale (p.use i)) u v).symm⟩

-- A partial assignment may leave variables in the next context.
-- Following it by a second one composes both syntax and resource action.
theorem composeAssignments {d : Env} {g h k : Ctx} {s r : Sub} {F G : Uses → Uses}
    (sig : Signature d) (a : Assignment d s g h F) (b : Assignment d r h k G)
    (sa : Safe d g h F) (sb : Safe d h k G) :
    Assignment d (run r ∘ s) g k (G ∘ F) ∧ Safe d g k (G ∘ F) := by
  let joined := Yuta.Decision.Wiring.join sig
    (⟨s,F,a,sa⟩ : Yuta.Decision.Wiring.Wire d g h)
    (⟨r,G,b,sb⟩ : Yuta.Decision.Wiring.Wire d h k)
  exact ⟨joined.valid,joined.safe⟩

theorem unchanged (d : Env) (g : Ctx) :
    Assignment d Expr.var g g id ∧ Safe d g g id := by
  let w := Yuta.Decision.Wiring.unit d g
  exact ⟨w.valid,w.safe⟩

theorem regroup (s r t : Sub) :
    run t ∘ (run r ∘ s) = run (run t ∘ r) ∘ s := by
  funext i
  exact runRun t r (s i)

-- Any split of a chain gives the same term, residual type and demand.
theorem staged {d : Env} {q : Request} {h k : Ctx} {s r : Sub} {F G : Uses → Uses}
    (x : Solution d q) (a : Assignment d s q.ctx h F) (b : Assignment d r h k G)
    (sa : Safe d q.ctx h F) (sb : Safe d h k G) :
    Yuta.Typing.Types (asSig d) k (run r (run s x.val)) (run r (run s q.expected)) ∧
    ∃ u, q.measure d x.val true = .ok u ∧
      Spends d k (run r (run s x.val)) (G (F u)) ∧ InBudget (resources d k) (G (F u)) := by
  obtain ⟨w,l⟩ := composeAssignments (signature (checkedEnv x.property)) a b sa sb
  simp only [runRun]
  exact conservation x.property w l

end Completion

open PolicyRefinement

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
      Yuta.ProgramEvaluation.Certificate.check f false (fun x => x = false) [false] [false] = true ∧
      Reach f false bad ∧ bad ≠ false := by
  let f : Machine Bool Bool Unit := fun _ a => ((),a)
  exact ⟨f,true,by decide +revert,Reach.step (f := f) .init true,by decide⟩

-- Sufficient, not necessary: unchanged expansion transports every
-- property that depends on the expansion alone, alongside opaque typing.
theorem fixedObservation {d e : Env} {q : Request} (s : Solution d q)
    (h : Yuta.ProjectChecking.SameInterface d e) (fresh : e.audit true = .ok ())
    (body : expanded d s.val = expanded e s.val)
    (P : Expr → Prop) (valid : P (expanded d s.val)) :
    ∃ t : Solution e q, t.val = s.val ∧ P (expanded e t.val) := by
  refine ⟨Yuta.ProjectChecking.replayOpaque h (sound s).1 fresh s,rfl,?_⟩
  change P (expanded e s.val)
  exact body ▸ valid

#print axioms weakLaw
#print axioms omittedAction
#print axioms fixedObservation

#print axioms acceptance
#print axioms sound
#print axioms searchImage
#print axioms together
#print axioms packedSolution
#print axioms forgetField
#print axioms noLocalRole
#print axioms localAmbiguity
#print axioms cutArgs
#print axioms composeAssignments
#print axioms unchanged
#print axioms regroup
#print axioms staged
#print axioms Yuta.Information.factor
end Yuta.EvaluationModel.Unification
