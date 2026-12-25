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

-- The checker normalizes the annotation and reserves one level of fuel
-- for pack. Expose both obligations before applying the shared budget.
open UK3 in
theorem packedSolution {d : Env} {g : Ctx} {s a e x y : Expr} {b c : YutaUsage.Mode}
    (shape : norm 96 s = .ok (.sigma b c a e)) :
    Request.check ⟨g,s⟩ d (.pack s x y) = .ok () ↔
      Request.form ⟨g,s⟩ d true = .ok () ∧
      (∃ t l, infer d 511 false g s = .ok t ∧ sortLevel t.ty = .ok l) ∧
      same s s = .ok () ∧
      ∃ p r, infer d 511 b.consumes g x = .ok p ∧
        same p.ty (UK2.subst [] a) = .ok () ∧
        infer d 511 c.consumes g y = .ok r ∧
        same r.ty (UK2.subst [x] e) = .ok () ∧
        InBudget (resources d g) (fun i => b.weight * p.use i + (c.weight * r.use i + 0)) := by
  rw [acceptance]
  unfold Request.measure Request.measureAt
  rw [show 512 = 511 + 1 from rfl]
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
    obtain ⟨test,k⟩ := (factors view valid).mp (by
      rintro ⟨⟨x,y⟩,p⟩ ⟨⟨x',z⟩,q⟩ (rfl : x = x')
      exact h x y z p q)
    exact ⟨test,fun x y p => k ⟨(x,y),p⟩⟩
  · rintro ⟨test,h⟩ x y z hy hz
    exact (h x y hy).trans (h x z hz).symm

-- Equal inputs to a classifier must give equal answers. Even knowing
-- the candidate and its entire local demand need not reveal its client.
theorem noLocalRole {X Y : Type} (localView : X → Y) (role : X → Prop)
    {x y : X} (h : localView x = localView y) (a : role x) (b : ¬role y) :
    ¬∃ test : Y → Prop, ∀ t, role t ↔ test (localView t) := by
  intro k
  exact b (((factors localView role).mpr k x y h).mp a)

-- Concrete obstruction. The same local request and mode accompany
-- two contracts. Even unique determination by the law is non-local.
theorem localAmbiguity (q : Request) (m : YutaUsage.Mode) (candidate : Expr) (u : Uses) :
    ¬∃ test : (Request × YutaUsage.Mode × Expr × Uses) → Prop,
      ∀ law : Bool → Prop, (∃ b, law b ∧ ∀ a, law a → a = b) ↔ test (q,m,candidate,u) := by
  apply noLocalRole (fun _ : Bool → Prop => (q,m,candidate,u))
    (fun law => ∃ b, law b ∧ ∀ a, law a → a = b) (x := fun b => b = false) (y := fun b => b = b) rfl
  · exact ⟨false,rfl,fun _ h => h⟩
  · rintro ⟨b,_,h⟩
    exact Bool.false_ne_true ((h false rfl).trans (h true rfl).symm)

section Completion
open UK3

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
  refine ⟨⟨?_,⟨?_,?_,?_⟩,?_⟩,fun u ok => sb _ (sa u ok)⟩
  · intro i v found
    rw [← runRun]
    exact substitution sig (a.1 i v found) b.1
  · have f := a.2.1.linear
    have j := b.2.1.linear
    exact ⟨by simp [f.empty,j.empty],by intros; simp [f.add,j.add],
      by intros; simp [f.scale,j.scale],fun p => j.arms (f.arms p)⟩
  · intro e i mem
    exact (congrArg G (a.2.1.globals e i mem)).trans (b.2.1.globals e i mem)
  · exact fun u cap => b.2.1.capture _ (a.2.1.capture u cap)
  · exact fun i v found => spendSub (F := G) (u := F (delta i)) sig (a.2.2 i v found) b

theorem unchanged (d : Env) (g : Ctx) :
    Assignment d Expr.var g g id ∧ Safe d g g id := by
  have unit : ∀ t, run Expr.var t = t := by
    intro t
    have z := congrFun (runShift 0) t
    simpa using z.trans (lift_zero t)
  refine ⟨⟨?_,⟨⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun h => h⟩,
    fun _ _ _ => rfl,fun _ h => h⟩,fun _ _ e => .var e⟩,fun _ h => h⟩
  intro i b found
  rw [unit]
  exact .var found

theorem regroup (s r t : Sub) :
    run t ∘ (run r ∘ s) = run (run t ∘ r) ∘ s := by
  funext i
  exact runRun t r (s i)

-- Any split of a chain gives the same term, residual type and demand.
theorem staged {d : Env} {q : Request} {h k : Ctx} {s r : Sub} {F G : Uses → Uses}
    (x : Solution d q) (a : Assignment d s q.ctx h F) (b : Assignment d r h k G)
    (sa : Safe d q.ctx h F) (sb : Safe d h k G) :
    Judges d k (run r (run s x.val)) (run r (run s q.expected)) ∧
    ∃ u, q.measure d x.val true = .ok u ∧
      Spends d k (run r (run s x.val)) (G (F u)) ∧ InBudget (resources d k) (G (F u)) := by
  obtain ⟨w,l⟩ := composeAssignments (signature (checkedEnv x.property)) a b sa sb
  simp only [runRun]
  exact conservation x.property w l

end Completion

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
#print axioms packedSolution
#print axioms forgetField
#print axioms noLocalRole
#print axioms localAmbiguity
#print axioms cutArgs
#print axioms composeAssignments
#print axioms unchanged
#print axioms regroup
#print axioms staged
#print axioms factors
#print axioms exchange
end UKModel.Unification
