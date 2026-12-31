import StaticRelease

/-! Immediate vs deferred consumption for two typed eliminators. There is
no run-time test on the emitted program. The layout is a theorem. -/
namespace DirectAfter
open UK2 OneContext Param Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open Arena.OriginDrop BindingFlow StaticRelease
variable {s : Sig} {g : Ctx} {t : Expr} {D : Fams}

-- A proof carried only by rules with the head variable as the first operand.
def Opens (q : Produced) : Prop :=
  q.schedule.uses 0 = true ∧
  ∀ env bs, Frag.loc env 0 = 0 → ∃ op tail,
    (q.schedule.code env bs).1 = .load 0 :: op :: tail ∧ LocalRelease.opens op = true

def split0 (b c : YutaUsage.Grant) (body : Produced) : Produced :=
  binding.split b c (binding.var 0) body

def call0 : Produced := binding.call (binding.var 0) binding.nil

theorem split0_ok (b c) (body : Produced) : Opens (split0 b c body) := by
  refine ⟨rfl,?_⟩
  intro env bs h
  change ∃ op tail, ((Frag.split b c (.var 0) body.schedule).code env bs).1 =
    .load 0 :: op :: tail ∧ LocalRelease.opens op = true
  simp [Frag.split,Frag.var,bind,pure,StateT.bind,StateT.pure,h]
  cases body.schedule.code _ _
  exact ⟨_,⟨_,rfl⟩,rfl⟩

theorem call0_ok : Opens call0 := by
  refine ⟨rfl,?_⟩
  intro env bs h
  change ∃ op tail, ((Frag.call (.var 0) []).code env bs).1 =
    .load 0 :: op :: tail ∧ LocalRelease.opens op = true
  simp [Frag.call,Frag.args,Frag.var,bind,pure,StateT.bind,StateT.pure,h,LocalRelease.opens]

-- Both specializations reduce to the original type-directed generators.
theorem split {b c A B m} (ok : Tidy s) (j : Types s g (.var 0) (.sigma b c A B))
    (v : Source s (⟨c,B⟩::⟨b,A⟩::g) t) :
    Opens (produce (BindingFlow.target.decompose (motive := m) ok j
      (BindingFlow.target.variableCode 0) v)) := by
  exact split0_ok b c (v.gen (Fused.next (Fused.next id)))

theorem app {k b A B} (ok : Tidy s) (j : Types s g (.var 0) (.pi k b A B))
    (v : Source s g t) (erased : b.live = false) :
    Opens (produce (BindingFlow.target.application ok j
      (BindingFlow.target.variableCode 0) v)) := by
  simp only [produce,BindingFlow.target,Fused.runtime,Fused.application,
    Fused.Algebra.generators,Fused.Algebra.inputs,erased,Bool.false_eq_true,↓reduceIte]
  exact call0_ok

-- The action depends only on the binder and on the substitution at exit.
def after (g : Ctx) (q : Produced) : BindingRelease.ScopeCode → PaidCode.After
  | [] => .keep
  | x::_ =>
    if g[0]?.map Binder.mode == some linear && x.fresh && !q.ask true 0
    then .freeTop else .keep

def actions (a : PaidCode.After) (ids : List Nat) : Schedule :=
  match a with
  | .freeTop => ⟨some 0,ids.erase 0⟩
  | .keep => ⟨none,ids⟩

-- The substitution for the newest binder is the singleton identity route.
-- Older claims are all shifted. No search through the exit list is necessary.
theorem headClaim (q : Produced) (xs : BindingRelease.ScopeCode) (r bs rest) :
    (after g q xs = .freeTop) ↔
      g[0]?.map Binder.mode = some linear ∧
      0 ∈ (BindingRelease.generate q.code xs r bs rest).ids := by
  have ids : (BindingRelease.generate q.code xs r bs rest).ids =
      ReadSub.drops q.code.rights (StockRoute.routes (BindingRelease.rights xs))
        (BindingRelease.issued xs) := by
    unfold BindingRelease.generate StockRoute.staticPlan ReadSub.plan
    dsimp only; split <;> rfl
  rw [ids]
  cases xs with
  | nil => simp [after,BindingRelease.issued,ReadSub.drops]
  | cons x xs =>
    cases e : x.fresh <;>
      simp [after,BindingRelease.issued,BindingRelease.rights,StockRoute.routes,StockRoute.extend,
        ReadSub.drops,ReadSub.keeps,ReadSub.query,Produced.code,e] <;> grind

def generate (g : Ctx) (q : Produced) (_ : Opens q)
    (xs : BindingRelease.ScopeCode) (r : Rho) (bs : Blocks) (rest : Stack) : Plan :=
  let p := BindingRelease.generate q.code xs r bs rest
  ⟨p.program,p.stack,actions (after g q xs) p.ids⟩

theorem equivalent (q : Produced) (o : Opens q) (xs r bs rest)
    (slot : ∃ y, r[0]? = some (some y)) :
    generate g q o xs r bs rest = auto g ⟨q.code,.opens 0⟩ xs r bs rest := by
  let p := BindingRelease.generate q.code xs r bs rest
  have loc : Frag.loc (Yuta.Memory.dense (selectEnv q.schedule.uses r)) 0 = 0 := by
    obtain ⟨y,h⟩ := slot
    cases r with
    | nil => contradiction
    | cons x rs =>
      simp at h
      subst x
      simp [selectEnv,o.1,Yuta.Memory.dense,Frag.loc]
  obtain ⟨op,tail,eq,yes⟩ := o.2 _ bs loc
  have lay : layout p.program.entry = true := by
    simp only [p,BindingRelease.generate,StockRoute.staticPlan,ReadSub.plan,Produced.code]
    cases he : q.schedule.code (Yuta.Memory.dense (selectEnv q.schedule.uses r)) bs with
    | mk ops blocks =>
      rw [he] at eq
      simp only at eq ⊢
      rw [eq]
      exact yes
  change Plan.mk _ _ (actions (after g q xs) p.ids) =
    Plan.mk _ _ (choose (admitHead g ⟨q.code,.opens 0⟩ p.program.entry) p.ids)
  have use : q.code.rights.use 0 = true := o.1
  have head : after g q xs = .freeTop ↔ g[0]?.map Binder.mode = some linear ∧ 0 ∈ p.ids :=
    headClaim q xs r bs rest
  unfold actions admitHead
  cases h : after g q xs <;> by_cases mode : g[0]?.map Binder.mode = some linear <;>
    by_cases owns : 0 ∈ p.ids <;> simp [h,mode,owns,choose,lay,use] at head ⊢

theorem safe {u tree σ b r a bs rest store H L xs vs}
    (c : Source D.sig g t) (o : Opens (produce c))
    (ok : StockRoute.Ready (D := D) (codeOf c) u tree σ b r a bs rest store H L)
    (prior : BindingRelease.Valid xs vs a r rest store) :
    let p := BindingRelease.generate (produce c).code xs r bs rest
    ∃ b' v w z post N,
      UK3.Star (UK3.run σ t) w ∧ Points b' v w ∧
      Sound (resumed z v rest []) post ∧ OwnedStore post ∧
      (∀ i ∈ p.ids.map (BindingRelease.locations vs), ¬Pop.Has post i) ∧
      ∀ n ≥ N, (generate g (produce c) o xs r bs rest).run vs store n = some (post,ret v::rest) := by
  have used := o.1
  unfold produce at used
  rw [← c.atId ok.paid.tree,(result tree).1,Tree.use] at used
  obtain ⟨y,_,get,_⟩ := ok.stock.read 0 used
  rw [equivalent _ o _ _ _ _ ⟨y,get⟩]
  exact autoChecked (codeOf c) (.opens 0) ok prior

#print axioms safe
end DirectAfter
