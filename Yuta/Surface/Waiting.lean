import Yuta.Surface.Agreement

namespace Surface.Reread.WaitingProof
open Surface Surface.Reread UK2

/- Successful comparisons use the same normal form on both sides. -/
section
abbrev Local := String × Expr × Expr
variable {v : View} {c d : Case} {p : Pos} {ps : List Surface.Param} {b : Syn}
  {g : Expr} {w : Reread.Waiting}

private theorem bindOK {α β} {x : R α} {f : α → R β} {y}
    (h : (x >>= f) v c = .ok (y,d)) :
    ∃ a e, x v c = .ok (a,e) ∧ f a v e = .ok (y,d) := by
  change Except.bind (x v c) (fun t => f t.1 v t.2) = _ at h
  cases q : x v c with
  | error => rw [q] at h; cases h
  | ok t => rw [q] at h; exact ⟨t.1,t.2,rfl,h⟩

private theorem settled {x y} (h : settle x v c = .ok (y,d)) :
    d = c ∧ settleIn v.w.defs c.facts x = .ok y := by
  change ofE (settleIn v.w.defs c.facts x) v c = _ at h
  cases q : settleIn v.w.defs c.facts x <;> rw [q] at h <;> cases h
  exact ⟨rfl,rfl⟩

def Common (v : View) (c : Case) (x y : Expr) : Prop :=
  ∃ u, settleIn v.w.defs c.facts x = .ok u ∧ settleIn v.w.defs c.facts y = .ok u

def SameLocal (v : View) (c : Case) (x y : Option (Expr × Expr)) : Prop :=
  match x,y with
  | none,none => True
  | some (t,a),some (u,b) => Common v c t u ∧ Common v c a b
  | _,_ => False

/-- The interface for a future comparison on a smaller set of names. -/
def OnNames (v : View) (c : Case) (xs ys : List Local) (names : String → Prop) : Prop :=
  ∀ k, names k → SameLocal v c (xs.lookup k) (ys.lookup k)

theorem onUsed {xs ys : List Local} {used tested : String → Prop}
    (covers : ∀ k, used k → tested k) (h : OnNames v c xs ys tested) :
    OnNames v c xs ys used := fun k hk => h k (covers k hk)

private def test (xs ys : List Local) (k : String) : R Bool := do
  match xs.lookup k,ys.lookup k with
  | some (t,a),some (u,b) => return (← settle t) == (← settle u) && (← settle a) == (← settle b)
  | none,none => return true
  | _,_ => return false

private theorem testSpec {xs ys k yes} (h : test xs ys k v c = .ok (yes,d)) :
    d = c ∧ (yes = true → SameLocal v c (xs.lookup k) (ys.lookup k)) := by
  unfold test at h
  cases u : xs.lookup k <;> cases r : ys.lookup k <;> rw [u,r] at h
  · cases h; exact ⟨rfl,fun _ => trivial⟩
  · cases h; exact ⟨rfl,by intro bad; cases bad⟩
  · cases h; exact ⟨rfl,by intro bad; cases bad⟩
  · rename_i x y
    obtain ⟨t,a⟩ := x
    obtain ⟨z,b⟩ := y
    dsimp only at h
    obtain ⟨_,_,st,q₁⟩ := bindOK h
    obtain ⟨rfl,ht⟩ := settled st
    obtain ⟨_,_,sz,q₂⟩ := bindOK q₁
    obtain ⟨rfl,hz⟩ := settled sz
    obtain ⟨_,_,sa,q₃⟩ := bindOK q₂
    obtain ⟨rfl,ha⟩ := settled sa
    obtain ⟨_,_,sb,q₄⟩ := bindOK q₃
    obtain ⟨rfl,hb⟩ := settled sb
    cases q₄
    refine ⟨rfl,fun eq => ?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨⟨_,ht,hz⟩,⟨_,ha,hb⟩⟩

private theorem locals {xs ys names yes}
    (h : List.allM (test xs ys) names v c = .ok (yes,d)) :
    d = c ∧ (yes = true → OnNames v c xs ys (· ∈ names)) := by
  induction names with
  | nil => cases h; exact ⟨rfl,fun _ _ m => by cases m⟩
  | cons x xs ih =>
    rw [List.allM] at h
    obtain ⟨a,e,p,q⟩ := bindOK h
    have eq := (testSpec p).1
    subst e
    cases a with
    | false => cases q; exact ⟨rfl,by intro bad; cases bad⟩
    | true =>
      obtain ⟨rfl,tail⟩ := ih q
      refine ⟨rfl,fun eq k m => ?_⟩
      cases m with
      | head => exact (testSpec p).2 rfl
      | tail _ m => exact tail eq k m

structure ComparedAt (v : View) (c : Case) (p : Pos) (ps : List Param) (b : Syn)
    (g : Expr) (w : Reread.Waiting) : Prop where
  site : (w.pos == p && w.view.mods == v.mods && w.view.tps == v.tps) = true
  params : w.params = ps
  body : w.body = b
  type : Common v c w.type g
  values : OnNames v c v.vars w.view.vars (· ∈ b.refs (ps.map nameOf))

theorem sameWaitingSpec {yes} (q : sameWaiting p ps b g w v c = .ok (yes,d)) :
    d = c ∧ (yes = true → ComparedAt v c p ps b g w) := by
  unfold sameWaiting at q
  obtain ⟨_,_,r,q⟩ := bindOK q
  cases r
  split at q
  · rename_i site
    split at q
    · rename_i code
      simp only [Bool.and_eq_true,SourceEq.params_eq,SourceEq.syn_eq] at code
      obtain ⟨_,_,sh₁,qa⟩ := bindOK q
      obtain ⟨rfl,h₁⟩ := settled sh₁
      obtain ⟨_,_,sh₂,qb⟩ := bindOK qa
      obtain ⟨rfl,h₂⟩ := settled sh₂
      split at qb
      · rename_i eq
        cases eq_of_beq eq
        obtain ⟨rfl,l⟩ := locals (xs := v.vars) (ys := w.view.vars)
          (names := b.refs (ps.map nameOf)) qb
        exact ⟨rfl,fun e => ⟨site,code.1,code.2,⟨_,h₁,h₂⟩,l e⟩⟩
      · cases qb; exact ⟨rfl,by intro bad; cases bad⟩
    · cases q; exact ⟨rfl,by intro bad; cases bad⟩
  · cases q; exact ⟨rfl,by intro bad; cases bad⟩

theorem Common.agree {θ : SigMap} {x y} (h : Common v c x y) (fits : Fits θ v c) :
    Agree θ x y := by
  obtain ⟨_,a,b⟩ := h
  have k := @settleSame θ fits.names.closed _ _ _ _ fits.defs fits.facts a
  exact k.trans (settleSame fits.names.closed fits.defs fits.facts b).symm

/-- No choice of a list of free names is baked into the semantic rule. -/
theorem sameWaitingAgrees {θ : SigMap} (fits : Fits θ v c)
    (run : sameWaiting p ps b g w v c = .ok (true,d))
    {used : String → Prop} (covers : ∀ k, used k → k ∈ b.refs (ps.map nameOf)) :
    d = c ∧ w.params = ps ∧ w.body = b ∧ Agree θ w.type g ∧
      ∀ k, used k → match v.vars.lookup k,w.view.vars.lookup k with
      | none,none => True
      | some (t,a),some (u,e) => Agree θ t u ∧ Agree θ a e
      | _,_ => False := by
  obtain ⟨rfl,h⟩ := sameWaitingSpec run
  have eq := h rfl
  refine ⟨rfl,eq.params,eq.body,eq.type.agree fits,?_⟩
  intro k hk
  have same := onUsed covers eq.values k hk
  unfold SameLocal at same
  split at same <;> simp_all only
  exact ⟨same.1.agree fits,same.2.agree fits⟩

#print axioms sameWaitingAgrees
#print axioms sameWaitingSpec
#print axioms onUsed

theorem findSpec {ws : List Reread.Waiting} {res}
    (q : (ws.findM? (sameWaiting p ps b g)) v c = .ok (res,d)) :
    d = c ∧ ∀ f, res = some f → f ∈ ws ∧ sameWaiting p ps b g f v c = .ok (true,c) := by
  induction ws with
  | nil => cases q; exact ⟨rfl,by intros; contradiction⟩
  | cons a ws ih =>
    rw [List.findM?] at q
    obtain ⟨yes,state,test,tail⟩ := bindOK q
    have fixed := (sameWaitingSpec test).1
    subst state
    cases yes with
    | true =>
      cases tail
      exact ⟨rfl,fun f eq => by cases eq; exact ⟨.head _,test⟩⟩
    | false =>
      obtain ⟨rfl,h⟩ := ih tail
      exact ⟨rfl,fun f eq => ⟨.tail _ (h f eq).1,(h f eq).2⟩⟩

/-- Parameterised by the relation interpreting a name at a closure and type.
    The relation may refer to a fixed valuation and source module. -/
abbrev Represents := String → View → List String → Syn → Expr → Prop

def Table (rep : Represents) (ws : List Reread.Waiting) : Prop :=
  ∀ w ∈ ws, rep w.name w.view (w.params.map nameOf) w.body w.type

/-- A suffix extension installs just the new globals and retains both
    portions of the table with the same interpretation. -/
theorem keepTable {rep : Represents} {ws new : List Reread.Waiting}
    (ext : ws = new ++ c.waiting) (old : Table rep c.waiting) (added : Table rep new) :
    Table rep (c.keep ws).waiting ∧ (c.keep ws).env.globals =
      new.map (fun f => ⟨f.name,⟨reuse,f.type⟩,.external⟩) ++ c.env.globals := by
  subst ws
  constructor
  · intro w mem
    rcases List.mem_append.mp mem with i | i
    · exact added w i
    · exact old w i
  · simp [Case.keep]

theorem laterTable {rep : Represents} {result}
    (run : Reread.later p ps b g v c = .ok (result,d)) (old : Table rep c.waiting)
    (fresh : (c.waiting.findM? (sameWaiting p ps b g)) v c = .ok (none,c) →
      rep (waitName c.waiting.length) v (ps.map nameOf) b g)
    (used : String → Prop) (covers : ∀ k, used k → k ∈ b.refs (ps.map nameOf))
    (transport : ∀ w ∈ c.waiting,
      (w.pos == p && w.view.mods == v.mods && w.view.tps == v.tps) = true →
      Common v c w.type g → OnNames v c v.vars w.view.vars used →
      rep w.name w.view (ps.map nameOf) b w.type → rep w.name v (ps.map nameOf) b g) :
    Table rep d.waiting ∧ c.waiting <:+ d.waiting ∧
    ∃ k, result = (.global k,g) ∧ rep k v (ps.map nameOf) b g := by
  unfold Reread.later at run
  obtain ⟨_,_,readC,rest⟩ := bindOK run
  cases readC
  obtain ⟨res,_,search,ret⟩ := bindOK rest
  obtain ⟨rfl,found⟩ := findSpec search
  cases res with
  | some w =>
    cases ret
    obtain ⟨mem,hit⟩ := found w rfl
    have eq := (sameWaitingSpec hit).2 rfl
    have previous := old w mem
    rw [eq.params,eq.body] at previous
    have env := onUsed (used := used) covers eq.values
    exact ⟨old,⟨[],rfl⟩,_,rfl,transport w mem eq.site eq.type env previous⟩
  | none =>
    have fresh := fresh search
    cases ret
    refine ⟨?_,⟨[_],rfl⟩,_,rfl,fresh⟩
    intro f mem
    cases mem with
    | head => exact fresh
    | tail _ mem => exact old f mem

#print axioms laterTable
#print axioms keepTable

/-- Closure under the three contexts in stuckOn. -/
structure Congruent (E : Expr → Expr → Prop) : Prop where
  app : ∀ {x y}, E x y → ∀ a, E (.app x a) (.app y a)
  elim : ∀ {x y}, E x y → ∀ k i m bs, E (.elim k i m bs x) (.elim k i m bs y)
  split : ∀ {x y}, E x y → ∀ m b, E (.split x m b) (.split y m b)

def Preserves (rep : Represents) (E : Expr → Expr → Prop) (v : View)
    (x : Expr) (run : R (Option Expr)) : Prop :=
  ∀ {c d o}, Table rep c.waiting → run v c = .ok (o,d) →
    Table rep d.waiting ∧ ∀ y, o = some y → E x y

private theorem mapResult {rep E x run} {ctx : Expr → Expr}
    (h : Preserves rep E v x run) (cong : ∀ {y}, E x y → E (ctx x) (ctx y)) :
    Preserves rep E v (ctx x) (do return (← run).map ctx) := by
  intro c d o tab q
  obtain ⟨res,_,r,out⟩ := bindOK q
  obtain ⟨tab',eq⟩ := h tab r
  cases out
  refine ⟨tab',fun y e => ?_⟩
  cases res with
  | none => cases e
  | some z => cases e; exact cong (eq z rfl)

private theorem tryInner {rep E x run fallback} {ctx : Expr → Expr}
    (h : Preserves rep E v x run) (other : Preserves rep E v x fallback)
    (cong : ∀ {y}, E x y → E (ctx x) (ctx y)) :
    Preserves rep E v (ctx x) (do
      if let some y ← run then return some (ctx y)
      return (← fallback).map ctx) := by
  intro c d o tab q
  obtain ⟨res,_,r,out⟩ := bindOK q
  obtain ⟨tab',eq⟩ := h tab r
  cases res with
  | some z =>
    cases out
    exact ⟨tab',fun y e => by cases e; exact cong (eq z rfl)⟩
  | none => exact mapResult other cong tab' out

theorem stuckOnTable {rep E} {f : Expr → R (Option Expr)} (cong : Congruent E)
    (step : ∀ x, Preserves rep E v x (f x)) :
    ∀ x, Preserves rep E v x (stuckOn f x) := by
  intro x
  induction x using Expr.rec (motive_2 := fun _ => True) with
  | app x a ih _ =>
    rw [stuckOn]
    exact mapResult (ctx := (.app · a)) ih (fun h => cong.app h a)
  | elim k i m bs x _ _ ih =>
    rw [stuckOn]
    exact tryInner (ctx := (.elim k i m bs ·)) ih (step x) (fun h => cong.elim h k i m bs)
  | split x m b ih _ _ =>
    rw [stuckOn]
    exact tryInner (ctx := (.split · m b)) ih (step x) (fun h => cong.split h m b)
  | nil | cons => trivial
  | _ =>
    rw [stuckOn] <;> try solve | intros; contradiction
    intro c d o tab q
    cases q
    exact ⟨tab,by intros; contradiction⟩

theorem stuckOnAgrees {θ : SigMap} {rep} {f : Expr → R (Option Expr)}
    (step : ∀ x, Preserves rep (Agree θ) v x (f x)) :
    ∀ x, Preserves rep (Agree θ) v x (stuckOn f x) :=
  stuckOnTable ⟨fun h a => h.app (.refl a),fun h _ _ _ bs => Agree.elim (.all bs) h,
    fun h _ b => h.split (.refl b)⟩ step

/-- The actual search used by equal. A failed candidate may also grow the
    table, so the induction hypothesis is needed for both Boolean answers. -/
theorem stuckOnAsked {θ : SigMap} {rep : Represents} {fuel : Nat}
    (ih : ∀ {x y c d yes}, Table rep c.waiting →
      equal fuel x y v c = .ok (yes,d) → Table rep d.waiting ∧ (yes = true → Agree θ x y))
    {asked : List (Expr × Expr)} (facts : Holds θ asked) :
    ∀ x, Preserves rep (Agree θ) v x (stuckOn (fun s => do
      let some (_,t) ← asked.findM? fun (a,_) => equal fuel s a | return none
      return some t) x) := by
  apply stuckOnAgrees
  intro s
  have find : ∀ {xs : List (Expr × Expr)} {c d : Case} {o}, Holds θ xs → Table rep c.waiting →
      xs.findM? (m := R) (fun (a,_) => equal fuel s a) v c = .ok (o,d) →
      Table rep d.waiting ∧ ∀ a b, o = some (a,b) → Agree θ s b := by
    intro xs
    induction xs with
    | nil =>
      intro c d o _ tab q
      cases q
      exact ⟨tab,by intros; contradiction⟩
    | cons f xs rest =>
      intro c d o holds tab q
      rw [List.findM?] at q
      obtain ⟨yes,e,run,tail⟩ := bindOK q
      obtain ⟨next,eq⟩ := ih tab run
      cases yes with
      | false => exact rest (fun g m => holds g (.tail _ m)) next tail
      | true =>
        cases tail
        refine ⟨next,fun a b hit => ?_⟩
        cases hit
        exact (eq rfl).trans (holds _ (.head _))
  intro c d o tab q
  obtain ⟨res,e,search,out⟩ := bindOK q
  obtain ⟨next,eq⟩ := find facts tab search
  cases res with
  | none => cases out; exact ⟨next,by intros; contradiction⟩
  | some f =>
    obtain ⟨x,y⟩ := f
    cases out
    exact ⟨next,fun _ h => by cases h; exact eq x y rfl⟩

#print axioms stuckOnAsked
#print axioms stuckOnAgrees
#print axioms stuckOnTable

end
end Surface.Reread.WaitingProof
