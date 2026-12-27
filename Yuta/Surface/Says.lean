import Yuta.Surface.Equality
import Yuta.Surface.Inputs

/-! What a step of the second reading says of its answer. `Says` speaks of all
values `θ` of the unknown constants that are good for the case: the answer has
only constants with a value, a value that has to be opened is a member of its
type, and `absurd` is reached for no `θ`. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev)

structure Later (c d : Case) : Prop where
  old : ∀ g ∈ c.env.globals, g ∈ d.env.globals
  next : c.next ≤ d.next
  facts : d.facts = c.facts
  parts : d.parts = c.parts
  fams : d.env.families = c.env.families
  globs : ∀ g ∈ d.env.globals, g ∈ c.env.globals ∨
    (∃ n, c.next ≤ n ∧ n < d.next ∧ g.name = freshName n)

structure Grow (L : String → Prop) (c : Case) (L' : String → Prop) (d : Case)  : Prop extends Later c d where
  sub : ∀ k, L k → L' k
  back : ∀ k, L' k → L k

variable {s : Sig} {L L' M : String → Prop} {v : View} {c d e : Case}
theorem Later.refl (c) : Later c c :=
  ⟨fun _ i => i,Nat.le_refl _,rfl,rfl,rfl,fun _ => .inl⟩
theorem Later.trans (h : Later c d) (k : Later d e) : Later c e := by
  refine ⟨fun x i => k.old _ (h.old x i),Nat.le_trans h.next k.next,
    k.facts.trans h.facts,k.parts.trans h.parts,k.fams.trans h.fams,?_⟩
  intro g i
  rcases k.globs g i with old | ⟨n,l,u,r⟩
  · rcases h.globs g old with old | ⟨n,l,u,r⟩
    · exact .inl old
    · exact .inr ⟨n,l,Nat.lt_of_lt_of_le u k.next,r⟩
  · exact .inr ⟨n,Nat.le_trans h.next l,u,r⟩
theorem Grow.refl (L c) : Grow L c L c := ⟨.refl c,fun _ h => h,fun _ h => h⟩
theorem Grow.trans (h : Grow L c L' d) (k : Grow L' d M e) : Grow L c M e :=
  ⟨h.toLater.trans k.toLater,fun x i => k.sub x (h.sub x i),fun x i => h.back x (k.back x i)⟩

variable (s : Sig)
structure Says {α} (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R α)
    (A : (String → Prop) → α → Prop) (B : SigMap → α → Prop) : Prop where
  ok : ∀ r d, x v c = .ok (r,d) → ∃ L', Grow L c L' d ∧ Made L' v d ∧ A L' r ∧
    ∀ θ, Good L θ s v c → P θ → ∃ θ', Ext L θ θ' ∧ Good L' θ' s v d ∧ B θ' r
  opened : ∀ t a, x v c = .error (.open_ t a) →
    ∃ L' d, Grow L c L' d ∧ Made L' v d ∧ In L' 0 t ∧ In L' 0 a ∧
      ∀ θ, Good L θ s v c → P θ →
        ∃ η, Ext L θ η ∧ Good L' η s v d ∧ El s.fams (η.act t) (η.act a)
  never : x v c = .error .never → ∀ θ, Good L θ s v c → P θ → False

variable {s} {α β : Type} {P Q : SigMap → Prop} {x : R α} {A A' : (String → Prop) → α → Prop} {B B' : SigMap → α → Prop}

theorem Says.weaken (h : Says s Q L v c x A B) (p : ∀ θ, Good L θ s v c → P θ → Q θ) (a : ∀ L' d r, Grow L c L' d → A L' r → A' L' r)
    (b : ∀ L' d θ θ' r, Good L θ s v c → P θ → Ext L θ θ' → Good L' θ' s v d → A L' r → B θ' r → B' θ' r) : Says s P L v c x A' B' where
  ok r d q := by
    obtain ⟨L',g,m,z,w⟩ := h.ok r d q
    refine ⟨L',g,m,a _ _ _ g z,fun θ y k => ?_⟩
    obtain ⟨θ',e,g',b'⟩ := w θ y (p θ y k)
    exact ⟨θ',e,g',b _ _ _ _ _ y k e g' z b'⟩
  opened t a q := by
    obtain ⟨L',d,g,m,x,y,z⟩ := h.opened t a q
    exact ⟨L',d,g,m,x,y,fun θ g k => z θ g (p θ g k)⟩
  never q θ g k := h.never q θ g (p θ g k)

/-- After a step that gave `r`. -/
def After (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (B : SigMap → Prop) (θ' : SigMap) : Prop :=
  B θ' ∧ ∃ θ, P θ ∧ Good L θ s v c ∧ Ext L θ θ'

/-- Choose the interpretation used in the continuation. A postcondition
    that says only that a new name is typed can forget its body. -/
theorem Says.bindWith {f : α → R β} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
    (h : Says s P L v c x A B)
    (k : ∀ r d, x v c = .ok (r,d) →
      ∃ M Q, Grow L c M d ∧
        (∀ θ, Good L θ s v c → P θ → ∃ η, Ext L θ η ∧ Good M η s v d ∧ Q η) ∧
        Says s Q M v d (f r) A' B') : Says s P L v c (x >>= f) A' B' where
  ok r e q := by
    obtain ⟨r₁,d,q₁,q⟩ := runBind.mp q
    obtain ⟨L₁,Q,g₁,w₁,next⟩ := k _ _ q₁
    obtain ⟨L₂,g₂,m₂,a₂,w₂⟩ := next.ok _ _ q
    refine ⟨L₂,g₁.trans g₂,m₂,a₂,fun θ g p => ?_⟩
    obtain ⟨θ₁,e₁,g',b⟩ := w₁ θ g p
    obtain ⟨θ₂,e₂,g'',b'⟩ := w₂ θ₁ g' b
    exact ⟨θ₂,e₁.trans e₂ g₁.sub,g'',b'⟩
  opened t a q := by
    rcases runError q with q | ⟨r₁,d,q₁,q⟩
    · exact h.opened t a q
    obtain ⟨L₁,Q,g₁,w₁,next⟩ := k _ _ q₁
    obtain ⟨L₂,e,g₂,m₂,kt,ka,w₂⟩ := next.opened _ _ q
    refine ⟨L₂,e,g₁.trans g₂,m₂,kt,ka,fun θ g p => ?_⟩
    obtain ⟨θ₁,e₁,g',b⟩ := w₁ θ g p
    obtain ⟨θ₂,e₂,g'',j⟩ := w₂ θ₁ g' b
    exact ⟨θ₂,e₁.trans e₂ g₁.sub,g'',j⟩
  never q := by
    rcases runError q with q | ⟨r₁,d,q₁,q⟩
    · exact h.never q
    obtain ⟨L₁,Q,g₁,w₁,next⟩ := k _ _ q₁
    intro θ g p
    obtain ⟨θ₁,e₁,g',b⟩ := w₁ θ g p
    exact next.never q θ₁ g' b

/-- Keep the successful run when the next premise concerns the actual
    argument produced by this step. -/
theorem Says.bindRun {f : α → R β} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop} (h : Says s P L v c x A B)
    (k : ∀ r L' d, x v c = .ok (r,d) → Grow L c L' d → Made L' v d → A L' r → Says s (After s P L v c (B · r)) L' v d (f r) A' B') : Says s P L v c (x >>= f) A' B' := by
  refine h.bindWith fun r d run => ?_
  obtain ⟨M,gr,m,a,ok⟩ := h.ok _ _ run
  refine ⟨M,_,gr,?_,k r M d run gr m a⟩
  intro θ g p
  obtain ⟨η,e,g',b⟩ := ok θ g p
  exact ⟨η,e,g',b,θ,p,g,e⟩

theorem Says.bind {f : α → R β} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop} (h : Says s P L v c x A B)
    (k : ∀ r L' d, Grow L c L' d → Made L' v d → A L' r → Says s (After s P L v c (B · r)) L' v d (f r) A' B') : Says s P L v c (x >>= f) A' B' :=
  h.bindRun fun r M d _ => k r M d

theorem Says.pure {r : α} (m : Made L v c) (a : A L r) (b : ∀ θ, Good L θ s v c → P θ → B θ r) : Says s P L v c (pure r) A B where
  ok _ _ q := by cases q; exact ⟨L,.refl _ _,m,a,fun θ g p => ⟨θ,.refl _ _,g,b θ g p⟩⟩
  opened _ _ q := by cases q
  never q := by cases q

theorem Says.stop {m} : Says s P L v c (throw (.wrong m) : R α) A B where
  ok _ _ q := by cases q
  opened _ _ q := by cases q
  never q := by cases q
theorem Says.wrong {p m} : Says s P L v c (Reread.wrong p m : R α) A B := .stop
theorem Says.deep : Says s P L v c (tooDeep : R α) A B := .stop
theorem Says.absurd (h : ∀ θ, Good L θ s v c → P θ → False) : Says s P L v c (unreachable : R α) A B where
  ok _ _ q := by rcases runUnreachable (α := α) (v := v) (c := c) with e | ⟨_,e⟩ <;> rw [e] at q <;> cases q
  opened _ _ q := by rcases runUnreachable (α := α) (v := v) (c := c) with e | ⟨_,e⟩ <;> rw [e] at q <;> cases q
  never q := by
    rcases runUnreachable (α := α) (v := v) (c := c) with e | ⟨_,e⟩ <;> rw [e] at q <;> cases q
    exact h

/-- A step that only looks. -/
def Quiet (x : R α) (A : View → Case → α → Prop) : Prop := ∀ v c, (∀ r d, x v c = .ok (r,d) → d = c ∧ A v c r) ∧ ∀ e, x v c = .error e → ∃ m, e = .wrong m
theorem Quiet.says {A₀ : View → Case → α → Prop} (h : Quiet x A₀) (m : Made L v c) (a : ∀ r, A₀ v c r → A L r)
    (b : ∀ r θ, Good L θ s v c → P θ → A₀ v c r → B θ r) : Says s P L v c x A B where
  ok r d q := by obtain ⟨rfl,z⟩ := (h v c).1 r d q; exact ⟨L,.refl _ _,m,a r z,fun θ g p => ⟨θ,.refl _ _,g,b r θ g p z⟩⟩
  opened _ _ q := by obtain ⟨_,e⟩ := (h v c).2 _ q; cases e
  never q := by obtain ⟨_,e⟩ := (h v c).2 _ q; cases e

/-- After a look nothing has changed. -/
theorem Quiet.then_ {f : α → R β} {A₀ : View → Case → α → Prop} {A : (String → Prop) → β → Prop} {B : SigMap → β → Prop} (h : Quiet x A₀)
    (k : ∀ r, A₀ v c r → Says s P L v c (f r) A B) : Says s P L v c (x >>= f) A B where
  ok r e q := by
    obtain ⟨a,d,p,q'⟩ := runBind.mp q
    obtain ⟨rfl,z⟩ := (h v c).1 _ _ p
    exact (k a z).ok r e q'
  opened t a q := by
    rcases runError q with q | ⟨a,d,p,q'⟩
    · obtain ⟨_,e⟩ := (h v c).2 _ q; cases e
    · obtain ⟨rfl,z⟩ := (h v c).1 _ _ p
      exact (k a z).opened _ _ q'
  never q := by
    rcases runError q with q | ⟨a,d,p,q'⟩
    · obtain ⟨_,e⟩ := (h v c).2 _ q; cases e
    · obtain ⟨rfl,z⟩ := (h v c).1 _ _ p
      exact (k a z).never q'

theorem Quiet.bind {f : α → R β} {A : View → Case → α → Prop} {B : View → Case → β → Prop} (h : Quiet x A) (k : ∀ r, Quiet (f r) fun v c b => A v c r → B v c b) : Quiet (x >>= f) B := by
  intro v c
  refine ⟨fun r d q => ?_,fun e q => ?_⟩
  · obtain ⟨a,e,p,q'⟩ := runBind.mp q
    obtain ⟨rfl,z⟩ := (h v c).1 _ _ p
    obtain ⟨rfl,w⟩ := (k a v _).1 _ _ q'
    exact ⟨rfl,w z⟩
  · rcases runError q with q | ⟨a,_,p,q'⟩
    · exact (h v c).2 _ q
    · obtain ⟨rfl,z⟩ := (h v c).1 _ _ p
      exact (k a v _).2 _ q'
theorem Quiet.weaken {A B : View → Case → α → Prop} (h : Quiet x A) (w : ∀ v c r, A v c r → B v c r) : Quiet x B :=
  fun v c => ⟨fun r d q => ((h v c).1 r d q).imp_right (w v c r),(h v c).2⟩
theorem Quiet.pure {r : α} {A : View → Case → α → Prop} (a : ∀ v c, A v c r) : Quiet (pure r) A :=
  fun v c => ⟨fun _ _ q => by cases q; exact ⟨rfl,a v c⟩,fun _ q => by cases q⟩
theorem Quiet.wrong {p m} {A : View → Case → α → Prop} : Quiet (Reread.wrong p m : R α) A :=
  fun _ _ => ⟨fun _ _ q => (by cases q),fun _ q => by cases q; exact ⟨_,rfl⟩⟩
theorem Quiet.stop {m} {A : View → Case → α → Prop} : Quiet (throw (.wrong m) : R α) A :=
  fun _ _ => ⟨fun _ _ q => (by cases q),fun _ q => by cases q; exact ⟨_,rfl⟩⟩
theorem Quiet.deep {A : View → Case → α → Prop} : Quiet (tooDeep : R α) A := .stop
theorem Quiet.read : Quiet (read : R View) fun v _ r => r = v :=
  fun _ _ => ⟨fun _ _ q => by cases q; exact ⟨rfl,rfl⟩,fun _ q => by cases q⟩
theorem Quiet.get : Quiet (get : R Case) fun _ c r => r = c :=
  fun _ _ => ⟨fun _ _ q => by cases q; exact ⟨rfl,rfl⟩,fun _ q => by cases q⟩
theorem Quiet.ofE (y : E α) : Quiet (ofE y) fun _ _ r => y = .ok r := by
  intro v c
  cases y with
  | ok a => exact ⟨fun _ _ q => by cases q; exact ⟨rfl,rfl⟩,fun _ q => by cases q⟩
  | error => exact ⟨fun _ _ q => (by cases q),fun _ q => by cases q; exact ⟨_,rfl⟩⟩
theorem Quiet.settle (t : Expr) : Quiet (settle t) fun v c u => settleIn v.w.defs c.facts t = .ok u := by
  unfold Reread.settle
  refine Quiet.read.bind fun v => Quiet.get.bind fun c => (Quiet.ofE _).weaken ?_
  rintro v c r h rfl rfl; exact h

/-- Settling a term of the case. -/
theorem Says.settle {t : Expr} {f : Expr → R β} {A : (String → Prop) → β → Prop} {B : SigMap → β → Prop} (m : Made L v c) (k : In L 0 t)
    (h : ∀ u, In L 0 u → (∀ θ, Good L θ s v c → Agree θ t u) → Says s P L v c (f u) A B) : Says s P L v c (Reread.settle t >>= f) A B :=
  (Quiet.settle t).then_ fun u q => h u (settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts q k)
    fun _ g => settleSame g.right.names.closed g.right.defs g.facts q

/-- Run a reader in a saved view, then restore the caller's variables. -/
theorem Says.withView (update : View → View) (m : Made L v c) (world : (update v).w = v.w) (bodies : (update v).bodies = v.bodies)
    (kv : ∀ x ∈ (update v).vars, In L 0 x.2.1 ∧ In L 0 x.2.2)
    (jv : ∀ θ, Good L θ s v c → P θ → ∀ x ∈ (update v).vars, El s.fams (θ.act x.2.1) (θ.act x.2.2))
    (h : Made L (update v) c → Says s (fun θ => P θ ∧ Good L θ s v c) L (update v) c x A B) :
    Says s P L v c (withReader update x) A B := by
  have h := h (m.view world bodies kv)
  have good : ∀ θ, Good L θ s v c → P θ → Good L θ s (update v) c :=
    fun θ g p => g.view world bodies (jv θ g p)
  refine ⟨fun r d q => ?_,fun t a q => ?_,fun q => fun θ g p => h.never q θ (good θ g p) ⟨p,g⟩⟩
  · obtain ⟨L',g,m',a,w⟩ := h.ok r d q
    refine ⟨L',g,m'.view (v' := v) world.symm bodies.symm fun x i => ⟨(m.vars x i).1.mono g.sub,(m.vars x i).2.mono g.sub⟩,a,fun θ y p => ?_⟩
    obtain ⟨θ',e,g',b⟩ := w θ (good θ y p) ⟨p,y⟩
    exact ⟨θ',e,g'.view (v' := v) world.symm bodies.symm fun x i => by rw [e.act (m.vars x i).1,e.act (m.vars x i).2]; exact y.vars x i,b⟩
  · obtain ⟨L',d,g,m',a,b,w⟩ := h.opened t a q
    refine ⟨L',d,g,m'.view (v' := v) world.symm bodies.symm (fun x i => ⟨(m.vars x i).1.mono g.sub,(m.vars x i).2.mono g.sub⟩),a,b,fun θ y p => ?_⟩
    obtain ⟨η,e,g',j⟩ := w θ (good θ y p) ⟨p,y⟩
    exact ⟨η,e,g'.view (v' := v) world.symm bodies.symm fun x i => by rw [e.act (m.vars x i).1,e.act (m.vars x i).2]; exact y.vars x i,j⟩

/-- Reading with more names in scope. -/
theorem Says.within {vars : List (String × Expr × Expr)} (m : Made L v c) (kv : ∀ x ∈ vars, In L 0 x.2.1 ∧ In L 0 x.2.2)
    (jv : ∀ θ, Good L θ s v c → P θ → ∀ x ∈ vars, El s.fams (θ.act x.2.1) (θ.act x.2.2))
    (h : Made L {v with vars := vars ++ v.vars} c → Says s (fun θ => P θ ∧ Good L θ s v c) L {v with vars := vars ++ v.vars} c x A B) : Says s P L v c (within vars x) A B := by
  exact Says.withView (fun v => {v with vars := vars ++ v.vars}) m rfl rfl
    (fun x i => (List.mem_append.mp i).elim (kv x) (m.vars x))
    (fun θ g p x i => (List.mem_append.mp i).elim (jv θ g p x) (g.vars x)) h

#print axioms Says.withView

theorem Says.openUp {t a : Expr} (m : Made L v c) (kt : In L 0 t) (ka : In L 0 a)
    (j : ∀ θ, Good L θ s v c → P θ → El s.fams (θ.act t) (θ.act a)) :
    Says s P L v c (openUp t a : R α) A B where
  ok _ _ q := by cases q
  opened _ _ q := by
    cases q
    exact ⟨L,c,.refl _ _,m,kt,ka,fun θ g p => ⟨θ,.refl _ _,g,j θ g p⟩⟩
  never q := by cases q


/-- What was good for the constants of `L` stays so. -/
theorem Made.back (m : Made L v c) (h : Later c d) : Made L v d := by
  refine ⟨h.fams ▸ m.known,m.plain,fun n l => Nat.lt_of_lt_of_le (m.fresh n l) h.next,h.parts ▸ m.parts,fun g i => ?_,h.facts ▸ m.facts,fun g i x l => ?_,m.vars⟩
  · rcases h.globs g i with i | ⟨n,_,lt,e⟩
    · exact ⟨fun n e => Nat.lt_of_lt_of_le ((m.below g i).1 n e) h.next,h.parts ▸ (m.below g i).2⟩
    · exact ⟨fun k e' => by cases freshInj (e.symm.trans e'); exact lt,fun k e' => (freshPart (e.symm.trans e')).elim⟩
  · rcases h.globs g i with i | ⟨n,le,_,e⟩
    · exact m.typed g i x l
    · exact (Nat.not_lt_of_le le (m.fresh n (e ▸ l))).elim
theorem Good.back {θ : SigMap} (m : Made L v c) (g : Good L θ s v c) (h : Later c d) : Good L θ s v d := by
  refine ⟨h.fams ▸ g.right,h.facts ▸ g.facts,fun x i y l => ?_,g.vars⟩
  rcases h.globs x i with i | ⟨n,le,_,e⟩
  · exact g.typed x i y l
  · exact (Nat.not_lt_of_le le (m.fresh n (e ▸ l))).elim

theorem laterMore (c : Case) (a : Expr) : Later c (c.more a) := by
  refine ⟨fun _ => .tail _,Nat.le_succ _,rfl,rfl,rfl,?_⟩
  intro g i
  cases i with
  | head => exact .inr ⟨_,Nat.le_refl _,Nat.lt_succ_self _,rfl⟩
  | tail _ i => exact .inl i

def Bound (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (a : Expr) (θ' : SigMap) : Prop :=
  ∃ θ u, P θ ∧ Good L θ s v c ∧ Shut u ∧ El s.fams u (θ.act a) ∧ θ' = SigMap.set θ (freshName c.next) u
/-- What a body says for every value of its argument. -/
def Body (s : Sig) (L : String → Prop) (c : Case) (a : Expr) (B : SigMap → Prop) (θ : SigMap) : Prop :=
  ∀ u, Shut u → El s.fams u (θ.act a) → ∃ θ', Ext (More L c) (SigMap.set θ (freshName c.next) u) θ' ∧ θ'.Closed ∧ B θ'


theorem runAttempt {x : R α} : Reread.attempt x v c = match x v c with | .ok (a,d) => .ok (some a,d) | .error (.wrong _) => .ok (none,c) | .error e => .error e := by
  unfold Reread.attempt
  rw [runCatch]
  have e : (some <$> x) v c = Except.bind (x v c) fun p => .ok (some p.1,p.2) := rfl
  rw [e]
  rcases x v c with (_ | _ | _ | _) | ⟨_,_⟩ <;> rfl
theorem Says.attempt (m : Made L v c) (h : Says s P L v c x A B) : Says s P L v c (attempt x) (fun L r => ∀ a, r = some a → A L a) fun θ r => ∀ a, r = some a → B θ a := by
  refine ⟨fun r d q => ?_,fun t a q => h.opened t a ?_,fun q => h.never ?_⟩
  all_goals rw [runAttempt] at q
  · split at q
    · rename_i a d' q'
      cases q
      obtain ⟨L',g,m',z,w⟩ := h.ok a d q'
      exact ⟨L',g,m',fun _ e => (by cases e; exact z),fun θ g p => (w θ g p).imp fun _ ⟨e,g',b⟩ => ⟨e,g',fun _ e => (by cases e; exact b)⟩⟩
    · cases q; exact ⟨L,.refl _ _,m,fun _ e => (by cases e),fun θ g _ => ⟨θ,.refl _ _,g,fun _ e => by cases e⟩⟩
    · cases q
  · split at q
    · cases q
    · cases q
    · rename_i q'; cases q; exact q'
  · split at q
    · cases q
    · cases q
    · rename_i q'; cases q; exact q'

theorem Quiet.opens (k : String) (t b : Expr) : Quiet (opens (.global k) t b) fun v c r => r = true → ∃ g ∈ c.env.globals,
    t = .global g.name ∧ g.name ≠ k ∧ g.source = .external ∧ settleIn v.w.defs c.facts g.binding.ty = .ok b := by
  unfold Reread.opens
  split
  · rename_i x
    split
    · exact .pure fun _ _ e => by cases e
    rename_i ne
    refine Quiet.get.bind fun c => ?_
    split
    · rename_i g q
      refine (Quiet.settle _).bind fun u => .pure ?_
      rintro v _ h rfl e
      have e' := List.find?_some q
      simp only [Bool.and_eq_true,beq_iff_eq] at e'
      obtain ⟨rfl,src⟩ := e'
      cases eq_of_beq e
      refine ⟨g,List.mem_of_find?_eq_some q,rfl,fun e' => ne (by simp [← e']),?_,h⟩
      split at src
      · assumption
      · cases src
    · exact .pure fun _ _ _ e => by cases e
  · exact .pure fun _ _ e => by cases e


#print axioms Says.bindRun
end Surface.Reread
