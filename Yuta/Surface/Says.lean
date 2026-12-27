import Yuta.Surface.Equality
import Yuta.Surface.Waiting

/-! What a step of the second reading says of its answer. `Says` speaks of all
values `θ` of the unknown constants that are good for the case: the answer has
only constants with a value, a value that has to be opened is a member of its
type, and `absurd` is reached for no `θ`. A step may leave functions waiting,
whose constants then have a value too, so `L` and `θ` grow. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev)

/-- The constants of the functions that wait. -/
def Waits (c : Case) (k : String) : Prop := (c.waiting.map (·.name)).contains k = true
/-- The constants with a value that no waiting function made. -/
def Still (L : String → Prop) (c : Case) (k : String) : Prop := L k ∧ ¬ Waits c k

/-- Successful readings may allocate arguments and waiting names. -/
structure Later (c d : Case) : Prop where
  suffix : c.waiting <:+ d.waiting
  old : ∀ g ∈ c.env.globals, g ∈ d.env.globals
  next : c.next ≤ d.next
  facts : d.facts = c.facts
  parts : d.parts = c.parts
  fams : d.env.families = c.env.families
  globs : ∀ g ∈ d.env.globals, g ∈ c.env.globals ∨
    (∃ n, c.next ≤ n ∧ n < d.next ∧ g.name = freshName n) ∨
     ∃ n, c.waiting.length ≤ n ∧ n < d.waiting.length ∧ g.name = waitName n
  names : ∀ {L}, Reserved L c → Reserved L d

structure Grow (L : String → Prop) (c : Case) (L' : String → Prop) (d : Case)  : Prop extends Later c d where
  sub : ∀ k, L k → L' k
  added : ∀ k, L' k → L k ∨ ∃ n, c.waiting.length ≤ n ∧ k = waitName n ∧ Waits d k

variable {s : Sig} {L L' M : String → Prop} {v : View} {c d e : Case}
theorem Later.kept (h : Later c d) (w) (i : w ∈ c.waiting) : w ∈ d.waiting := h.suffix.subset i
theorem Later.waits (h : Later c d) (k) (w : Waits c k) : Waits d k := by
  simp only [Waits,List.contains_iff_mem,List.mem_map] at *
  exact w.imp fun x p => ⟨h.kept x p.1,p.2⟩
theorem Later.refl (c) : Later c c :=
  ⟨List.suffix_refl _,fun _ i => i,Nat.le_refl _,rfl,rfl,rfl,fun _ => .inl,fun m => m⟩
theorem Later.trans (h : Later c d) (k : Later d e) : Later c e := by
  refine ⟨h.suffix.trans k.suffix,fun x i => k.old _ (h.old x i),Nat.le_trans h.next k.next,
    k.facts.trans h.facts,k.parts.trans h.parts,k.fams.trans h.fams,?_,fun m => k.names (h.names m)⟩
  intro g i
  rcases k.globs g i with old | ⟨n,l,u,r⟩ | ⟨n,l,u,r⟩
  · rcases h.globs g old with old | ⟨n,l,u,r⟩ | ⟨n,l,u,r⟩
    · exact .inl old
    · exact .inr (.inl ⟨n,l,Nat.lt_of_lt_of_le u k.next,r⟩)
    · exact .inr (.inr ⟨n,l,Nat.lt_of_lt_of_le u k.suffix.length_le,r⟩)
  · exact .inr (.inl ⟨n,Nat.le_trans h.next l,u,r⟩)
  · exact .inr (.inr ⟨n,Nat.le_trans h.suffix.length_le l,u,r⟩)
theorem Grow.refl (L c) : Grow L c L c := ⟨.refl c,fun _ h => h,fun _ => .inl⟩
theorem Grow.new (h : Grow L c L' d) (k) (l : L' k) : L k ∨ Waits d k :=
  (h.added k l).imp_right fun ⟨_,_,_,w⟩ => w
theorem Grow.trans (h : Grow L c L' d) (k : Grow L' d M e) : Grow L c M e := by
  refine ⟨h.toLater.trans k.toLater,fun x l => k.sub x (h.sub x l),fun x l => ?_⟩
  rcases k.added x l with i|⟨n,le,r,w⟩
  · exact (h.added x i).imp_right fun ⟨n,a,b,z⟩ => ⟨n,a,b,k.waits x z⟩
  · exact .inr ⟨n,Nat.le_trans h.suffix.length_le le,r,w⟩
theorem Grow.still (h : Grow L c L' d) (k) (l : Still L' d k) : Still L c k :=
  ⟨(h.new k l.1).resolve_right l.2,fun w => l.2 (h.waits k w)⟩

variable (s : Sig)
structure Says {α} (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R α)
    (A : (String → Prop) → α → Prop) (B : SigMap → α → Prop) : Prop where
  ok : ∀ r d, x v c = .ok (r,d) → ∃ L', Grow L c L' d ∧ Made L' v d ∧ A L' r ∧
    ∀ θ, Good L θ s v c → P θ → ∃ θ', Ext L θ θ' ∧ Good L' θ' s v d ∧ B θ' r
  opened : ∀ t a ws, x v c = .error (.open_ t a ws) →
    ∃ L' d, Grow L c L' d ∧ d.waiting = ws ∧ Made L' v d ∧ In L' 0 t ∧ In L' 0 a ∧
      ∀ θ, Good L θ s v c → P θ →
        ∃ η, Ext L θ η ∧ Good L' η s v d ∧ El s.fams (η.act t) (η.act a)
  never : ∀ ws, x v c = .error (.never ws) → ∀ θ, Good L θ s v c → P θ → False

variable {s} {α β : Type} {P Q : SigMap → Prop} {x : R α} {A A' : (String → Prop) → α → Prop} {B B' : SigMap → α → Prop}

theorem Says.weaken (h : Says s Q L v c x A B) (p : ∀ θ, Good L θ s v c → P θ → Q θ) (a : ∀ L' d r, Grow L c L' d → A L' r → A' L' r)
    (b : ∀ L' d θ θ' r, Good L θ s v c → P θ → Ext L θ θ' → Good L' θ' s v d → A L' r → B θ' r → B' θ' r) : Says s P L v c x A' B' where
  ok r d q := by
    obtain ⟨L',g,m,z,w⟩ := h.ok r d q
    refine ⟨L',g,m,a _ _ _ g z,fun θ y k => ?_⟩
    obtain ⟨θ',e,g',b'⟩ := w θ y (p θ y k)
    exact ⟨θ',e,g',b _ _ _ _ _ y k e g' z b'⟩
  opened t a ws q := by
    obtain ⟨L',d,g,tab,m,x,y,z⟩ := h.opened t a ws q
    exact ⟨L',d,g,tab,m,x,y,fun θ g k => z θ g (p θ g k)⟩
  never ws q θ g k := h.never ws q θ g (p θ g k)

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
  opened t a ws q := by
    rcases runError q with q | ⟨r₁,d,q₁,q⟩
    · exact h.opened t a ws q
    obtain ⟨L₁,Q,g₁,w₁,next⟩ := k _ _ q₁
    obtain ⟨L₂,e,g₂,tab,m₂,kt,ka,w₂⟩ := next.opened _ _ _ q
    refine ⟨L₂,e,g₁.trans g₂,tab,m₂,kt,ka,fun θ g p => ?_⟩
    obtain ⟨θ₁,e₁,g',b⟩ := w₁ θ g p
    obtain ⟨θ₂,e₂,g'',j⟩ := w₂ θ₁ g' b
    exact ⟨θ₂,e₁.trans e₂ g₁.sub,g'',j⟩
  never ws q := by
    rcases runError q with q | ⟨r₁,d,q₁,q⟩
    · exact h.never ws q
    obtain ⟨L₁,Q,g₁,w₁,next⟩ := k _ _ q₁
    intro θ g p
    obtain ⟨θ₁,e₁,g',b⟩ := w₁ θ g p
    exact next.never ws q θ₁ g' b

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
  opened _ _ _ q := by cases q
  never _ q := by cases q

theorem Says.stop {m} : Says s P L v c (throw (.wrong m) : R α) A B where
  ok _ _ q := by cases q
  opened _ _ _ q := by cases q
  never _ q := by cases q
theorem Says.wrong {p m} : Says s P L v c (Reread.wrong p m : R α) A B := .stop
theorem Says.deep : Says s P L v c (tooDeep : R α) A B := .stop
theorem Says.absurd (h : ∀ θ, Good L θ s v c → P θ → False) : Says s P L v c (unreachable : R α) A B where
  ok _ _ q := by rcases runUnreachable (α := α) (v := v) (c := c) with e | ⟨_,e⟩ <;> rw [e] at q <;> cases q
  opened _ _ _ q := by rcases runUnreachable (α := α) (v := v) (c := c) with e | ⟨_,e⟩ <;> rw [e] at q <;> cases q
  never _ q := by
    rcases runUnreachable (α := α) (v := v) (c := c) with e | ⟨_,e⟩ <;> rw [e] at q <;> cases q
    exact h

/-- A step that only looks. -/
def Quiet (x : R α) (A : View → Case → α → Prop) : Prop := ∀ v c, (∀ r d, x v c = .ok (r,d) → d = c ∧ A v c r) ∧ ∀ e, x v c = .error e → ∃ m, e = .wrong m
theorem Quiet.says {A₀ : View → Case → α → Prop} (h : Quiet x A₀) (m : Made L v c) (a : ∀ r, A₀ v c r → A L r)
    (b : ∀ r θ, Good L θ s v c → P θ → A₀ v c r → B θ r) : Says s P L v c x A B where
  ok r d q := by obtain ⟨rfl,z⟩ := (h v c).1 r d q; exact ⟨L,.refl _ _,m,a r z,fun θ g p => ⟨θ,.refl _ _,g,b r θ g p z⟩⟩
  opened _ _ _ q := by obtain ⟨_,e⟩ := (h v c).2 _ q; cases e
  never _ q := by obtain ⟨_,e⟩ := (h v c).2 _ q; cases e

/-- After a look nothing has changed. -/
theorem Quiet.then_ {f : α → R β} {A₀ : View → Case → α → Prop} {A : (String → Prop) → β → Prop} {B : SigMap → β → Prop} (h : Quiet x A₀)
    (k : ∀ r, A₀ v c r → Says s P L v c (f r) A B) : Says s P L v c (x >>= f) A B where
  ok r e q := by
    obtain ⟨a,d,p,q'⟩ := runBind.mp q
    obtain ⟨rfl,z⟩ := (h v c).1 _ _ p
    exact (k a z).ok r e q'
  opened t a ws q := by
    rcases runError q with q | ⟨a,d,p,q'⟩
    · obtain ⟨_,e⟩ := (h v c).2 _ q; cases e
    · obtain ⟨rfl,z⟩ := (h v c).1 _ _ p
      exact (k a z).opened _ _ _ q'
  never ws q := by
    rcases runError q with q | ⟨a,d,p,q'⟩
    · obtain ⟨_,e⟩ := (h v c).2 _ q; cases e
    · obtain ⟨rfl,z⟩ := (h v c).1 _ _ p
      exact (k a z).never _ q'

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

theorem Made.view {v' : View} (m : Made L v c) (w : v'.w = v.w) (b : v'.bodies = v.bodies) (h : ∀ x ∈ v'.vars, In L 0 x.2.1 ∧ In L 0 x.2.2) : Made L v' c := by
  obtain ⟨⟨a,b',c,d,e,f,g,h',i⟩,k,l,m,n,o,p,_,res,sc⟩ := m
  refine ⟨⟨b ▸ a,w ▸ b',c,?_,w ▸ e,f,w ▸ g,w ▸ h',w ▸ i⟩,k,l,m,n,o,p,h,res,sc.view w b⟩
  unfold Sorted at *; rw [w]; exact d
theorem Good.view {v' : View} {θ : SigMap} (g : Good L θ s v c) (w : v'.w = v.w) (b : v'.bodies = v.bodies) (h : ∀ x ∈ v'.vars, El s.fams (θ.act x.2.1) (θ.act x.2.2)) : Good L θ s v' c := by
  obtain ⟨⟨a,b',c,d,e⟩,f,h',_,captured⟩ := g
  refine ⟨⟨b ▸ a,w ▸ b',fun k y f l => ?_,w ▸ d,w ▸ e⟩,f,h',h,captured⟩
  obtain ⟨g,S⟩ := c k y f l
  exact ⟨g,S.found,S.front,fun o => S.size (by unfold Hidden at *; rwa [w] at o),fun o => S.rows (by unfold Hidden at *; rwa [w] at o),S.indices⟩

/-- Run a reader in a saved view, then restore the caller's variables. -/
theorem Says.withView (update : View → View) (m : Made L v c) (world : (update v).w = v.w) (bodies : (update v).bodies = v.bodies)
    (kv : ∀ x ∈ (update v).vars, In L 0 x.2.1 ∧ In L 0 x.2.2)
    (jv : ∀ θ, Good L θ s v c → P θ → ∀ x ∈ (update v).vars, El s.fams (θ.act x.2.1) (θ.act x.2.2))
    (h : Made L (update v) c → Says s (fun θ => P θ ∧ Good L θ s v c) L (update v) c x A B) :
    Says s P L v c (withReader update x) A B := by
  have h := h (m.view world bodies kv)
  have good : ∀ θ, Good L θ s v c → P θ → Good L θ s (update v) c :=
    fun θ g p => g.view world bodies (jv θ g p)
  refine ⟨fun r d q => ?_,fun t a ws q => ?_,fun ws q => fun θ g p => h.never ws q θ (good θ g p) ⟨p,g⟩⟩
  · obtain ⟨L',g,m',a,w⟩ := h.ok r d q
    refine ⟨L',g,m'.view (v' := v) world.symm bodies.symm fun x i => ⟨(m.vars x i).1.mono g.sub,(m.vars x i).2.mono g.sub⟩,a,fun θ y p => ?_⟩
    obtain ⟨θ',e,g',b⟩ := w θ (good θ y p) ⟨p,y⟩
    exact ⟨θ',e,g'.view (v' := v) world.symm bodies.symm fun x i => by rw [e.act (m.vars x i).1,e.act (m.vars x i).2]; exact y.vars x i,b⟩
  · obtain ⟨L',d,g,tab,m',a,b,w⟩ := h.opened t a ws q
    refine ⟨L',d,g,tab,m'.view (v' := v) world.symm bodies.symm (fun x i => ⟨(m.vars x i).1.mono g.sub,(m.vars x i).2.mono g.sub⟩),a,b,fun θ y p => ?_⟩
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

theorem runWaits {t : Expr} {b : Bool} (h : waits t v c = .ok (b,d)) : d = c ∧ b = UK3.mentions (fun k => (c.waiting.map (·.name)).contains k) t := by
  unfold waits at h; cases h; exact ⟨rfl,rfl⟩
theorem inStill {t : Expr} {n} (k : In L n t) (h : UK3.mentions (fun k => (c.waiting.map (·.name)).contains k) t = false) : In (Still L c) n t :=
  (k.without h).mono fun k l => ⟨l.1,by unfold Waits; rw [l.2]; simp⟩

theorem Quiet.waits (t : Expr) : Quiet (waits t) fun _ c b => b = UK3.mentions (fun k => (c.waiting.map (·.name)).contains k) t :=
  fun _ _ => ⟨fun _ _ q => runWaits q,fun _ q => by cases q⟩

theorem Says.opens {t a : Expr} (m : Made L v c) (kt : In L 0 t) (ka : In L 0 a)
    (j : ∀ θ, Good L θ s v c → P θ → El s.fams (θ.act t) (θ.act a)) :
    Says s P L v c (get >>= fun c => throw (.open_ t a c.waiting) : R α) A B where
  ok _ _ q := by cases q
  opened _ _ _ q := by
    cases q
    exact ⟨L,c,.refl _ _,rfl,m,kt,ka,fun θ g p => ⟨θ,.refl _ _,g,j θ g p⟩⟩
  never _ q := by cases q
theorem Says.openUp {t a : Expr} (m : Made L v c) (kt : In L 0 t) (ka : In L 0 a)
    (j : ∀ θ, Good L θ s v c → P θ → El s.fams (θ.act t) (θ.act a)) :
    Says s P L v c (openUp t a : R α) A B := by
  unfold Reread.openUp
  refine (Quiet.waits a).then_ fun b _ => ?_
  cases b
  · exact .opens m kt ka j
  · exact .stop

/-! ### Binders -/

/-- What was good for the constants of `L` stays so. -/
theorem Made.back (m : Made L v c) (h : Later c d) (same : d.waiting = c.waiting) : Made L v d := by
  refine ⟨h.fams ▸ m.known,m.plain,fun n l => Nat.lt_of_lt_of_le (m.fresh n l) h.next,h.parts ▸ m.parts,fun g i => ?_,h.facts ▸ m.facts,fun g i x l => ?_,m.vars,h.names m.reserved,same.symm ▸ m.scope⟩
  · rcases h.globs g i with i | ⟨n,_,lt,e⟩ | ⟨n,_,_,e⟩
    · exact ⟨fun n e => Nat.lt_of_lt_of_le ((m.below g i).1 n e) h.next,h.parts ▸ (m.below g i).2⟩
    · exact ⟨fun k e' => by cases freshInj (e.symm.trans e'); exact lt,fun k e' => (freshPart (e.symm.trans e')).elim⟩
    · exact ⟨fun _ eq => (waitFresh (e.symm.trans eq)).elim,fun _ eq => (waitPart (e.symm.trans eq)).elim⟩
  · rcases h.globs g i with i | ⟨n,le,_,e⟩ | ⟨n,le,_,e⟩
    · exact m.typed g i x l
    · exact (Nat.not_lt_of_le le (m.fresh n (e ▸ l))).elim
    · exact (Nat.not_lt_of_le le (m.reserved.live n (e ▸ l))).elim
theorem Good.back {θ : SigMap} (m : Made L v c) (g : Good L θ s v c) (h : Later c d) (same : d.waiting = c.waiting) : Good L θ s v d := by
  refine ⟨h.fams ▸ g.right,h.facts ▸ g.facts,fun x i y l => ?_,g.vars,same.symm ▸ g.captured⟩
  rcases h.globs x i with i | ⟨n,le,_,e⟩ | ⟨n,le,_,e⟩
  · exact g.typed x i y l
  · exact (Nat.not_lt_of_le le (m.fresh n (e ▸ l))).elim
  · exact (Nat.not_lt_of_le le (m.reserved.live n (e ▸ l))).elim

/-- With a value for the next constant. -/
abbrev More (L : String → Prop) (c : Case) (k : String) : Prop := L k ∨ k = freshName c.next
/-- The case with one more constant. -/
def Case.more (c : Case) (a : Expr) : Case :=
  {c with next := c.next+1, env := {c.env with globals := ⟨freshName c.next,⟨reuse,a⟩,.external⟩ :: c.env.globals}}
theorem runFresh (a : Expr) : fresh a v c = .ok (.global (freshName c.next),c.more a) := rfl

theorem laterMore (c : Case) (a : Expr) : Later c (c.more a) :=
  by
    refine ⟨List.suffix_refl _,fun _ => .tail _,Nat.le_succ _,rfl,rfl,rfl,?_,?_⟩
    · intro g i
      cases i with
      | head => exact .inr (.inl ⟨_,Nat.le_refl _,Nat.lt_succ_self _,rfl⟩)
      | tail _ i => exact .inl i
    · intro L h
      refine ⟨h.live,?_,fun f i => ⟨(h.table _ i).1,.tail _ (h.table _ i).2⟩⟩
      intro g i n e
      cases i with
      | head => exact (waitFresh e.symm).elim
      | tail _ i => exact h.entries _ i n e
theorem notFresh (m : Made L v c) : ¬ L (freshName c.next) := fun h => Nat.lt_irrefl _ (m.fresh _ h)
theorem extSet (m : Made L v c) (θ : SigMap) (u : Expr) : Ext L θ (SigMap.set θ (freshName c.next) u) :=
  ⟨rfl,fun _ o => setThere fun e => notFresh m (e ▸ o)⟩

theorem Made.more {a : Expr} (m : Made L v c) (k : In L 0 a) : Made (More L c) v (c.more a) := by
  have sub : ∀ k, L k → More L c k := fun _ => .inl
  have b := m.back (laterMore c a) rfl
  refine ⟨b.known,fun k p => .inl (m.plain k p),fun n h => ?_,fun n h => ?_,b.below,fun f i => ⟨(m.facts f i).1.mono sub,(m.facts f i).2.mono sub⟩,fun g i x l => ?_,
    fun x i => ⟨(m.vars x i).1.mono sub,(m.vars x i).2.mono sub⟩,
    ⟨fun n p => p.elim (m.reserved.live n) (fun e => (waitFresh e).elim),b.reserved.entries,b.reserved.table⟩,m.scope.mono sub⟩
  · rcases h with h | h
    · exact Nat.lt_succ_of_lt (m.fresh n h)
    · cases freshInj h; exact Nat.lt_succ_self _
  · exact h.elim (m.parts n) fun e => (freshPart e.symm).elim
  · cases i with
    | head => exact k.mono sub
    | tail _ i =>
      rcases l with l | l
      · exact (m.typed g i x l).mono sub
      · exact (Nat.lt_irrefl _ ((m.below g i).1 _ l)).elim
theorem Good.more {a u : Expr} {θ : SigMap} (m : Made L v c) (g : Good L θ s v c) (k : In L 0 a) (j : El s.fams u (θ.act a)) (sh : Shut u) :
    Good (More L c) (SigMap.set θ (freshName c.next) u) s v (c.more a) := by
  have ext := extSet m θ u
  refine ⟨g.right.ext m.known m.plain ext (setClosed g.right.names.closed sh),fun f i => (ext.agree (m.facts f i).1 (m.facts f i).2).mpr (g.facts f i),fun x i y l => ?_,
    fun x i => by rw [ext.act (m.vars x i).1,ext.act (m.vars x i).2]; exact g.vars x i,g.captured.ext m.scope ext⟩
  cases i with
  | head => rw [ext.act k,setHere]; exact j
  | tail _ i =>
    rcases l with l | l
    · rw [ext.act (m.typed x i y l),ext.glob _ l]; exact g.typed x i y l
    · exact (Nat.lt_irrefl _ ((m.below x i).1 _ l)).elim

/-- The values that the constant of a binder can have. -/
def Bound (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (a : Expr) (θ' : SigMap) : Prop :=
  ∃ θ u, P θ ∧ Good L θ s v c ∧ Shut u ∧ El s.fams u (θ.act a) ∧ θ' = SigMap.set θ (freshName c.next) u
/-- What a body says for every value of its argument. -/
def Body (s : Sig) (L : String → Prop) (c : Case) (a : Expr) (B : SigMap → Prop) (θ : SigMap) : Prop :=
  ∀ u, Shut u → El s.fams u (θ.act a) → ∃ θ', Ext (More L c) (SigMap.set θ (freshName c.next) u) θ' ∧ θ'.Closed ∧ B θ'

/-- `t` as the body of the binder of a constant. -/
theorem Quiet.bindIn (n : Nat) (t : Expr) : Quiet (bindIn (.global (freshName n)) t) fun _ c t' =>
    UK3.mentions (fun k => (c.waiting.map (·.name)).contains k) t = false ∧ t' = replace (.global (freshName n)) (.var 0) 0 (lift 1 t) := by
  unfold Reread.bindIn
  refine (Quiet.waits t).bind fun b => ?_
  cases b with
  | true => exact .stop
  | false => exact .pure fun _ _ e => ⟨e.symm,by rw [← runShift,runGlobal]⟩

theorem boundTerm {t : Expr} (hL : ∀ k, L' k → More L c k ∨ Waits d k) (k : In L' 0 t)
    (w : UK3.mentions (fun k => (d.waiting.map (·.name)).contains k) t = false) :
    In (More L c) 0 t ∧ In L 1 (replace (.global (freshName c.next)) (.var 0) 0 (lift 1 t)) ∧
      ∀ θ θ' u, θ.Closed → Shut u → Ext (More L c) (SigMap.set θ (freshName c.next) u) θ' →
        UK2.subst [u] (θ.act (replace (.global (freshName c.next)) (.var 0) 0 (lift 1 t))) = θ'.act t := by
  have k' : In (More L c) 0 t := (inStill k w).mono fun x l => (hL x l.1).resolve_right l.2
  have e : lift 1 t = t := by
    rw [← runShift]
    have := In.acted (L := More L c) (θ := ({} : UK3.SigMap)) (fun _ _ => runGlobal ..) (fun i => .var (i+1)) k'
    rwa [UK3.SigMap.actId] at this
  rw [e]
  refine ⟨k',boundIn k',fun θ θ' u cl sh x => ?_⟩
  rw [← runPlug,x.act k']
  exact boundAct cl sh k'

theorem runCatch {x : R α} {h : Stop → R α} : (tryCatch x h) v c = match x v c with | .ok r => .ok r | .error e => h e v c := by
  change (tryCatch (x v c) fun e => h e v c : Except Stop (α × Case)) = _
  cases x v c <;> rfl

theorem runAttempt {x : R α} : Reread.attempt x v c = match x v c with | .ok (a,d) => .ok (some a,d) | .error (.wrong _) => .ok (none,c) | .error e => .error e := by
  unfold Reread.attempt
  rw [runCatch]
  have e : (some <$> x) v c = Except.bind (x v c) fun p => .ok (some p.1,p.2) := rfl
  rw [e]
  rcases x v c with (_ | _ | _ | _) | ⟨_,_⟩ <;> rfl
theorem Says.attempt (m : Made L v c) (h : Says s P L v c x A B) : Says s P L v c (attempt x) (fun L r => ∀ a, r = some a → A L a) fun θ r => ∀ a, r = some a → B θ a := by
  refine ⟨fun r d q => ?_,fun t a ws q => h.opened t a ws ?_,fun ws q => h.never ws ?_⟩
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


/-- The only extra entries retained at the point of a split are waiting
    functions. Temporary arguments allocated by the reading have gone away. -/
theorem Grow.restore (g : Grow L c M d) (m : Made L v c) (md : Made M v d) :
    Made M v (c.keep d.waiting) ∧
    ∀ θ, Good M θ s v d → Good M θ s v (c.keep d.waiting) := by
  have sub : ∀ x ∈ (c.keep d.waiting).env.globals, x ∈ d.env.globals := by
    intro x i
    rcases List.mem_append.mp i with i|i
    · obtain ⟨f,a,rfl⟩ := List.mem_map.mp i
      exact (md.reserved.table f (List.mem_of_mem_take a)).2
    · exact g.old x i
  have names : Reserved M (c.keep d.waiting) := by
    refine ⟨md.reserved.live,fun x i => md.reserved.entries x (sub x i),?_⟩
    intro f i
    refine ⟨(md.reserved.table _ i).1,?_⟩
    obtain ⟨new,eq⟩ := g.suffix
    change f ∈ d.waiting at i
    change _ ∈ List.map _ (d.waiting.take (d.waiting.length - c.waiting.length)) ++ c.env.globals
    rw [← eq] at i ⊢
    simp only [List.length_append,Nat.add_sub_cancel,List.take_left]
    rcases List.mem_append.mp i with j|j
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨f,j,rfl⟩)
    · exact List.mem_append_right _ (m.reserved.table _ j).2
  constructor
  · refine ⟨m.known,md.plain,?_,?_,?_,g.facts ▸ md.facts,
      fun x i => md.typed _ (sub x i),md.vars,names,md.scope⟩
    · intro n l
      exact (g.added _ l).elim (m.fresh n) fun ⟨_,_,e,_⟩ => (waitFresh e.symm).elim
    · intro n l
      exact (g.added _ l).elim (m.parts n) fun ⟨_,_,e,_⟩ => (waitPart e.symm).elim
    · intro x i
      rcases List.mem_append.mp i with i|i
      · obtain ⟨f,a,rfl⟩ := List.mem_map.mp i
        obtain ⟨n,e⟩ := (md.reserved.table f (List.mem_of_mem_take a)).1
        exact ⟨fun _ h => (waitFresh (e.symm.trans h)).elim,fun _ h => (waitPart (e.symm.trans h)).elim⟩
      · exact m.below _ i
  · intro θ q
    exact ⟨g.fams ▸ q.right,g.facts ▸ q.facts,fun x i => q.typed _ (sub x i),q.vars,q.captured⟩

/-- The opening clause for arbitrary compositions of reading steps. -/
theorem Says.interpretsOpen {θ : SigMap} {x : R Unit} {A : (String → Prop) → Unit → Prop} {B : SigMap → Unit → Prop} {T : List Waiting → Prop}
    (read : ∀ {L' c}, T c.waiting → (∀ k, L k → L' k) → Made L' v c →
      Says s (Ext L θ) L' v c x A B)
    (stable : ∀ {c d}, T c.waiting → Later c d → T d.waiting) :
    InterpretsOpen s x v L θ T := by
  intro L' η c t a ws tab sub ext m good q
  obtain ⟨M,d,g,rfl,md,kt,ka,j⟩ := (read tab sub m).opened _ _ _ q
  obtain ⟨η',e,gd,i⟩ := j η good ext
  obtain ⟨mk,keep⟩ := g.restore (s := s) m md
  exact ⟨M,η',stable tab g.toLater,g.sub,e,mk,keep _ gd,kt,ka,i⟩

/-- Even when a binder has created more functions, an open request
    crossing it cannot mention a discarded slot. -/
theorem opensOuter {a t b : Expr} (m : Made L v c)
    (h : opens (.global (freshName c.next)) t b v (c.more a) = .ok (true,d)) :
    ∃ g ∈ c.env.globals, t = .global g.name ∧ g.source = .external ∧
      settleIn v.w.defs c.facts g.binding.ty = .ok b ∧
      ∀ n, c.waiting.length ≤ n → g.name ≠ waitName n := by
  obtain ⟨g,i,rfl,ne,src,q⟩ := ((Quiet.opens _ t b v _).1 _ _ h).2 rfl
  cases i with
  | head => exact (ne rfl).elim
  | tail _ i => exact ⟨g,i,rfl,src,q,fun n le eq => Nat.not_lt_of_le le (m.reserved.entries g i n eq)⟩

theorem opensOut {a t b : Expr} (m : Made L v c) (gr : Grow (More L c) (c.more a) M e)
    (kt : In M 0 t) (h : opens (.global (freshName c.next)) t b v (c.more a) = .ok (true,d)) :
    In L 0 t ∧ In L 0 b ∧ ∀ θ, Good L θ s v c → El s.fams (θ.act t) (θ.act b) := by
  obtain ⟨g,i,rfl,src,q,old⟩ := opensOuter m h
  have l : L g.name := by
    rcases gr.added g.name kt with (l|eq)|⟨n,le,eq,_⟩
    · exact l
    · exact (Nat.lt_irrefl _ ((m.below _ i).1 _ eq)).elim
    · exact (old n le eq).elim
  have kb := settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts q (m.typed g i src l)
  refine ⟨l,kb,fun θ good => ?_⟩
  rw [SigMap.act]
  exact (good.typed g i src l).conv (settleSame good.right.names.closed good.right.defs good.facts q)

#print axioms Grow.restore
#print axioms Says.interpretsOpen
#print axioms opensOuter
#print axioms opensOut


/-- A binder either returns a checked result in its original state, requests
    an outer value, or fails without passing on any private assumptions. -/
structure Leaves {α β} (k : String) (v : View) (c : Case) (x : R α) (y : R β)
    (accept : β → Prop) : Prop where
  ok : ∀ r d, y v c = .ok (r,d) → d = c ∧ accept r
  opened : ∀ t a ws, y v c = .error (.open_ t a ws) →
    ws = c.waiting ∧ (∃ us, x v c = .error (.open_ t a us)) ∧
      opens (.global k) t a v c = .ok (true,c)
  never : ∀ ws, y v c ≠ .error (.never ws)

def Clear (d : Case) (b : Expr) := UK3.mentions (d.waiting.map (·.name)).contains b = false

theorem belowLeaves (k : String) (v : View) (c : Case) (x : R Expr) :
    Leaves k v c x (below (.global k) x) (fun r => ∃ e, x v c = .ok (r,e) ∧ Clear e r) := by
  unfold below
  refine ⟨fun r d h => ?_,fun t a ws h => ?_,fun ws h => ?_⟩
  all_goals
    rw [runCatch] at h
    unfold leaveBinder at h
    generalize q : (do
      let t ← x
      if ← waits t then throw (.wrong "a match inside fn(...) cannot be compared in a type; give this function a name")
      return t : R Expr) v c = out at h
    rcases out with (_|⟨u,b,us⟩|_|_)|⟨z,e⟩ <;> try cases h
  all_goals
    first
    | obtain ⟨t,d,p,q⟩ := runBind.mp q
      obtain ⟨w,_,p',q⟩ := runBind.mp q
      obtain ⟨rfl,eq⟩ := runWaits p'
      cases w <;> cases q
      exact ⟨rfl,_,p,eq.symm⟩
    | change Except.bind (opens (.global k) u b v c) _ = _ at h
      cases op : opens (.global k) u b v c with
      | error e =>
        rw [op] at h
        obtain ⟨_,rfl⟩ := (Quiet.opens k u b v c).2 _ op
        cases h
      | ok p =>
        obtain ⟨yes,d⟩ := p
        obtain rfl := ((Quiet.opens k u b v c).1 _ _ op).1
        rw [op] at h
        cases yes <;> cases h
        all_goals refine ⟨rfl,⟨us,?_⟩,op⟩
        all_goals rcases runError q with q|⟨_,_,_,q⟩
        all_goals try exact q
        all_goals rcases runError q with q|⟨w,_,_,q⟩
        all_goals first | cases q | (cases w <;> cases q)

theorem outsideLeaves (k : String) (v : View) (c : Case) (x : R (Expr × Expr)) :
    Leaves k v c x (outside (.global k) x)
      (fun r => ∀ b, r = some b → ∃ a e, x v c = .ok ((b,a),e) ∧ Clear e b) := by
  unfold outside
  refine ⟨fun r d h => ?_,fun t a ws h => ?_,fun ws h => ?_⟩
  all_goals
    rw [runCatch] at h
    unfold leaveBinder at h
    generalize q : (do
      let (b,_) ← x
      let w ← waits b
      pure (if w then none else some b) : R (Option Expr)) v c = out at h
    rcases out with (_|⟨u,b,us⟩|_|_)|⟨z,e⟩ <;> try cases h
  all_goals
    first
    | (refine ⟨rfl,?_⟩; intro _ eq; contradiction)
    | obtain ⟨⟨t,a⟩,d,p,q⟩ := runBind.mp q
      obtain ⟨w,_,p',q⟩ := runBind.mp q
      obtain ⟨rfl,eq⟩ := runWaits p'
      cases w <;> cases q
      · refine ⟨rfl,fun b e => ?_⟩
        cases e; exact ⟨_,_,p,eq.symm⟩
      · exact ⟨rfl,fun _ e => by cases e⟩
    | change Except.bind (opens (.global k) u b v c) _ = _ at h
      cases op : opens (.global k) u b v c with
      | error e =>
        rw [op] at h
        obtain ⟨_,rfl⟩ := (Quiet.opens k u b v c).2 _ op
        cases h
      | ok p =>
        obtain ⟨yes,d⟩ := p
        obtain rfl := ((Quiet.opens k u b v c).1 _ _ op).1
        rw [op] at h
        cases yes <;> cases h
        all_goals first
        | (refine ⟨rfl,?_⟩; intro _ eq; contradiction)
        | refine ⟨rfl,⟨us,?_⟩,op⟩
          rcases runError q with q|⟨_,_,_,q⟩
          · exact q
          · rcases runError q with q|⟨_,_,_,q⟩ <;> cases q


/-- Common rule for leaving a binder. Both kinds of binder run their
    continuation in the state with just the bound variable allocated. -/
theorem Says.under {γ : Type} {a : Expr} {x : R α} {y : Expr → R β} {accept : β → Prop}
    {f : Expr → β → R γ} {A' : (String → Prop) → γ → Prop} {B' : SigMap → γ → Prop}
    (m : Made L v c) (h : Says s (Bound s P L v c a) (More L c) v (c.more a) x A B)
    (leaves : Leaves (freshName c.next) v (c.more a) x (y (.global (freshName c.next))) accept)
    (next : ∀ r, accept r → Says s (fun θ => P θ ∧ Good L θ s v c) L v (c.more a)
      (f (.global (freshName c.next)) r) A' B') :
    Says s P L v c (fresh a >>= fun k => y k >>= f k) A' B' := by
  have lt := laterMore c a
  have gr : Grow L c L (c.more a) := ⟨lt,fun _ p => p,fun _ => .inl⟩
  refine ⟨fun r e q => ?_,fun t b ws q => ?_,fun ws q => ?_⟩
  all_goals
    have q : (y (.global (freshName c.next)) >>= f (.global (freshName c.next))) v (c.more a) = _ := q
  · obtain ⟨r₀,d,p,q⟩ := runBind.mp q
    obtain ⟨rfl,yes⟩ := leaves.ok _ _ p
    obtain ⟨M,g,md,ar,b⟩ := (next r₀ yes).ok _ _ q
    exact ⟨M,gr.trans g,md,ar,fun θ good p => b θ (good.back m lt rfl) ⟨p,good⟩⟩
  · rcases runError q with q|⟨r₀,d,p,q⟩
    · obtain ⟨rfl,⟨_,q⟩,op⟩ := leaves.opened _ _ _ q
      obtain ⟨_,_,g,_,_,kt,_⟩ := h.opened _ _ _ q
      obtain ⟨kt,kb,j⟩ := opensOut (s := s) m g kt op
      exact ⟨L,c,.refl _ _,rfl,m,kt,kb,fun θ good _ => ⟨θ,.refl _ _,good,j _ good⟩⟩
    · obtain ⟨rfl,yes⟩ := leaves.ok _ _ p
      obtain ⟨M,e,g,tab,md,kt,kb,j⟩ := (next r₀ yes).opened _ _ _ q
      exact ⟨M,e,gr.trans g,tab,md,kt,kb,fun θ good p => j θ (good.back m lt rfl) ⟨p,good⟩⟩
  · rcases runError q with q|⟨r₀,d,p,q⟩
    · exact (leaves.never _ q).elim
    obtain ⟨rfl,yes⟩ := leaves.ok _ _ p
    exact fun θ good p => (next r₀ yes).never _ q θ (good.back m lt rfl) ⟨p,good⟩

theorem Says.bodyOf {a : Expr} {r : α} (m : Made L v c) (ka : In L 0 a)
    (h : Says s (Bound s P L v c a) (More L c) v (c.more a) x A B)
    (q : x v (c.more a) = .ok (r,d)) :
    ∃ M, (∀ k, M k → More L c k ∨ Waits d k) ∧ A M r ∧
      ∀ θ, P θ → Good L θ s v c → Body s L c a (B · r) θ := by
  obtain ⟨M,gr,_,ar,j⟩ := h.ok _ _ q
  refine ⟨M,gr.new,ar,fun θ p g u sh el => ?_⟩
  obtain ⟨η,ext,gd,b⟩ := j _ (g.more m ka el sh) ⟨θ,u,p,g,sh,el,rfl⟩
  exact ⟨η,ext,gd.right.names.closed,b⟩

theorem Says.below {a : Expr} {body : Expr → R Expr} {f : Expr → Expr → R β}
    {A : (String → Prop) → Expr → Prop} {B : SigMap → Expr → Prop}
    {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
    (m : Made L v c) (ka : In L 0 a)
    (h : Made (More L c) v (c.more a) → Says s (Bound s P L v c a) (More L c) v (c.more a) (body (.global (freshName c.next))) A B)
    (hf : ∀ r L' d, Made L v (c.more a) → (∀ k, L' k → More L c k ∨ Waits d k) → A L' r → Clear d r →
      Says s (fun θ => P θ ∧ Good L θ s v c ∧ Body s L c a (B · r) θ) L v (c.more a) (f (.global (freshName c.next)) r) A' B') :
    Says s P L v c (fresh a >>= fun k => Reread.below k (body k) >>= f k) A' B' := by
  have h := h (m.more ka)
  refine Says.under m h (belowLeaves _ _ _ _) ?_
  rintro r ⟨d,q,w⟩
  obtain ⟨M,sub,ar,b⟩ := Says.bodyOf m ka h q
  exact (hf r M d (m.back (laterMore c a) rfl) sub ar w).weaken
    (fun θ _ p => ⟨p.1,p.2,b θ p.1 p.2⟩) (fun _ _ _ _ x => x) (fun _ _ _ _ _ _ _ _ _ _ x => x)

theorem Says.outside {a : Expr} {body : Expr → R (Expr × Expr)} {f : Expr → Option Expr → R β}
    {A : (String → Prop) → Expr × Expr → Prop} {B : SigMap → Expr × Expr → Prop}
    {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
    (m : Made L v c) (ka : In L 0 a)
    (h : Made (More L c) v (c.more a) → Says s (Bound s P L v c a) (More L c) v (c.more a) (body (.global (freshName c.next))) A B)
    (none_ : Says s (fun θ => P θ ∧ Good L θ s v c) L v (c.more a) (f (.global (freshName c.next)) none) A' B')
    (some_ : ∀ b t L' d, Made L v (c.more a) → (∀ k, L' k → More L c k ∨ Waits d k) → A L' (b,t) → Clear d b →
      Says s (fun θ => P θ ∧ Good L θ s v c ∧ Body s L c a (B · (b,t)) θ) L v (c.more a) (f (.global (freshName c.next)) (some b)) A' B') :
    Says s P L v c (fresh a >>= fun k => Reread.outside k (body k) >>= f k) A' B' := by
  have h := h (m.more ka)
  refine Says.under m h (outsideLeaves _ _ _ _) ?_
  rintro (_|b) ok
  · exact none_
  obtain ⟨t,d,q,w⟩ := ok b rfl
  obtain ⟨M,sub,ar,j⟩ := Says.bodyOf m ka h q
  exact (some_ b t M d (m.back (laterMore c a) rfl) sub ar w).weaken
    (fun θ _ p => ⟨p.1,p.2,j θ p.1 p.2⟩) (fun _ _ _ _ x => x) (fun _ _ _ _ _ _ _ _ _ _ x => x)

#print axioms Says.openUp
#print axioms Says.below
#print axioms Says.outside


def Case.register (c : Case) (v : View) (p : Pos) (ps : List Param) (b : Syn) (a : Expr) : Case :=
  {c with
    waiting := ⟨waitName c.waiting.length,v,c.toFrame,p,ps,b,a⟩ :: c.waiting
    env := {c.env with globals := ⟨waitName c.waiting.length,⟨reuse,a⟩,.external⟩ :: c.env.globals}}

variable {p : Pos} {ps : List Param} {b : Syn} {a : Expr}

theorem laterRegister : Later c (c.register v p ps b a) := by
  refine ⟨⟨[_],rfl⟩,fun _ => .tail _,Nat.le_refl _,rfl,rfl,rfl,?_,?_⟩
  · intro x i
    cases i with
    | head => exact .inr (.inr ⟨_,Nat.le_refl _,Nat.lt_succ_self _,rfl⟩)
    | tail _ i => exact .inl i
  · intro L h
    refine ⟨fun n l => Nat.lt_succ_of_lt (h.live n l),?_,?_⟩
    · intro x i n eq
      cases i with
      | head => cases waitInj eq; exact Nat.lt_succ_self _
      | tail _ i => exact Nat.lt_succ_of_lt (h.entries _ i n eq)
    · intro f i
      cases i with
      | head => exact ⟨⟨_,rfl⟩,.head _⟩
      | tail _ i => exact ⟨(h.table _ i).1,.tail _ (h.table _ i).2⟩

theorem laterRun {r} (q : later p ps b a v c = .ok (r,d)) :
    (d = c ∧ ∃ f ∈ c.waiting, sameWaiting p ps b a f v c = .ok (true,c) ∧ r = (.global f.name,a)) ∨
    (d = c.register v p ps b a ∧ r = (.global (waitName c.waiting.length),a)) := by
  unfold later at q
  obtain ⟨_,_,readC,q⟩ := runBind.mp q
  cases readC
  obtain ⟨res,_,search,ret⟩ := runBind.mp q
  obtain ⟨rfl,found⟩ := WaitingProof.findSpec search
  cases res with
  | some f =>
    cases ret
    exact .inl ⟨rfl,f,(found f rfl).1,(found f rfl).2,rfl⟩
  | none => cases ret; exact .inr ⟨rfl,rfl⟩

abbrev WithName (L : String → Prop) (c : Case) (k : String) := L k ∨ k = waitName c.waiting.length

theorem Made.register (m : Made L v c) (k : In L 0 a) :
    Grow L c (WithName L c) (c.register v p ps b a) ∧ Made (WithName L c) v (c.register v p ps b a) := by
  have sub : ∀ x, L x → WithName L c x := fun _ => .inl
  have names := (laterRegister (v := v) (p := p) (ps := ps) (b := b) (a := a)).names m.reserved
  refine ⟨⟨laterRegister,sub,fun x l => l.imp_right fun e => ⟨_,Nat.le_refl _,e,?_⟩⟩,
    m.known,fun x h => sub x (m.plain x h),?_,?_,?_,
    fun f i => ⟨(m.facts f i).1.mono sub,(m.facts f i).2.mono sub⟩,?_,
    fun x i => ⟨(m.vars x i).1.mono sub,(m.vars x i).2.mono sub⟩,
    ⟨?_,names.entries,names.table⟩,?_⟩
  · subst x; simp [Waits,Case.register]
  · intro n l; exact l.elim (m.fresh n) fun e => (waitFresh e.symm).elim
  · intro n l; exact l.elim (m.parts n) fun e => (waitPart e.symm).elim
  · intro x i
    cases i with
    | head => exact ⟨fun _ eq => (waitFresh eq).elim,fun _ eq => (waitPart eq).elim⟩
    | tail _ i => exact m.below _ i
  · intro x i src l
    cases i with
    | head => exact k.mono sub
    | tail _ i =>
      rcases l with l|e
      · exact (m.typed _ i src l).mono sub
      · exact (Nat.lt_irrefl _ (m.reserved.entries _ i _ e)).elim
  · intro n l
    rcases l with l|e
    · exact names.live _ l
    · cases waitInj e; exact Nat.lt_succ_self _
  · intro f i
    cases i with
    | head => exact ⟨.inr rfl,rfl,rfl,k.mono sub,fun x j => ⟨(m.vars x j).1.mono sub,(m.vars x j).2.mono sub⟩⟩
    | tail _ i => exact m.scope.mono sub _ i

theorem Good.register {θ u} (m : Made L v c) (g : Good L θ s v c) (k : In L 0 a)
    (sh : Shut u) (j : El s.fams u (θ.act a)) :
    ∃ η, Ext L θ η ∧ Good (WithName L c) η s v (c.register v p ps b a) ∧
      η.glob (waitName c.waiting.length) = u ∧
      El s.fams (η.act (.global (waitName c.waiting.length))) (η.act a) := by
  let η := SigMap.set θ (waitName c.waiting.length) u
  have ext : Ext L θ η := ⟨rfl,fun x l => setThere fun e =>
    Nat.lt_irrefl _ (m.reserved.live _ (e ▸ l))⟩
  have here : η.glob (waitName c.waiting.length) = u := setHere ..
  refine ⟨η,ext,⟨g.right.ext m.known m.plain ext (setClosed g.right.names.closed sh),
    fun f i => (ext.agree (m.facts f i).1 (m.facts f i).2).mpr (g.facts f i),?_,
    fun x i => by rw [ext.act (m.vars x i).1,ext.act (m.vars x i).2]; exact g.vars x i,?_⟩,here,?_⟩
  · intro x i src l
    cases i with
    | head => rw [ext.act k,here]; exact j
    | tail _ i =>
      rcases l with l|e
      · rw [ext.act (m.typed _ i src l),ext.glob _ l]; exact g.typed _ i src l
      · exact (Nat.lt_irrefl _ (m.reserved.entries _ i _ e)).elim
  · intro f i
    cases i with
    | head =>
      intro x a
      rw [ext.act (m.vars x a).1,ext.act (m.vars x a).2]
      exact g.vars x a
    | tail _ i => exact g.captured.ext m.scope ext _ i
  · rw [SigMap.act,here,ext.act k]; exact j

#print axioms laterRegister
#print axioms laterRun
#print axioms Made.register
#print axioms Good.register

end Surface.Reread
