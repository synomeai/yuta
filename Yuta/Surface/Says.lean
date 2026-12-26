import Yuta.Surface.Equality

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

/-- What a step of the reading does to the case. -/
structure Later (c d : Case) : Prop where
  kept : ∀ w ∈ c.waiting, w ∈ d.waiting
  next : c.next ≤ d.next
  facts : d.facts = c.facts
  parts : d.parts = c.parts
  fams : d.env.families = c.env.families
  globs : ∀ g ∈ d.env.globals, g ∈ c.env.globals ∨ ∃ n, c.next ≤ n ∧ n < d.next ∧ g.name = freshName n
structure Grow (L : String → Prop) (c : Case) (L' : String → Prop) (d : Case) : Prop extends Later c d where
  sub : ∀ k, L k → L' k
  new : ∀ k, L' k → L k ∨ Waits d k

variable {s : Sig} {L L' M : String → Prop} {v : View} {c d e : Case}
theorem Later.waits (h : Later c d) (k) (w : Waits c k) : Waits d k := by
  simp only [Waits,List.contains_iff_mem,List.mem_map] at *
  exact w.imp fun x p => ⟨h.kept x p.1,p.2⟩
theorem Later.refl (c) : Later c c := ⟨fun _ h => h,Nat.le_refl _,rfl,rfl,rfl,fun _ => .inl⟩
theorem Later.trans (h : Later c d) (k : Later d e) : Later c e :=
  ⟨fun x l => k.kept x (h.kept x l),Nat.le_trans h.next k.next,k.facts.trans h.facts,k.parts.trans h.parts,k.fams.trans h.fams,
    fun g i => (k.globs g i).elim (fun i => (h.globs g i).imp_right fun ⟨n,a,b,e⟩ => ⟨n,a,Nat.lt_of_lt_of_le b k.next,e⟩)
      fun ⟨n,a,b,e⟩ => .inr ⟨n,Nat.le_trans h.next a,b,e⟩⟩
theorem Grow.refl (L c) : Grow L c L c := ⟨.refl c,fun _ h => h,fun _ => .inl⟩
theorem Grow.trans (h : Grow L c L' d) (k : Grow L' d M e) : Grow L c M e :=
  ⟨h.toLater.trans k.toLater,fun x l => k.sub x (h.sub x l),fun x l => (k.new x l).elim (fun l => (h.new x l).imp_right (k.waits x)) .inr⟩
theorem Grow.still (h : Grow L c L' d) (k) (l : Still L' d k) : Still L c k :=
  ⟨(h.new k l.1).resolve_right l.2,fun w => l.2 (h.waits k w)⟩

theorem Filled.sub {ws us} (h : Filled s us) (le : ∀ w ∈ ws, w ∈ us) : Filled s ws := fun w i => h w (le w i)

variable (s : Sig)
structure Says {α} (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R α)
    (A : (String → Prop) → α → Prop) (B : SigMap → α → Prop) : Prop where
  ok : ∀ r d, x v c = .ok (r,d) → ∃ L', Grow L c L' d ∧ Made L' v d ∧ A L' r ∧
    ∀ θ, Good L θ s v c → P θ → Filled s d.waiting → ∃ θ', Ext L θ θ' ∧ Good L' θ' s v d ∧ B θ' r
  opened : ∀ t a ws, x v c = .error (.open_ t a ws) → (∀ w ∈ c.waiting, w ∈ ws) ∧ In (Still L c) 0 t ∧ In (Still L c) 0 a ∧
    ∀ θ, Good L θ s v c → P θ → Filled s ws → El s.fams (θ.act t) (θ.act a)
  never : ∀ ws, x v c = .error (.never ws) → (∀ w ∈ c.waiting, w ∈ ws) ∧ ∀ θ, Good L θ s v c → P θ → Filled s ws → False

variable {s} {α β : Type} {P Q : SigMap → Prop} {x : R α} {A A' : (String → Prop) → α → Prop} {B B' : SigMap → α → Prop}

theorem Says.weaken (h : Says s Q L v c x A B) (p : ∀ θ, Good L θ s v c → P θ → Q θ) (a : ∀ L' d r, Grow L c L' d → A L' r → A' L' r)
    (b : ∀ L' d θ θ' r, Good L θ s v c → P θ → Ext L θ θ' → Good L' θ' s v d → A L' r → B θ' r → B' θ' r) : Says s P L v c x A' B' where
  ok r d q := by
    obtain ⟨L',g,m,z,w⟩ := h.ok r d q
    refine ⟨L',g,m,a _ _ _ g z,fun θ y k f => ?_⟩
    obtain ⟨θ',e,g',b'⟩ := w θ y (p θ y k) f
    exact ⟨θ',e,g',b _ _ _ _ _ y k e g' z b'⟩
  opened t a ws q := by obtain ⟨i,x,y,z⟩ := h.opened t a ws q; exact ⟨i,x,y,fun θ g k => z θ g (p θ g k)⟩
  never ws q := (h.never ws q).imp_right fun z θ g k => z θ g (p θ g k)

/-- After a step that gave `r`. -/
def After (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (B : SigMap → Prop) (θ' : SigMap) : Prop :=
  B θ' ∧ ∃ θ, P θ ∧ Good L θ s v c ∧ Ext L θ θ'

theorem Says.bind {f : α → R β} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop} (h : Says s P L v c x A B)
    (k : ∀ r L' d, Grow L c L' d → Made L' v d → A L' r → Says s (After s P L v c (B · r)) L' v d (f r) A' B') : Says s P L v c (x >>= f) A' B' where
  ok r e q := by
    obtain ⟨r₁,d,q₁,q⟩ := runBind.mp q
    obtain ⟨L₁,g₁,m₁,a₁,w₁⟩ := h.ok _ _ q₁
    obtain ⟨L₂,g₂,m₂,a₂,w₂⟩ := (k _ _ _ g₁ m₁ a₁).ok _ _ q
    refine ⟨L₂,g₁.trans g₂,m₂,a₂,fun θ g p f => ?_⟩
    obtain ⟨θ₁,e₁,g',b⟩ := w₁ θ g p (f.sub g₂.kept)
    obtain ⟨θ₂,e₂,g'',b'⟩ := w₂ θ₁ g' ⟨b,θ,p,g,e₁⟩ f
    exact ⟨θ₂,e₁.trans e₂ g₁.sub,g'',b'⟩
  opened t a ws q := by
    rcases runError q with q | ⟨r₁,d,q₁,q⟩
    · exact h.opened t a ws q
    obtain ⟨L₁,g₁,m₁,a₁,w₁⟩ := h.ok _ _ q₁
    obtain ⟨i,kt,ka,w₂⟩ := (k _ _ _ g₁ m₁ a₁).opened _ _ _ q
    have kt := kt.mono g₁.still
    have ka := ka.mono g₁.still
    refine ⟨fun w l => i w (g₁.kept w l),kt,ka,fun θ g p f => ?_⟩
    obtain ⟨θ₁,e₁,g',b⟩ := w₁ θ g p (f.sub i)
    have := w₂ θ₁ g' ⟨b,θ,p,g,e₁⟩ f
    rwa [e₁.act (kt.mono fun _ h => h.1),e₁.act (ka.mono fun _ h => h.1)] at this
  never ws q := by
    rcases runError q with q | ⟨r₁,d,q₁,q⟩
    · exact h.never ws q
    obtain ⟨L₁,g₁,m₁,a₁,w₁⟩ := h.ok _ _ q₁
    obtain ⟨i,w₂⟩ := (k _ _ _ g₁ m₁ a₁).never _ q
    refine ⟨fun w l => i w (g₁.kept w l),fun θ g p f => ?_⟩
    obtain ⟨θ₁,e₁,g',b⟩ := w₁ θ g p (f.sub i)
    exact w₂ θ₁ g' ⟨b,θ,p,g,e₁⟩ f

theorem Says.pure {r : α} (m : Made L v c) (a : A L r) (b : ∀ θ, Good L θ s v c → P θ → B θ r) : Says s P L v c (pure r) A B where
  ok _ _ q := by cases q; exact ⟨L,.refl _ _,m,a,fun θ g p _ => ⟨θ,.refl _ _,g,b θ g p⟩⟩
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
    exact ⟨fun _ h => h,fun θ g p _ => h θ g p⟩

/-- A step that only looks. -/
def Quiet (x : R α) (A : View → Case → α → Prop) : Prop := ∀ v c, (∀ r d, x v c = .ok (r,d) → d = c ∧ A v c r) ∧ ∀ e, x v c = .error e → ∃ m, e = .wrong m
theorem Quiet.says {A₀ : View → Case → α → Prop} (h : Quiet x A₀) (m : Made L v c) (a : ∀ r, A₀ v c r → A L r)
    (b : ∀ r θ, Good L θ s v c → P θ → A₀ v c r → B θ r) : Says s P L v c x A B where
  ok r d q := by obtain ⟨rfl,z⟩ := (h v c).1 r d q; exact ⟨L,.refl _ _,m,a r z,fun θ g p _ => ⟨θ,.refl _ _,g,b r θ g p z⟩⟩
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
    fun θ g => settleSame g.right.names.closed g.right.defs g.facts q

theorem Made.view {v' : View} (m : Made L v c) (w : v'.w = v.w) (b : v'.bodies = v.bodies) (h : ∀ x ∈ v'.vars, In L 0 x.2.1 ∧ In L 0 x.2.2) : Made L v' c := by
  obtain ⟨⟨a,b',c,d,e,f,g,h',i⟩,k,l,m,n,o,p,_⟩ := m
  refine ⟨⟨b ▸ a,w ▸ b',c,?_,w ▸ e,f,w ▸ g,w ▸ h',w ▸ i⟩,k,l,m,n,o,p,h⟩
  unfold Sorted at *; rw [w]; exact d
theorem Good.view {v' : View} {θ : SigMap} (g : Good L θ s v c) (w : v'.w = v.w) (b : v'.bodies = v.bodies) (h : ∀ x ∈ v'.vars, El s.fams (θ.act x.2.1) (θ.act x.2.2)) : Good L θ s v' c := by
  obtain ⟨⟨a,b',c,d,e⟩,f,h',_⟩ := g
  refine ⟨⟨b ▸ a,w ▸ b',fun k y f l => ?_,w ▸ d,w ▸ e⟩,f,h',h⟩
  obtain ⟨g,S⟩ := c k y f l
  exact ⟨g,S.found,S.front,fun o => S.size (by unfold Hidden at *; rwa [w] at o),fun o => S.rows (by unfold Hidden at *; rwa [w] at o),S.indices⟩

/-- Reading with more names in scope. -/
theorem Says.within {vars : List (String × Expr × Expr)} (m : Made L v c) (kv : ∀ x ∈ vars, In L 0 x.2.1 ∧ In L 0 x.2.2)
    (jv : ∀ θ, Good L θ s v c → P θ → ∀ x ∈ vars, El s.fams (θ.act x.2.1) (θ.act x.2.2))
    (h : Made L {v with vars := vars ++ v.vars} c → Says s (fun θ => P θ ∧ Good L θ s v c) L {v with vars := vars ++ v.vars} c x A B) : Says s P L v c (within vars x) A B := by
  have h := h (m.view rfl rfl fun x i => (List.mem_append.mp i).elim (kv x) (m.vars x))
  have good : ∀ θ, Good L θ s v c → P θ → Good L θ s {v with vars := vars ++ v.vars} c := fun θ g p =>
    g.view rfl rfl fun x i => (List.mem_append.mp i).elim (jv θ g p x) (g.vars x)
  refine ⟨fun r d q => ?_,fun t a ws q => ?_,fun ws q => (h.never ws q).imp_right fun z θ g p => z θ (good θ g p) ⟨p,g⟩⟩
  · obtain ⟨L',g,m',a,w⟩ := h.ok r d q
    refine ⟨L',g,m'.view (v' := v) rfl rfl fun x i => ⟨(m.vars x i).1.mono g.sub,(m.vars x i).2.mono g.sub⟩,a,fun θ y p f => ?_⟩
    obtain ⟨θ',e,g',b⟩ := w θ (good θ y p) ⟨p,y⟩ f
    exact ⟨θ',e,g'.view (v' := v) rfl rfl fun x i => by rw [e.act (m.vars x i).1,e.act (m.vars x i).2]; exact y.vars x i,b⟩
  · obtain ⟨i,a,b,w⟩ := h.opened t a ws q
    exact ⟨i,a,b,fun θ g p => w θ (good θ g p) ⟨p,g⟩⟩

theorem runWaits {t : Expr} {b : Bool} (h : waits t v c = .ok (b,d)) : d = c ∧ b = UK3.mentions (fun k => (c.waiting.map (·.name)).contains k) t := by
  unfold waits at h; cases h; exact ⟨rfl,rfl⟩
theorem inStill {t : Expr} {n} (k : In L n t) (h : UK3.mentions (fun k => (c.waiting.map (·.name)).contains k) t = false) : In (Still L c) n t :=
  (k.without h).mono fun k l => ⟨l.1,by unfold Waits; rw [l.2]; simp⟩

theorem Quiet.waits (t : Expr) : Quiet (waits t) fun _ c b => b = UK3.mentions (fun k => (c.waiting.map (·.name)).contains k) t :=
  fun _ _ => ⟨fun _ _ q => runWaits q,fun _ q => by cases q⟩

theorem Says.opens {t a : Expr} (kt : In (Still L c) 0 t) (ka : In (Still L c) 0 a) (j : ∀ θ, Good L θ s v c → P θ → El s.fams (θ.act t) (θ.act a)) :
    Says s P L v c (get >>= fun c => throw (.open_ t a c.waiting) : R α) A B where
  ok _ _ q := by cases q
  opened _ _ _ q := by cases q; exact ⟨fun _ h => h,kt,ka,fun θ g p _ => j θ g p⟩
  never _ q := by cases q
theorem Says.openUp {t a : Expr} (kt : In L 0 t) (ka : In L 0 a) (j : ∀ θ, Good L θ s v c → P θ → El s.fams (θ.act t) (θ.act a)) :
    Says s P L v c (openUp t a : R α) A B := by
  unfold Reread.openUp
  refine (Quiet.waits t).then_ fun b e => (Quiet.waits a).then_ fun b' e' => ?_
  cases b with
  | true => exact .stop
  | false => cases b' with
    | true => exact .stop
    | false => exact .opens (inStill kt e.symm) (inStill ka e'.symm) j

/-! ### Binders -/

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

/-- With a value for the next constant. -/
abbrev More (L : String → Prop) (c : Case) (k : String) : Prop := L k ∨ k = freshName c.next
/-- The case with one more constant. -/
def Case.more (c : Case) (a : Expr) : Case :=
  {c with next := c.next+1, env := {c.env with globals := ⟨freshName c.next,⟨reuse,a⟩,.external⟩ :: c.env.globals}}
theorem runFresh (a : Expr) : fresh a v c = .ok (.global (freshName c.next),c.more a) := rfl

theorem laterMore (c : Case) (a : Expr) : Later c (c.more a) :=
  ⟨fun _ h => h,Nat.le_succ _,rfl,rfl,rfl,fun g i => by
    cases i with
    | head => exact .inr ⟨_,Nat.le_refl _,Nat.lt_succ_self _,rfl⟩
    | tail _ i => exact .inl i⟩
theorem notFresh (m : Made L v c) : ¬ L (freshName c.next) := fun h => Nat.lt_irrefl _ (m.fresh _ h)
theorem extSet (m : Made L v c) (θ : SigMap) (u : Expr) : Ext L θ (SigMap.set θ (freshName c.next) u) :=
  ⟨rfl,fun _ o => setThere fun e => notFresh m (e ▸ o)⟩

theorem Made.more {a : Expr} (m : Made L v c) (k : In L 0 a) : Made (More L c) v (c.more a) := by
  have sub : ∀ k, L k → More L c k := fun _ => .inl
  have b := m.back (laterMore c a)
  refine ⟨b.known,fun k p => .inl (m.plain k p),fun n h => ?_,fun n h => ?_,b.below,fun f i => ⟨(m.facts f i).1.mono sub,(m.facts f i).2.mono sub⟩,fun g i x l => ?_,
    fun x i => ⟨(m.vars x i).1.mono sub,(m.vars x i).2.mono sub⟩⟩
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
    fun x i => by rw [ext.act (m.vars x i).1,ext.act (m.vars x i).2]; exact g.vars x i⟩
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

/-- Reading below a binder. What the body opens does not depend on the argument. -/
theorem Says.under {a : Expr} {body : Expr → R α} {f : Expr → α → R β} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
    (m : Made L v c) (ka : In L 0 a)
    (h : Made (More L c) v (c.more a) → Says s (Bound s P L v c a) (More L c) v (c.more a) (body (.global (freshName c.next))) A B)
    (ho : ∀ t b ws, body (.global (freshName c.next)) v (c.more a) = .error (.open_ t b ws) →
      (∀ w ∈ c.waiting, w ∈ ws) ∧ In (Still L c) 0 t ∧ In (Still L c) 0 b ∧ ∀ θ, Good L θ s v c → P θ → El s.fams (θ.act t) (θ.act b))
    (hn : ∀ ws, body (.global (freshName c.next)) v (c.more a) ≠ .error (.never ws))
    (hf : ∀ r L' d, Later c d → Made L v d → (∀ k, L' k → More L c k ∨ Waits d k) → A L' r →
      Says s (fun θ => P θ ∧ Good L θ s v c ∧ Body s L c a (B · r) θ) L v d (f (.global (freshName c.next)) r) A' B') :
    Says s P L v c (fresh a >>= fun k => body k >>= f k) A' B' := by
  have h := h (m.more ka)
  refine ⟨fun r e q => ?_,fun t b ws q => ?_,fun ws q => ?_⟩
  all_goals
    have q : (body (.global (freshName c.next)) >>= f (.global (freshName c.next))) v (c.more a) = _ := q
  · obtain ⟨r₁,d,q₁,q⟩ := runBind.mp q
    obtain ⟨L₁,g₁,m₁,a₁,w₁⟩ := h.ok _ _ q₁
    have lt := (laterMore c a).trans g₁.toLater
    obtain ⟨L₂,g₂,m₂,a₂,w₂⟩ := (hf _ _ _ lt (m.back lt) g₁.new a₁).ok _ _ q
    refine ⟨L₂,(⟨lt,fun _ h => h,fun _ => .inl⟩ : Grow L c L d).trans g₂,m₂,a₂,fun θ g p f => w₂ θ (g.back m lt) ⟨p,g,fun u sh j => ?_⟩ f⟩
    obtain ⟨θ',x,g',b⟩ := w₁ _ (g.more m ka j sh) ⟨θ,u,p,g,sh,j,rfl⟩ (f.sub g₂.kept)
    exact ⟨θ',x,g'.right.names.closed,b⟩
  · rcases runError q with q | ⟨r₁,d,q₁,q⟩
    · obtain ⟨i,x,y,z⟩ := ho t b ws q; exact ⟨i,x,y,fun θ g p _ => z θ g p⟩
    obtain ⟨L₁,g₁,m₁,a₁,w₁⟩ := h.ok _ _ q₁
    have lt := (laterMore c a).trans g₁.toLater
    obtain ⟨i,kt,kb,w₂⟩ := (hf _ _ _ lt (m.back lt) g₁.new a₁).opened _ _ _ q
    have still : ∀ k, Still L d k → Still L c k := fun k l => ⟨l.1,fun w => l.2 (lt.waits k w)⟩
    refine ⟨fun w l => i w (lt.kept w l),kt.mono still,kb.mono still,fun θ g p f => w₂ θ (g.back m lt) ⟨p,g,fun u sh j => ?_⟩ f⟩
    obtain ⟨θ',x,g',b⟩ := w₁ _ (g.more m ka j sh) ⟨θ,u,p,g,sh,j,rfl⟩ (f.sub i)
    exact ⟨θ',x,g'.right.names.closed,b⟩
  · rcases runError q with q | ⟨r₁,d,q₁,q⟩
    · exact (hn _ q).elim
    obtain ⟨L₁,g₁,m₁,a₁,w₁⟩ := h.ok _ _ q₁
    have lt := (laterMore c a).trans g₁.toLater
    obtain ⟨i,w₂⟩ := (hf _ _ _ lt (m.back lt) g₁.new a₁).never _ q
    refine ⟨fun w l => i w (lt.kept w l),fun θ g p f => w₂ θ (g.back m lt) ⟨p,g,fun u sh j => ?_⟩ f⟩
    obtain ⟨θ',x,g',b⟩ := w₁ _ (g.more m ka j sh) ⟨θ,u,p,g,sh,j,rfl⟩ (f.sub i)
    exact ⟨θ',x,g'.right.names.closed,b⟩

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
      exact ⟨L',g,m',fun _ e => (by cases e; exact z),fun θ g p f => (w θ g p f).imp fun _ ⟨e,g',b⟩ => ⟨e,g',fun _ e => (by cases e; exact b)⟩⟩
    · cases q; exact ⟨L,.refl _ _,m,fun _ e => (by cases e),fun θ g _ _ => ⟨θ,.refl _ _,g,fun _ e => by cases e⟩⟩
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

/-- What `opens` lets out does not have the constant of the binder. -/
theorem opensOut {a t b : Expr} (m : Made L v c) (kt : In (Still (More L c) (c.more a)) 0 t) (kb : In (Still (More L c) (c.more a)) 0 b)
    (h : opens (.global (freshName c.next)) t b v (c.more a) = .ok (true,d)) :
    In (Still L c) 0 t ∧ In (Still L c) 0 b ∧ ∀ θ, Good L θ s v c → El s.fams (θ.act t) (θ.act b) := by
  obtain ⟨g,i,rfl,ne,src,q⟩ := ((Quiet.opens _ t b v _).1 _ _ h).2 rfl
  have l : L g.name := kt.1.resolve_right ne
  have i : g ∈ c.env.globals := by
    cases i with
    | head => exact (ne rfl).elim
    | tail _ i => exact i
  have kg := m.typed g i src l
  have kb' : In L 0 b := settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts q kg
  refine ⟨⟨l,kt.2⟩,(kb'.and kb).mono fun _ l => ⟨l.1,l.2.2⟩,fun θ g' => ?_⟩
  rw [SigMap.act]
  exact (g'.typed g i src l).conv (settleSame g'.right.names.closed g'.right.defs g'.facts q)

theorem runBelow {k : Expr} {x : R Expr} : Reread.below k x v c = match x v c with
    | .ok r => .ok r
    | .error (.open_ t a ws) => (match opens k t a v c with
      | .ok (true,_) => .error (.open_ t a ws) | .ok (false,_) => .error (.wrong "a match in this type cannot be compared") | .error e => .error e)
    | .error (.never _) => .error (.wrong "absurd cannot be used in a type")
    | .error e => .error e := by
  unfold Reread.below
  rw [runCatch]
  rcases x v c with (_ | ⟨t,a,ws⟩ | _ | _) | ⟨_,_⟩ <;> try rfl
  dsimp only
  change Except.bind (opens k t a v c) _ = _
  rcases opens k t a v c with _ | ⟨_ | _,_⟩ <;> rfl
theorem belowOk {k : Expr} {x : R Expr} {r} (h : Reread.below k x v c = .ok r) : x v c = .ok r := by
  rw [runBelow] at h
  generalize x v c = y at h ⊢
  rcases y with (_ | ⟨t,a,ws⟩ | _ | _) | _ <;> simp only [reduceCtorEq] at h
  · generalize opens k t a v c = z at h
    rcases z with _ | ⟨_ | _,_⟩ <;> cases h
  · exact h
theorem belowOpen {k : String} {x : R Expr} {t a ws} (h : Reread.below (.global k) x v c = .error (.open_ t a ws)) : x v c = .error (.open_ t a ws) ∧ ∃ d, opens (.global k) t a v c = .ok (true,d) := by
  rw [runBelow] at h
  generalize x v c = y at h ⊢
  rcases y with (_ | ⟨t,a,ws⟩ | _ | _) | _ <;> simp only [reduceCtorEq,Except.error.injEq] at h
  split at h
  · rename_i q; cases h; exact ⟨rfl,_,q⟩
  · cases h
  · rename_i q; cases h; obtain ⟨_,e⟩ := (Quiet.opens k _ _ v c).2 _ q; cases e
theorem belowNever {k : String} {x : R Expr} (ws) : Reread.below (.global k) x v c ≠ .error (.never ws) := by
  intro h
  rw [runBelow] at h
  generalize x v c = y at h
  rcases y with (_ | ⟨t,a,ws⟩ | _ | _) | _ <;> simp only [reduceCtorEq,Except.error.injEq] at h
  split at h
  · cases h
  · cases h
  · rename_i q; cases h; obtain ⟨_,e⟩ := (Quiet.opens k _ _ v c).2 _ q; cases e

/-- A type below a binder. -/
theorem Says.below {a : Expr} {body : Expr → R Expr} {f : Expr → Expr → R β} {A : (String → Prop) → Expr → Prop} {B : SigMap → Expr → Prop}
    {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
    (m : Made L v c) (ka : In L 0 a)
    (h : Made (More L c) v (c.more a) → Says s (Bound s P L v c a) (More L c) v (c.more a) (body (.global (freshName c.next))) A B)
    (hf : ∀ r L' d, Later c d → Made L v d → (∀ k, L' k → More L c k ∨ Waits d k) → A L' r →
      Says s (fun θ => P θ ∧ Good L θ s v c ∧ Body s L c a (B · r) θ) L v d (f (.global (freshName c.next)) r) A' B') :
    Says s P L v c (fresh a >>= fun k => Reread.below k (body k) >>= f k) A' B' := by
  refine Says.under (body := fun k => Reread.below k (body k)) m ka (fun m' => ?_) (fun t b ws q => ?_) belowNever hf
  · have h := h m'
    exact ⟨fun r d q => h.ok _ _ (belowOk q),fun t b ws q => h.opened _ _ _ (belowOpen q).1,fun ws q => (belowNever ws q).elim⟩
  · obtain ⟨q,_,o⟩ := belowOpen q
    obtain ⟨i,x,y,_⟩ := (h (m.more ka)).opened _ _ _ q
    obtain ⟨x,y,z⟩ := opensOut m x y o
    exact ⟨i,x,y,fun θ g _ => z θ g⟩

theorem outsideOk {k : String} {x : R (Expr × Expr)} {r d} (h : Reread.outside (.global k) x v c = .ok (r,d)) :
    (∃ b a, x v c = .ok ((b,a),d) ∧ (r = some b ∧ UK3.mentions (fun k => (d.waiting.map (·.name)).contains k) b = false ∨ r = none)) ∨ r = none ∧ d = c := by
  unfold Reread.outside at h
  rw [runCatch] at h
  split at h
  · rename_i r' q
    cases h
    obtain ⟨⟨b,a⟩,d,p,q⟩ := runBind.mp q
    obtain ⟨w,d,p',q⟩ := runBind.mp q
    obtain ⟨rfl,rfl⟩ := runWaits p'
    cases q
    refine .inl ⟨b,a,p,?_⟩
    split
    · exact .inr rfl
    · rename_i w; exact .inl ⟨rfl,by simpa using w⟩
  · rename_i e q
    rcases e with _ | ⟨t,a,ws⟩ | _ | _
    · cases h
    · obtain ⟨b,d,p,h⟩ := runBind.mp h
      cases b
      · cases h
        obtain rfl : d = c := ((Quiet.opens k _ _ v c).1 _ _ p).1
        exact .inr ⟨rfl,rfl⟩
      · cases h
    · cases h; exact .inr ⟨rfl,rfl⟩
    · cases h
theorem outsideOpen {k : String} {x : R (Expr × Expr)} {t a ws} (h : Reread.outside (.global k) x v c = .error (.open_ t a ws)) : x v c = .error (.open_ t a ws) ∧ ∃ d, opens (.global k) t a v c = .ok (true,d) := by
  unfold Reread.outside at h
  rw [runCatch] at h
  split at h
  · cases h
  · rename_i e q
    have q : x v c = .error e := by
      rcases runError q with q | ⟨_,_,_,q⟩
      · exact q
      · rcases runError q with q | ⟨_,_,_,q⟩ <;> cases q
    rcases e with _ | ⟨t,a,ws⟩ | _ | _
    · cases h
    · rcases runError h with h | ⟨b,d,p,h⟩
      · obtain ⟨_,e⟩ := (Quiet.opens k _ _ v c).2 _ h; cases e
      · cases b
        · cases h
        · cases h; exact ⟨q,_,p⟩
    · cases h
    · cases h
theorem outsideNever {k : String} {x : R (Expr × Expr)} (ws) : Reread.outside (.global k) x v c ≠ .error (.never ws) := by
  intro h
  unfold Reread.outside at h
  rw [runCatch] at h
  split at h
  · cases h
  · rename_i e q
    rcases e with _ | ⟨t,a,ws⟩ | _ | _
    · cases h
    · rcases runError h with h | ⟨b,d,p,h⟩
      · obtain ⟨_,e⟩ := (Quiet.opens k _ _ v c).2 _ h; cases e
      · cases b <;> cases h
    · cases h
    · cases h

/-- The body of a function. There is none when it takes its argument apart. -/
theorem Says.outside {a : Expr} {body : Expr → R (Expr × Expr)} {f : Expr → Option Expr → R β} {A : (String → Prop) → Expr × Expr → Prop} {B : SigMap → Expr × Expr → Prop}
    {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
    (m : Made L v c) (ka : In L 0 a)
    (h : Made (More L c) v (c.more a) → Says s (Bound s P L v c a) (More L c) v (c.more a) (body (.global (freshName c.next))) A B)
    (none_ : ∀ d, Later c d → Made L v d → Says s (fun θ => P θ ∧ Good L θ s v c) L v d (f (.global (freshName c.next)) none) A' B')
    (some_ : ∀ b t L' d, Later c d → Made L v d → (∀ k, L' k → More L c k ∨ Waits d k) → A L' (b,t) →
      UK3.mentions (fun k => (d.waiting.map (·.name)).contains k) b = false →
      Says s (fun θ => P θ ∧ Good L θ s v c ∧ Body s L c a (B · (b,t)) θ) L v d (f (.global (freshName c.next)) (some b)) A' B') :
    Says s P L v c (fresh a >>= fun k => Reread.outside k (body k) >>= f k) A' B' := by
  have h := h (m.more ka)
  have run : ∀ {r}, (fresh a >>= fun k => Reread.outside k (body k) >>= f k) v c = r →
      (Reread.outside (.global (freshName c.next)) (body (.global (freshName c.next))) >>= f (.global (freshName c.next))) v (c.more a) = r := fun h => h
  -- What the rest says, from what the body says.
  have rest : ∀ r d, Reread.outside (.global (freshName c.next)) (body (.global (freshName c.next))) v (c.more a) = .ok (r,d) →
      Later c d ∧ Says s (fun θ => P θ ∧ Good L θ s v c ∧ Filled s d.waiting) L v d (f (.global (freshName c.next)) r) A' B' := by
    intro r d q
    rcases outsideOk q with ⟨b,t,q,e⟩ | ⟨rfl,rfl⟩
    · obtain ⟨L₁,g₁,m₁,a₁,w₁⟩ := h.ok _ _ q
      have lt := (laterMore c a).trans g₁.toLater
      refine ⟨lt,?_⟩
      rcases e with ⟨rfl,w⟩ | rfl
      · refine (some_ b t L₁ d lt (m.back lt) g₁.new a₁ w).weaken (fun θ g p => ⟨p.1,p.2.1,fun u sh j => ?_⟩) (fun _ _ _ _ h => h) fun _ _ _ _ _ _ _ _ _ _ h => h
        obtain ⟨θ',x,g',b⟩ := w₁ _ (p.2.1.more m ka j sh) ⟨θ,u,p.1,p.2.1,sh,j,rfl⟩ p.2.2
        exact ⟨θ',x,g'.right.names.closed,b⟩
      · exact (none_ d lt (m.back lt)).weaken (fun _ _ p => ⟨p.1,p.2.1⟩) (fun _ _ _ _ h => h) fun _ _ _ _ _ _ _ _ _ _ h => h
    · have lt := laterMore c a
      exact ⟨lt,(none_ _ lt (m.back lt)).weaken (fun _ _ p => ⟨p.1,p.2.1⟩) (fun _ _ _ _ h => h) fun _ _ _ _ _ _ _ _ _ _ h => h⟩
  refine ⟨fun r e q => ?_,fun t b ws q => ?_,fun ws q => ?_⟩
  · obtain ⟨r₁,d,q₁,q⟩ := runBind.mp (run q)
    obtain ⟨lt,k⟩ := rest _ _ q₁
    obtain ⟨L₂,g₂,m₂,a₂,w₂⟩ := k.ok _ _ q
    exact ⟨L₂,(⟨lt,fun _ h => h,fun _ => .inl⟩ : Grow L c L d).trans g₂,m₂,a₂,fun θ g p f => w₂ θ (g.back m lt) ⟨p,g,f.sub g₂.kept⟩ f⟩
  · rcases runError (run q) with q | ⟨r₁,d,q₁,q⟩
    · obtain ⟨q,_,o⟩ := outsideOpen q
      obtain ⟨i,x,y,_⟩ := h.opened _ _ _ q
      obtain ⟨x,y,z⟩ := opensOut m x y o
      exact ⟨i,x,y,fun θ g _ _ => z θ g⟩
    obtain ⟨lt,k⟩ := rest _ _ q₁
    obtain ⟨i,kt,kb,w₂⟩ := k.opened _ _ _ q
    have still : ∀ k, Still L d k → Still L c k := fun k l => ⟨l.1,fun w => l.2 (lt.waits k w)⟩
    exact ⟨fun w l => i w (lt.kept w l),kt.mono still,kb.mono still,fun θ g p f => w₂ θ (g.back m lt) ⟨p,g,f.sub i⟩ f⟩
  · rcases runError (run q) with q | ⟨r₁,d,q₁,q⟩
    · exact (outsideNever _ q).elim
    obtain ⟨lt,k⟩ := rest _ _ q₁
    obtain ⟨i,w₂⟩ := k.never _ q
    exact ⟨fun w l => i w (lt.kept w l),fun θ g p f => w₂ θ (g.back m lt) ⟨p,g,f.sub i⟩ f⟩

/-- A function that waits has some member of its type as its value. -/
theorem Says.later {o : Bool} {p : Pos} {ps : List Param} {body : Syn} {g : Expr} (m : Made L v c) (kg : In L 0 g) (ty : ∀ θ, Good L θ s v c → P θ → Ty s.fams (θ.act g)) :
    Says s P L v c (later o p ps body g) (fun L r => In L 0 r.1 ∧ r.2 = g) fun θ r => El s.fams (θ.act r.1) (θ.act g) where
  ok r d q := by
    cases q
    have mm := m.more kg
    refine ⟨More L c,⟨⟨fun _ => .tail _,Nat.le_succ _,rfl,rfl,rfl,(laterMore c g).globs⟩,fun _ => .inl,fun k l => l.imp_right fun e => ?_⟩,
      ⟨mm.known,mm.plain,mm.fresh,mm.parts,mm.below,mm.facts,mm.typed,mm.vars⟩,⟨.inr rfl,rfl⟩,fun θ y z f => ?_⟩
    · subst e; simp [Waits]
    · obtain ⟨u,sh,j⟩ := f _ (.head _) L θ ⟨m.known,m.plain,m.fresh,m.parts,m.below,m.facts,m.typed,m.vars⟩ ⟨y.right,y.facts,y.typed,y.vars⟩ (ty θ y z)
      have x := extSet m θ u
      have g' := y.more m kg j sh
      refine ⟨_,x,⟨g'.right,g'.facts,g'.typed,g'.vars⟩,?_⟩
      rw [x.act kg]
      show El _ ((SigMap.set θ (freshName c.next) u).act (.global (freshName c.next))) _
      rw [SigMap.act,setHere]; exact j
  opened _ _ _ q := by cases q
  never _ q := by cases q
/-- Reading a body in every case first changes nothing in what follows. -/
theorem Says.inAll {x : R Unit} {y : Bool → R α} (h : ∀ o, Says s P L v c (y o) A B) : Says s P L v c (do y (← Reread.inAll x)) A B where
  ok r d q := (h _).ok r d q
  opened t a ws q := (h _).opened t a ws q
  never ws q := (h _).never ws q
end Surface.Reread
