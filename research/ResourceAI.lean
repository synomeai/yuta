import Init
/- Standalone model of B2.0's two channels. Only outgoing demands after
   local discharge are analyzed. No dependencies on build products. -/
namespace ResourceAI
abbrev Q := Fin 3
def rank (q : Q) := q.val
def plus (a b : Q) : Q := ⟨min 2 (a.val+b.val),by omega⟩
def times (a b : Q) : Q := ⟨min 2 (a.val*b.val),by omega⟩
theorem addMono (a b c d : Q) (h : rank a ≤ rank b) (k : rank c ≤ rank d) :
    rank (plus a c) ≤ rank (plus b d) := by unfold rank plus at *; simp; omega
theorem mulMono (a b c d : Q) (h : rank a ≤ rank b) (k : rank c ≤ rank d) :
    rank (times a c) ≤ rank (times b d) := by
  have e := Nat.mul_le_mul h k
  change min 2 (rank a * rank c) ≤ min 2 (rank b * rank d)
  omega
structure D where
  get : Fin 2 → Q
  ordered : ∀ i j, i ≤ j → rank (get j) ≤ rank (get i)
instance : Zero D := ⟨⟨fun _ => 0,fun _ _ _ => Nat.le_refl _⟩⟩
instance : One D := ⟨⟨fun _ => 1,fun _ _ _ => Nat.le_refl _⟩⟩
instance : Add D := ⟨fun a b => ⟨fun i => plus (a.get i) (b.get i),
  fun i j h => addMono _ _ _ _ (a.ordered i j h) (b.ordered i j h)⟩⟩
instance : Mul D := ⟨fun a b => ⟨fun i => times (a.get i) (b.get i),
  fun i j h => mulMono _ _ _ _ (a.ordered i j h) (b.ordered i j h)⟩⟩
abbrev Demand (n : Nat) := Fin n → D
abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R
variable {n m : Nat}
def Below (v w : Demand n) := ∀ i c, rank ((v i).get c) ≤ rank ((w i).get c)
theorem Below.trans {u v w : Demand n} (a : Below u v) (b : Below v w) :
    Below u w := fun i c => Nat.le_trans (a i c) (b i c)
def total : {k : Nat} → Demand k → D
  | 0,_ => 0
  | _+1,f => f 0 + total (fun i => f i.succ)
def act (M : Mat D m n) (v : Demand n) : Demand m :=
  fun i => total fun j => M i j * v j
theorem sumLe (f g : Demand n) (h : Below f g) (c : Fin 2) :
    rank ((total f).get c) ≤ rank ((total g).get c) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact addMono _ _ _ _ (h 0 c) (ih _ _ (fun i => h i.succ))
theorem monotone (M : Mat D m n) {u v : Demand n} (h : Below u v) :
    Below (act M u) (act M v) :=
  fun _i c => sumLe _ _ (fun j k => mulMono _ _ _ _ (Nat.le_refl _) (h j k)) c
theorem rowMono {M N : Mat D m n} (h : ∀ j, Below (fun i => M i j) (fun i => N i j))
    (v : Demand n) : Below (act M v) (act N v) :=
  fun i c => sumLe _ _ (fun j k => mulMono _ _ _ _ (h j i k) (Nat.le_refl _)) c
abbrev Sem (n : Nat) := Demand n → Prop
structure Band (n : Nat) where
  lo : Demand n
  hi : Demand n
  ok : Below lo hi
abbrev Box (n : Nat) := Option (Band n)
def gamma : Box n → Sem n
  | none => fun _ => False
  | some b => fun v => Below b.lo v ∧ Below v b.hi

def refines : Box n → Box n → Prop
  | none,_ => True
  | some _,none => False
  | some a,some b => Below b.lo a.lo ∧ Below a.hi b.hi

theorem order (a b : Box n) : refines a b ↔ ∀ v, gamma a v → gamma b v := by
  cases a with
  | none => simp [gamma,refines]
  | some a =>
    have l : gamma (some a) a.lo := ⟨fun _ _ => Nat.le_refl _,a.ok⟩
    have u : gamma (some a) a.hi := ⟨a.ok,fun _ _ => Nat.le_refl _⟩
    cases b with
    | none => exact ⟨fun e => False.elim e,fun f => f _ l⟩
    | some b =>
      constructor
      · exact fun ⟨x,y⟩ _ ⟨p,q⟩ => ⟨x.trans p,q.trans y⟩
      · intro f
        exact ⟨(f _ l).1,(f _ u).2⟩

private theorem low {X : Type} (p : X → Prop) (ne : ∃ x, p x) (f : X → Q) :
    ∃ x, p x ∧ ∀ y, p y → rank (f x) ≤ rank (f y) := by
  by_cases z : ∃ x, p x ∧ rank (f x) = 0
  · obtain ⟨x,a,b⟩ := z
    exact ⟨x,a,fun y _ => by rw [b]; exact Nat.zero_le _⟩
  have l (y) (e : p y) : rank (f y) ≠ 0 := fun h => z ⟨y,e,h⟩
  by_cases o : ∃ x, p x ∧ rank (f x) = 1
  · obtain ⟨x,a,b⟩ := o
    exact ⟨x,a,fun y e => by have := l y e; omega⟩
  obtain ⟨x,a⟩ := ne
  refine ⟨x,a,fun y e => ?_⟩
  have b := l y e
  have t : rank (f y) ≠ 1 := fun h => o ⟨y,e,h⟩
  unfold rank at *; omega

private theorem high {X : Type} (p : X → Prop) (ne : ∃ x, p x) (f : X → Q) :
    ∃ x, p x ∧ ∀ y, p y → rank (f y) ≤ rank (f x) := by
  obtain ⟨x,a,b⟩ := low p ne (fun y => ⟨2-(f y).val,by omega⟩)
  refine ⟨x,a,fun y e => ?_⟩
  specialize b y e
  change 2 - (f x).val ≤ 2 - (f y).val at b
  unfold rank; omega

private theorem hull (S : Sem n) (ne : ∃ v, S v) :
    ∃ b : Band n, ∀ k : Band n, refines (some b) (some k) ↔
      ∀ v, S v → gamma (some k) v := by
  let l := fun (i : Fin n) (c : Fin 2) => low S ne (fun v => (v i).get c)
  let h := fun (i : Fin n) (c : Fin 2) => high S ne (fun v => (v i).get c)
  let L : Demand n := fun i => ⟨fun c => ((l i c).choose i).get c, by
    intro a b e
    exact Nat.le_trans ((l i b).choose_spec.2 _ (l i a).choose_spec.1)
      (((l i a).choose i).ordered a b e)⟩
  let H : Demand n := fun i => ⟨fun c => ((h i c).choose i).get c, by
    intro a b e
    exact Nat.le_trans (((h i b).choose i).ordered a b e)
      ((h i a).choose_spec.2 _ (h i b).choose_spec.1)⟩
  have inside (v) (e : S v) : Below L v ∧ Below v H :=
    ⟨fun i c => (l i c).choose_spec.2 _ e,fun i c => (h i c).choose_spec.2 _ e⟩
  obtain ⟨v,hv⟩ := ne
  refine ⟨⟨L,H,(inside v hv).1.trans (inside v hv).2⟩,fun k => ?_⟩
  constructor
  · exact fun a v e => (order _ _).mp a v (inside v e)
  · intro a
    exact ⟨fun i c => (a _ (l i c).choose_spec.1).1 i c,
           fun i c => (a _ (h i c).choose_spec.1).2 i c⟩

open Classical in
noncomputable def alpha (S : Sem n) : Box n :=
  if h : ∃ v, S v then some (hull S h).choose else none

theorem galois (S : Sem n) (b : Box n) :
    refines (alpha S) b ↔ ∀ v, S v → gamma b v := by
  unfold alpha
  split
  · rename_i h
    cases b with
    | none => exact ⟨fun e => False.elim e,fun f => f _ h.choose_spec⟩
    | some k => exact (hull S h).choose_spec k
  · rename_i h
    exact ⟨fun _ v e => (h ⟨v,e⟩).elim,fun _ => by cases b <;> trivial⟩

-- AI-3: abstract multiplication assumes every input vector and every
-- matrix between the two endpoints is available independently.
def ColLe (M N : Mat D m n) := ∀ j, Below (fun i => M i j) (fun i => N i j)
def products (A B : Mat D m n) (x : Band n) : Sem m := fun w =>
  ∃ M v, ColLe A M ∧ ColLe M B ∧ gamma (some x) v ∧ w = act M v

def estimate {A B : Mat D m n} (ok : ColLe A B) (x : Band n) : Band m :=
  ⟨act A x.lo,act B x.hi,(rowMono ok _).trans (monotone _ x.ok)⟩

theorem bestProduct {A B : Mat D m n} (ok : ColLe A B) (x : Band n) (b : Box m) :
    refines (some (estimate ok x)) b ↔ refines (alpha (products A B x)) b := by
  rw [galois]
  constructor
  · rintro e _ ⟨M,v,p,q,⟨l,r⟩,rfl⟩
    exact (order _ _).mp e _ ⟨(rowMono p _).trans (monotone M l),
      (monotone M r).trans (rowMono q _)⟩
  · intro e
    have l := e (act A x.lo) ⟨A,x.lo,fun _ _ _ => Nat.le_refl _,ok,
      ⟨fun _ _ => Nat.le_refl _,x.ok⟩,rfl⟩
    have r := e (act B x.hi) ⟨B,x.hi,ok,fun _ _ _ => Nat.le_refl _,
      ⟨x.ok,fun _ _ => Nat.le_refl _⟩,rfl⟩
    cases b with
    | none => exact (l : False).elim
    | some k => exact ⟨l.1,r.2⟩

-- AI-2: attained endpoints suffice. Different coordinates may have
-- different witnesses. No enumeration of complete demand vectors.
def Tight (S : Sem n) (b : Band n) :=
  (∀ v, S v → gamma (some b) v) ∧
  (∀ i c, ∃ v, S v ∧ (v i).get c = (b.lo i).get c) ∧
  (∀ i c, ∃ v, S v ∧ (v i).get c = (b.hi i).get c)

theorem optimal {S : Sem n} {b : Band n} (ne : ∃ v, S v) (a : Tight S b) (z : Box n) :
    refines (some b) z ↔ refines (alpha S) z := by
  rw [galois]
  constructor
  · exact fun e v h => (order _ _).mp e _ (a.1 v h)
  · intro e
    cases z with
    | none => exact (e _ ne.choose_spec : False).elim
    | some k =>
      constructor
      · intro i c
        obtain ⟨v,r,t⟩ := a.2.1 i c
        rw [← t]; exact (e v r).1 i c
      · intro i c
        obtain ⟨v,r,t⟩ := a.2.2 i c
        rw [← t]; exact (e v r).2 i c

def seq (x y : Band n) : Band n :=
  ⟨fun i => x.lo i + y.lo i, fun i => x.hi i + y.hi i,
   fun i c => addMono _ _ _ _ (x.ok i c) (y.ok i c)⟩
def sums (S T : Sem n) : Sem n :=
  fun w => ∃ a b, S a ∧ T b ∧ w = fun i => a i + b i

theorem seqTight {S T : Sem n} {x y : Band n} (l : Tight S x) (r : Tight T y) :
    Tight (sums S T) (seq x y) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨a,b,p,q,rfl⟩
    exact ⟨fun i c => addMono _ _ _ _ ((l.1 a p).1 i c) ((r.1 b q).1 i c),
           fun i c => addMono _ _ _ _ ((l.1 a p).2 i c) ((r.1 b q).2 i c)⟩
  · intro i c
    obtain ⟨a,p,e⟩ := l.2.1 i c
    obtain ⟨b,q,f⟩ := r.2.1 i c
    exact ⟨_,⟨a,b,p,q,rfl⟩,show plus _ _ = plus _ _ from by rw [e,f]⟩
  · intro i c
    obtain ⟨a,p,e⟩ := l.2.2 i c
    obtain ⟨b,q,f⟩ := r.2.2 i c
    exact ⟨_,⟨a,b,p,q,rfl⟩,show plus _ _ = plus _ _ from by rw [e,f]⟩

def meetD (a b : D) : D := ⟨fun c => min (a.get c) (b.get c),by
  intro i j h
  have p := a.ordered i j h; have q := b.ordered i j h
  unfold rank at *; simp; omega⟩
def joinD (a b : D) : D := ⟨fun c => max (a.get c) (b.get c),by
  intro i j h
  have p := a.ordered i j h; have q := b.ordered i j h
  unfold rank at *; simp; omega⟩

def alt (x y : Band n) : Band n :=
  ⟨fun i => meetD (x.lo i) (y.lo i),fun i => joinD (x.hi i) (y.hi i),by
    intro i c
    have e := x.ok i c
    simp [rank,meetD,joinD] at *; omega⟩

theorem altBest (x y : Band n) (z : Box n) :
    refines (some (alt x y)) z ↔ refines (some x) z ∧ refines (some y) z := by
  cases z with
  | none => simp [refines]
  | some k =>
    simp only [refines,Below,alt,meetD,joinD,rank]
    constructor
    · rintro ⟨l,u⟩; constructor <;> constructor <;> intro i c <;>
        specialize l i c <;> specialize u i c <;> simp at * <;> omega
    · rintro ⟨⟨a,b⟩,⟨p,q⟩⟩
      constructor <;> intro i c <;> specialize a i c <;> specialize b i c <;>
        specialize p i c <;> specialize q i c <;> simp at * <;> omega

-- AI-4/5/6. The caller fixes the relation, the two sites and the budget.
-- The untrusted producer supplies only a flat finite cover, never rules.
abbrev Pairs := Bool → Bool → Prop
abbrev Site (n : Nat) := Bool → Band n
def diagonal : Pairs := fun a b => a = b
def independent : Pairs := fun _ _ => True
def respects (g : Band n) (r : Pairs) (f t : Site n) :=
  ∀ a b, r a b → refines (some (seq (f a) (t b))) (some g)

def group (f : Site n) : Option Bool → Band n
  | none => alt (f true) (f false)
  | some b => f b
def hit (o : Option Bool) (a : Bool) := o = none ∨ o = some a
abbrev Rect := Option Bool × Option Bool
abbrev Cert := List Rect

def valid (g : Band n) (r : Pairs) (f t : Site n) (cs : Cert) :=
  (∀ a b, r a b → ∃ z ∈ cs, hit z.1 a ∧ hit z.2 b) ∧
  ∀ z ∈ cs, refines (some (seq (group f z.1) (group t z.2))) (some g)

instance (g : Band n) (r : Pairs) [DecidableRel r] (f t : Site n) (cs : Cert) :
    Decidable (valid g r f t cs) := by
  unfold valid hit
  simp only [refines,Below]
  infer_instance

def check (g : Band n) (r : Pairs) [DecidableRel r] (f t : Site n) (cs : Cert) :=
  decide (valid g r f t cs)

theorem member (f : Site n) {p : Option Bool} {a : Bool} (e : hit p a) :
    refines (some (f a)) (some (group f p)) := by
  rcases e with rfl|rfl
  · have h := (altBest (f true) (f false) (some (group f none))).mp
      ⟨fun _ _ => Nat.le_refl _,fun _ _ => Nat.le_refl _⟩
    cases a; exact h.2; exact h.1
  · exact ⟨fun _ _ => Nat.le_refl _,fun _ _ => Nat.le_refl _⟩

theorem replay {g : Band n} {r : Pairs} {f t : Site n} {cs : Cert}
    (ok : valid g r f t cs) : respects g r f t := by
  intro a b e
  obtain ⟨z,m,l,u⟩ := ok.1 a b e
  have p := member f l
  have q := member t u
  have h := ok.2 z m
  exact ⟨h.1.trans (fun i c => addMono _ _ _ _ (p.1 i c) (q.1 i c)),
    Below.trans (v := (seq (group f z.1) (group t z.2)).hi) (fun i c => addMono _ _ _ _ (p.2 i c) (q.2 i c)) h.2⟩

theorem checked {g : Band n} {r : Pairs} [DecidableRel r] {f t : Site n} {cs : Cert}
    (ok : check g r f t cs = true) : respects g r f t :=
  replay (of_decide_eq_true ok)

def coarse : Cert := [(none,none)]
def correlated : Cert := [(some true,some true),(some false,some false)]
instance : DecidableRel diagonal := fun a b => inferInstanceAs (Decidable (a = b))
instance : DecidableRel independent := fun _ _ => inferInstanceAs (Decidable True)
def point (d : Demand n) : Band n := ⟨d,d,fun _ _ => Nat.le_refl _⟩
def idle : Band 1 := point fun _ => 0
def ticket : Band 1 := point fun _ => 1
def evidence : Band 1 := point fun _ =>
  ⟨fun c => if c.val = 0 then 1 else 0,by intro i j h; unfold rank; split <;> split <;> omega⟩
def yes (x : Band 1) : Site 1 := fun b => if b then x else idle
def no (x : Band 1) : Site 1 := fun b => if b then idle else x

#guard check ticket independent (fun _ => ticket) (fun _ => idle) coarse
#guard !check ticket diagonal (yes ticket) (no ticket) coarse
#guard check ticket diagonal (yes ticket) (no ticket) correlated
#guard !check ticket diagonal (yes ticket) (no ticket) [(some true,some true)]
#guard !check ticket independent (yes ticket) (no ticket) correlated
#guard !check ticket diagonal (yes ticket) (yes ticket) correlated
#guard check evidence diagonal (yes evidence) (no evidence) correlated
#guard !check evidence diagonal (yes evidence) (no ticket) correlated

-- Soundness against concrete outgoing demands, assuming the leaves were
-- obtained from the selected program, not asserted by the producer.
def Covers (f : Site n) (s : Bool → Sem n) := ∀ b v, s b v → gamma (some (f b)) v

theorem concrete {g : Band n} {r : Pairs} {f t : Site n} {cs : Cert}
    {S T : Bool → Sem n} (l : Covers f S) (u : Covers t T) (ok : valid g r f t cs)
    (a b : Bool) (e : r a b) (v : Demand n) (h : sums (S a) (T b) v) :
    gamma (some g) v := by
  obtain ⟨x,y,p,q,rfl⟩ := h
  exact (order _ _).mp (replay ok a b e) _
    ⟨fun i c => addMono _ _ _ _ ((l a x p).1 i c) ((u b y q).1 i c),
     fun i c => addMono _ _ _ _ ((l a x p).2 i c) ((u b y q).2 i c)⟩

-- AI-8: narrowing the two leaf summaries and the feasible relation
-- preserves acceptance of the same certificate, including wildcard cells.
def Narrow (new old : Site n) := ∀ b, refines (some (new b)) (some (old b))

theorem narrowGroup {f f' : Site n} (l : Narrow f' f) (o : Option Bool) :
    refines (some (group f' o)) (some (group f o)) := by
  cases o with
  | some b => exact l b
  | none =>
    apply (altBest _ _ _).mpr
    have e (b : Bool) : refines (some (f' b)) (some (group f none)) := by
      have t := member (a := b) (p := none) f (.inl rfl)
      exact ⟨t.1.trans (l b).1,(l b).2.trans t.2⟩
    exact ⟨e true,e false⟩

theorem reuse {g : Band n} {r r' : Pairs} {f t f' t' : Site n} {cs : Cert}
    (ok : valid g r f t cs) (feasible : ∀ a b, r' a b → r a b)
    (l : Narrow f' f) (u : Narrow t' t) : valid g r' f' t' cs := by
  refine ⟨fun a b h => ok.1 a b (feasible a b h),?_⟩
  intro z m
  have p := narrowGroup l z.1
  have q := narrowGroup u z.2
  have h := ok.2 z m
  exact ⟨h.1.trans (fun i c => addMono _ _ _ _ (p.1 i c) (q.1 i c)),
    Below.trans (v := (seq (group f z.1) (group t z.2)).hi)
      (fun i c => addMono _ _ _ _ (p.2 i c) (q.2 i c)) h.2⟩

-- AI-3: precise source alternatives both cost one when identified.
-- Treating the old marginal bounds as independent includes zero and two.
def a : Demand 2 := fun i => if i.val = 0 then 1 else 0
def b : Demand 2 := fun i => if i.val = 0 then 0 else 1
def alias : Mat D 1 2 := fun _ _ => 1
def inputBox := alt (point a) (point b)
example : refines (some (point (act alias a))) (some ticket) ∧
    refines (some (point (act alias b))) (some ticket) ∧
    ¬ refines (some (estimate (A := alias) (B := alias)
        (fun _ _ _ => Nat.le_refl _) inputBox)) (some ticket) := by
  simp only [refines,Below]
  decide

-- Independent strategy: propose every feasible pair separately.
def splitPlan (r : Pairs) [DecidableRel r] : Cert :=
  [(true,true),(true,false),(false,true),(false,false)].filterMap fun (i,j) =>
    if r i j then some (some i,some j) else none

theorem splitComplete (g : Band n) (r : Pairs) [DecidableRel r] (f t : Site n) :
    valid g r f t (splitPlan r) ↔ respects g r f t := by
  refine ⟨replay,fun h => ⟨?_,?_⟩⟩
  · intro i j e
    refine ⟨(some i,some j),?_,.inr rfl,.inr rfl⟩
    apply List.mem_filterMap.mpr
    refine ⟨(i,j),by cases i <;> cases j <;> decide,?_⟩
    simp [e]
  · intro z m
    obtain ⟨⟨i,j⟩,_,p⟩ := List.mem_filterMap.mp m
    by_cases e : r i j
    · simp [e] at p
      subst z
      exact h i j e
    · simp [e] at p

#guard check ticket diagonal (yes ticket) (no ticket) (splitPlan diagonal)
#guard !check ticket independent (yes ticket) (no ticket) (splitPlan independent)

-- AI-6: the ungrounded rule "a claim is justified by another claim
-- in the same set" admits False. A finite derivation with a checked leaf
-- cannot manufacture its own evidence. No rule calls an analyzer.
def circular (claims : Prop → Prop) :=
  ∀ p, claims p → ∃ q, claims q ∧ (q → p)

example : ∃ claims, circular claims ∧ claims False :=
  ⟨fun p => p = False,fun p h => ⟨p,h,id⟩,rfl⟩

inductive ProofTree : Prop → Type where
  | leaf {p : Prop} : p → ProofTree p
  | step {p q : Prop} : ProofTree p → (p → q) → ProofTree q

theorem grounded {p : Prop} (t : ProofTree p) : p := by
  induction t with
  | leaf h => exact h
  | step _ f h => exact f h

-- AI-7: one cell, exclusive borrow and generation. The checker starts
-- with the caller's generation. Successful return invalidates the loan.
namespace Protocol
inductive Event where
  | borrow (gen : Nat)
  | release (gen : Nat)
  | write (gen : Nat)
  deriving DecidableEq

structure State where
  gen : Nat
  lent : Bool
  deriving DecidableEq, Repr

open Event
def step (s : State) : Event → Option State
  | borrow g => if g == s.gen && !s.lent then some ⟨g,true⟩ else none
  | release g => if g == s.gen && s.lent then some ⟨g+1,false⟩ else none
  | write g => if g == s.gen && !s.lent then some s else none

def run (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step s e).bind (fun v => run v es)

theorem append (s : State) (x y : List Event) :
    run s (x ++ y) = (run s x).bind (fun t => run t y) := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih =>
    simp only [List.cons_append,run]
    cases step s a <;> simp [ih]

theorem noWrite (g h : Nat) (xs : List Event) :
    run ⟨g,true⟩ (write h :: xs) = none := by simp [run,step]

theorem stale (g : Nat) (xs : List Event) :
    run ⟨g,false⟩ (borrow g :: release g :: borrow g :: xs) = none := by
  simp [run,step]

theorem orderMatters (g : Nat) :
    run ⟨g,false⟩ [borrow g, release g] = some ⟨g+1,false⟩ ∧
    run ⟨g,false⟩ [release g, borrow g] = none := by simp [run,step]

def returns (s : State) (xs : List Event) : Bool :=
  match run s xs with
  | some t => !t.lent
  | none => false

#guard !returns ⟨3,false⟩ [borrow 3]
#guard !returns ⟨3,false⟩ [borrow 3,borrow 3,release 3]
#guard returns ⟨3,false⟩ [borrow 3,release 3,write 4]
#guard !returns ⟨3,false⟩ [borrow 3,write 4,release 3]
end Protocol
end ResourceAI

namespace ResourceAI
variable {n : Nat}
def scale (q : D) (x : Band n) : Band n :=
  ⟨fun i => q * x.lo i,fun i => q * x.hi i,
    fun i c => mulMono _ _ _ _ (Nat.le_refl _) (x.ok i c)⟩
def scaled (q : D) (S : Sem n) : Sem n := fun w => ∃ a, S a ∧ w = fun i => q * a i

theorem scaleTight (q : D) {S : Sem n} {x : Band n} (h : Tight S x) :
    Tight (scaled q S) (scale q x) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨a,p,rfl⟩
    exact ⟨fun i c => mulMono _ _ _ _ (Nat.le_refl _) ((h.1 a p).1 i c),
           fun i c => mulMono _ _ _ _ (Nat.le_refl _) ((h.1 a p).2 i c)⟩
  · intro i c
    obtain ⟨v,p,e⟩ := h.2.1 i c
    exact ⟨_,⟨v,p,rfl⟩,congrArg (times (q.get c)) e⟩
  · intro i c
    obtain ⟨v,p,e⟩ := h.2.2 i c
    exact ⟨_,⟨v,p,rfl⟩,congrArg (times (q.get c)) e⟩

-- The feasible-pair relation must be fixed by the receiver. A proof
-- against a fabricated empty relation would be vacuous.
def impossible : Pairs := fun _ _ => False
instance : DecidableRel impossible := fun _ _ => inferInstanceAs (Decidable False)
#guard check ticket impossible (yes ticket) (yes ticket) []
#guard !check ticket diagonal (yes ticket) (yes ticket) []

namespace Protocol
-- A summary over all initial states includes failure (none). Omitting
-- failing paths would make an invalid implementation refine every spec.
abbrev Rel := State → Option State → Prop
def within (A B : Rel) := ∀ s v, A s v → B s v
def stepRel (xs : List Event) : Rel := fun s v => run s xs = v
def thenR (A B : Rel) : Rel := fun s v =>
  (A s none ∧ v = none) ∨ ∃ t, A s (some t) ∧ B t v

theorem exactTrace (xs ys : List Event) (s : State) (v : Option State) :
    stepRel (xs ++ ys) s v ↔ thenR (stepRel xs) (stepRel ys) s v := by
  unfold thenR stepRel
  rw [append]
  cases run s xs <;> simp [eq_comm]

theorem compose {A B C D : Rel} (a : within A B) (c : within C D) :
    within (thenR A C) (thenR B D) := by
  rintro s v (⟨h,rfl⟩|⟨t,h,k⟩)
  · exact Or.inl ⟨a _ _ h,rfl⟩
  · exact Or.inr ⟨t,a _ _ h,c _ _ k⟩

def safe (A : Rel) (s : State) := ∀ v, A s v → ∃ t, v = some t ∧ t.lent = false

theorem exchange {A B : Rel} (e : within A B) {s : State} (ok : safe B s) :
    safe A s := fun v h => ok v (e _ _ h)
end Protocol
end ResourceAI
