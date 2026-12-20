import Candidate.Sigma

/-! R4.6c. Untyped parallel reduction. The switch enables the pair
    computation independently of beta. No access to typing or to WF. -/
namespace Yuta.Pilot.RawEq
open Expr

def two (x y : Expr) : Sub
  | 0 => y
  | 1 => x
  | i+2 => .var i

theorem pairSub (e x y : Expr) : openPair e x y = subst (two x y) e := by
  unfold openPair instantiate
  rw [subst_subst]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => exact instantiate_shift x y
  | _+2 => rfl

theorem renamePair (ρ : Ren) (e x y : Expr) :
    rename ρ (openPair e x y) =
    openPair (rename (upRen (upRen ρ)) e) (rename ρ x) (rename ρ y) := by
  rw [pairSub,pairSub,rename_subst,subst_rename]
  congr 1
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

theorem substPair (σ : Sub) (e x y : Expr) :
    subst σ (openPair e x y) =
    openPair (subst (upSub (upSub σ)) e) (subst σ x) (subst σ y) := by
  rw [pairSub,pairSub,subst_subst,subst_subst]
  congr 1
  funext i
  match i with
  | 0 | 1 => rfl
  | i+2 => exact (show openPair (liftTwo (σ i)) (subst σ x) (subst σ y) = σ i from
      openLift _ _ _).symm.trans (pairSub _ _ _)

inductive Par (s : Bool) : Expr → Expr → Prop where
  | sort : Par s (.sort u) (.sort u)
  | var : Par s (.var i) (.var i)
  | const : Par s (.const c) (.const c)
  | pi : Par s a a' → Par s t t' → Par s (.pi k b a t) (.pi k b a' t')
  | lam : Par s a a' → Par s t t' → Par s (.lam b a t) (.lam b a' t')
  | app : Par s f f' → Par s x x' → Par s (.app f x) (.app f' x')
  | sigma : Par s a a' → Par s t t' → Par s (.sigma b d a t) (.sigma b d a' t')
  | pair : Par s a a' → Par s x x' → Par s y y' → Par s (.pair a x y) (.pair a' x' y')
  | unpack : Par s x x' → Par s t t' → Par s (.unpack x t) (.unpack x' t')
  | letE : Par s x x' → Par s t t' → Par s (.letE b x t) (.letE b x' t')
  | beta : Par s t t' → Par s x x' → Par s (.app (.lam b a t) x) (instantiate t' x')
  | split : s = true → Par s x x' → Par s y y' → Par s t t' →
      Par s (.unpack (.pair a x y) t) (openPair t' x' y')

variable {s : Bool} {a b c d e f x y z t u v : Expr} {σ τ : Sub}

theorem Par.refl (e : Expr) : Par s e e := by
  induction e <;> constructor <;> assumption

theorem Par.ren (p : Par s a b) (ρ : Ren) : Par s (rename ρ a) (rename ρ b) := by
  induction p generalizing ρ with
  | beta _ _ l r => rw [rename_open]; exact .beta (l _) (r _)
  | split h _ _ _ l r q => rw [renamePair]; exact .split h (l _) (r _) (q _)
  | _ => simp only [rename]; constructor <;> solve | apply_assumption

theorem lift (h : ∀ i, Par s (σ i) (τ i)) (i : Nat) : Par s (upSub σ i) (upSub τ i) := by
  cases i with
  | zero => exact .var
  | succ i => exact (h i).ren Nat.succ

theorem Par.sub (p : Par s a b) (h : ∀ i, Par s (σ i) (τ i)) :
    Par s (subst σ a) (subst τ b) := by
  induction p generalizing σ τ with
  | var => exact h _
  | sort => exact .sort
  | const => exact .const
  | pi _ _ l r => exact .pi (l h) (r (lift h))
  | lam _ _ l r => exact .lam (l h) (r (lift h))
  | app _ _ l r => exact .app (l h) (r h)
  | sigma _ _ l r => exact .sigma (l h) (r (lift h))
  | pair _ _ _ l r q => exact .pair (l h) (r h) (q h)
  | unpack _ _ l r => exact .unpack (l h) (r (lift (lift h)))
  | letE _ _ l r => exact .letE (l h) (r (lift h))
  | beta _ _ l r => rw [subst_instantiate]; exact .beta (l (lift h)) (r h)
  | split ok _ _ _ l r q =>
    rw [substPair]; exact .split ok (l h) (r h) (q (lift (lift h)))

theorem Par.plug (p : Par s t u) (q : Par s x y) :
    Par s (instantiate t x) (instantiate u y) := by
  apply p.sub
  intro i
  cases i
  · exact q
  · exact .var

theorem Par.plugTwo (p : Par s t u) (q : Par s x y) (r : Par s a b) :
    Par s (openPair t x a) (openPair u y b) := by
  rw [pairSub,pairSub]
  apply p.sub
  intro i
  match i with
  | 0 => exact r
  | 1 => exact q
  | _+2 => exact .var

-- The two overlaps are contracting an application vs descending into
-- its lambda, and splitting a pair vs descending into its fields.
theorem diamond (p : Par s a b) (q : Par s a c) : ∃ z, Par s b z ∧ Par s c z := by
  induction p generalizing c with
  | sort | var | const => exact ⟨_,q,.refl _⟩
  | pi _ _ l r | lam _ _ l r | sigma _ _ l r | letE _ _ l r =>
    cases q
    obtain ⟨_,i,j⟩ := l (by assumption)
    obtain ⟨_,k,m⟩ := r (by assumption)
    exact ⟨_,by constructor <;> first | exact i | exact k,by constructor <;> assumption⟩
  | pair _ _ _ l r w =>
    cases q with
    | pair h x y =>
      obtain ⟨_,i,j⟩ := l h
      obtain ⟨_,k,m⟩ := r x
      obtain ⟨_,n,o⟩ := w y
      exact ⟨_,.pair i k n,.pair j m o⟩
  | app lf _ l r =>
    cases q with
    | app f x =>
      obtain ⟨_,i,j⟩ := l f
      obtain ⟨_,k,m⟩ := r x
      exact ⟨_,.app i k,.app j m⟩
    | beta t x =>
      cases lf
      obtain ⟨_,i,j⟩ := l (.lam (.refl _) t)
      obtain ⟨_,k,m⟩ := r x
      cases j with
      | lam _ n =>
        cases i with
        | lam _ o => exact ⟨_,.beta o k,n.plug m⟩
  | beta _ _ l r =>
    cases q with
    | beta t x =>
      obtain ⟨_,i,j⟩ := l t
      obtain ⟨_,k,m⟩ := r x
      exact ⟨_,i.plug k,j.plug m⟩
    | app f x =>
      cases f with
      | lam _ t =>
        obtain ⟨_,i,j⟩ := l t
        obtain ⟨_,k,m⟩ := r x
        exact ⟨_,i.plug k,.beta j m⟩
  | unpack lf _ l r =>
    cases q with
    | unpack x t =>
      obtain ⟨_,i,j⟩ := l x
      obtain ⟨_,k,m⟩ := r t
      exact ⟨_,.unpack i k,.unpack j m⟩
    | split ok x y t =>
      cases lf
      obtain ⟨_,i,j⟩ := l (.pair (.refl _) x y)
      obtain ⟨_,k,m⟩ := r t
      cases j with
      | pair _ n o =>
        cases i with
        | pair _ a b => exact ⟨_,.split ok a b k,m.plugTwo n o⟩
  | split ok _ _ _ l r w =>
    cases q with
    | split _ x y t =>
      obtain ⟨_,i,j⟩ := l x
      obtain ⟨_,k,m⟩ := r y
      obtain ⟨_,n,o⟩ := w t
      exact ⟨_,n.plugTwo i k,o.plugTwo j m⟩
    | unpack f t =>
      cases f with
      | pair _ x y =>
        obtain ⟨_,i,j⟩ := l x
        obtain ⟨_,k,m⟩ := r y
        obtain ⟨_,n,o⟩ := w t
        exact ⟨_,n.plugTwo i k,.split ok j m o⟩

inductive Path (s : Bool) : Expr → Expr → Prop where
  | refl {a : Expr} : Path s a a
  | step {a b c : Expr} : Par s a b → Path s b c → Path s a c

theorem Path.trans (p : Path s a b) (q : Path s b c) : Path s a c := by
  induction p with
  | refl => exact q
  | step h _ ih => exact .step h (ih q)

theorem strip (p : Path s a b) (q : Par s a c) : ∃ z, Par s b z ∧ Path s c z := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | step h _ ih =>
    obtain ⟨_,i,j⟩ := diamond h q
    obtain ⟨_,k,m⟩ := ih i
    exact ⟨_,k,.step j m⟩

theorem confluence (p : Path s a b) (q : Path s a c) : ∃ z, Path s b z ∧ Path s c z := by
  induction q generalizing b with
  | refl => exact ⟨_,.refl,p⟩
  | step h _ ih =>
    obtain ⟨_,i,j⟩ := strip p h
    obtain ⟨_,k,m⟩ := ih j
    exact ⟨_,.step i k,m⟩

def Conv (s : Bool) (a b : Expr) := ∃ z, Path s a z ∧ Path s b z

theorem Conv.refl (a : Expr) : Conv s a a := ⟨_,.refl,.refl⟩
theorem Conv.symm (p : Conv s a b) : Conv s b a := by
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,r,l⟩
theorem Conv.trans (p : Conv s a b) (q : Conv s b c) : Conv s a c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,i,j⟩ := q
  obtain ⟨_,k,m⟩ := confluence r i
  exact ⟨_,l.trans k,j.trans m⟩

theorem Par.conv (p : Par s a b) : Conv s a b := ⟨_,.step p .refl,.refl⟩

theorem Path.map (p : Path s a b) (F : Expr → Expr)
    (h : ∀ {x y}, Par s x y → Par s (F x) (F y)) : Path s (F a) (F b) := by
  induction p with
  | refl => exact .refl
  | step w _ ih => exact .step (h w) ih

theorem Conv.map (p : Conv s a b) (F : Expr → Expr)
    (h : ∀ {x y}, Par s x y → Par s (F x) (F y)) : Conv s (F a) (F b) := by
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,l.map F h,r.map F h⟩

theorem Conv.sub (p : Conv s a b) (σ : Sub) : Conv s (subst σ a) (subst σ b) :=
  p.map _ fun h => h.sub (fun _ => .refl _)

theorem Conv.ren (p : Conv s a b) (ρ : Ren) : Conv s (rename ρ a) (rename ρ b) :=
  p.map _ fun h => h.ren ρ

theorem Conv.binary (p : Conv s a b) (q : Conv s c d) (F : Expr → Expr → Expr)
    (h : ∀ {x y z w}, Par s x y → Par s z w → Par s (F x z) (F y w)) :
    Conv s (F a c) (F b d) :=
  (p.map (fun x => F x c) (fun i => h i (.refl _))).trans
    (q.map (F b) (fun j => h (.refl _) j))

theorem Conv.pi (p : Conv s a b) (q : Conv s c d) :
    Conv s (.pi k param a c) (.pi k param b d) := p.binary q _ Par.pi
theorem Conv.lam (p : Conv s a b) (q : Conv s c d) :
    Conv s (.lam param a c) (.lam param b d) := p.binary q _ Par.lam
theorem Conv.app (p : Conv s a b) (q : Conv s c d) :
    Conv s (.app a c) (.app b d) := p.binary q _ Par.app
theorem Conv.sigma (p : Conv s a b) (q : Conv s c d) :
    Conv s (.sigma l r a c) (.sigma l r b d) := p.binary q _ Par.sigma
theorem Conv.unpack (p : Conv s a b) (q : Conv s c d) :
    Conv s (.unpack a c) (.unpack b d) := p.binary q _ Par.unpack
theorem Conv.letE (p : Conv s a b) (q : Conv s c d) :
    Conv s (.letE param a c) (.letE param b d) := p.binary q _ Par.letE
theorem Conv.pair (p : Conv s a b) (q : Conv s c d) (r : Conv s x y) :
    Conv s (.pair a c x) (.pair b d y) :=
  (p.map (fun z => .pair z c x) (fun i => .pair i (.refl _) (.refl _))).trans
    (q.binary r (.pair b) (fun i j => .pair (.refl _) i j))

theorem Conv.beta : Conv s (.app (.lam param a t) x) (instantiate t x) :=
  (Par.beta (.refl _) (.refl _)).conv
theorem Conv.split : Conv true (.unpack (.pair a x y) t) (openPair t x y) :=
  (Par.split rfl (.refl _) (.refl _) (.refl _)).conv

theorem upConv (h : ∀ i, Conv s (σ i) (τ i)) (i : Nat) : Conv s (upSub σ i) (upSub τ i) := by
  cases i with
  | zero => exact .refl _
  | succ i => exact (h i).ren Nat.succ

theorem Conv.images (e : Expr) (h : ∀ i, Conv s (σ i) (τ i)) :
    Conv s (subst σ e) (subst τ e) := by
  induction e generalizing σ τ with
  | var => exact h _
  | sort | const => exact .refl _
  | pi _ _ _ _ i j => exact .pi (i h) (j (upConv h))
  | lam _ _ _ i j => exact .lam (i h) (j (upConv h))
  | app _ _ i j => exact .app (i h) (j h)
  | sigma _ _ _ _ i j => exact .sigma (i h) (j (upConv h))
  | pair _ _ _ i j k => exact .pair (i h) (j h) (k h)
  | unpack _ _ i j => exact .unpack (i h) (j (upConv (upConv h)))
  | letE _ _ _ i j => exact .letE (i h) (j (upConv h))

theorem Conv.simultaneous (p : Conv s a b) (h : ∀ i, Conv s (σ i) (τ i)) :
    Conv s (subst σ a) (subst τ b) := (p.sub σ).trans (images b h)

-- The parallel presentation adds no equations beyond the generated congruence.
structure Laws (enabled : Bool) (R : Expr → Expr → Prop) : Prop where
  eqv : Equivalence R
  pi : ∀ {a b c d k p}, R a b → R c d → R (.pi k p a c) (.pi k p b d)
  lam : ∀ {a b c d p}, R a b → R c d → R (.lam p a c) (.lam p b d)
  app : ∀ {a b c d}, R a b → R c d → R (.app a c) (.app b d)
  sigma : ∀ {a b c d p q}, R a b → R c d → R (.sigma p q a c) (.sigma p q b d)
  pair : ∀ {a b c d x y}, R a b → R c d → R x y → R (.pair a c x) (.pair b d y)
  unpack : ∀ {a b c d}, R a b → R c d → R (.unpack a c) (.unpack b d)
  letE : ∀ {a b c d p}, R a b → R c d → R (.letE p a c) (.letE p b d)
  beta : ∀ {p a t x}, R (.app (.lam p a t) x) (instantiate t x)
  split : ∀ {a x y t}, enabled = true → R (.unpack (.pair a x y) t) (openPair t x y)

theorem laws (s : Bool) : Laws s (Conv s) where
  eqv := ⟨Conv.refl,Conv.symm,Conv.trans⟩
  pi := Conv.pi
  lam := Conv.lam
  app := Conv.app
  sigma := Conv.sigma
  pair := Conv.pair
  unpack := Conv.unpack
  letE := Conv.letE
  beta := Conv.beta
  split := by intro _ _ _ _ h; subst s; exact Conv.split

theorem least {R : Expr → Expr → Prop} (h : Laws s R) (p : Conv s a b) : R a b := by
  have singleStep {i j} (q : Par s i j) : R i j := by
    induction q with
    | sort | const | var => exact h.eqv.refl _
    | pi _ _ l r => exact h.pi l r
    | lam _ _ l r => exact h.lam l r
    | app _ _ l r => exact h.app l r
    | sigma _ _ l r => exact h.sigma l r
    | pair _ _ _ l r w => exact h.pair l r w
    | unpack _ _ l r => exact h.unpack l r
    | letE _ _ l r => exact h.letE l r
    | beta _ _ l r => exact h.eqv.trans (h.app (h.lam (h.eqv.refl _) l) r) h.beta
    | split ok _ _ _ l r w =>
      exact h.eqv.trans (h.unpack (h.pair (h.eqv.refl _) l r) w) (h.split ok)
  have steps {i j} (q : Path s i j) : R i j := by
    induction q with
    | refl => exact h.eqv.refl _
    | step w _ ih => exact h.eqv.trans (singleStep w) ih
  obtain ⟨_,l,r⟩ := p
  exact h.eqv.trans (steps l) (h.eqv.symm (steps r))

theorem Path.piView (p : Path s (.pi k param a t) z) :
    ∃ x y, z = .pi k param x y ∧ Path s a x ∧ Path s t y := by
  generalize eq : Expr.pi k param a t = e at p
  induction p generalizing a t with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | step h _ ih =>
    subst_vars
    cases h with
    | pi i j =>
      obtain ⟨_,_,w,l,r⟩ := ih rfl
      exact ⟨_,_,w,.step i l,.step j r⟩

theorem Path.sigmaView (p : Path s (.sigma l r a t) z) :
    ∃ x y, z = .sigma l r x y ∧ Path s a x ∧ Path s t y := by
  generalize eq : Expr.sigma l r a t = e at p
  induction p generalizing a t with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | step h _ ih =>
    subst_vars
    cases h with
    | sigma i j =>
      obtain ⟨_,_,w,m,n⟩ := ih rfl
      exact ⟨_,_,w,.step i m,.step j n⟩

theorem Conv.piInv (p : Conv s (.pi k param a t) (.pi k' param' b u)) :
    k = k' ∧ param = param' ∧ Conv s a b ∧ Conv s t u := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,_,rfl,i,j⟩ := l.piView
  obtain ⟨_,_,eq,m,n⟩ := r.piView
  cases eq
  exact ⟨rfl,rfl,⟨_,i,m⟩,⟨_,j,n⟩⟩

theorem Conv.sigmaInv (p : Conv s (.sigma l r a t) (.sigma l' r' b u)) :
    l = l' ∧ r = r' ∧ Conv s a b ∧ Conv s t u := by
  obtain ⟨_,i,j⟩ := p
  obtain ⟨_,_,rfl,m,n⟩ := i.sigmaView
  obtain ⟨_,_,eq,h,k⟩ := j.sigmaView
  cases eq
  exact ⟨rfl,rfl,⟨_,m,h⟩,⟨_,n,k⟩⟩

theorem piNotSigma : ¬ Conv s (.pi k param a t) (.sigma l r b u) := by
  rintro ⟨_,i,j⟩
  obtain ⟨_,_,rfl,_⟩ := i.piView
  obtain ⟨_,_,eq,_⟩ := j.sigmaView
  contradiction

-- Observable outer constructors. An application headed by an opaque
-- variable or constant retains its name even with many arguments.
inductive Key where
  | sort (level : Universe)
  | pi (k : Usage) (p : Binder)
  | sigma (p q : Binder)
  | lam (p : Binder)
  | pair
  | letE (p : Binder)
  | param (i arity : Nat)
  | name (c : String) (arity : Nat)

def push : Option Key → Option Key
  | some (.param i n) => some (.param i (n+1))
  | some (.name c n) => some (.name c (n+1))
  | _ => none

def key : Expr → Option Key
  | .sort u => some (.sort u)
  | .pi k b .. => some (.pi k b)
  | .sigma b d .. => some (.sigma b d)
  | .lam b .. => some (.lam b)
  | .pair .. => some .pair
  | .letE b .. => some (.letE b)
  | .var i => some (.param i 0)
  | .const c => some (.name c 0)
  | .app f _ => push (key f)
  | .unpack .. => none

theorem Par.keyStable (p : Par s a b) (h : key a = some K) : key b = some K := by
  induction p generalizing K with
  | @app f _ _ _ _ _ ih _ =>
    simp only [key] at h ⊢
    cases eq : key f with
    | none => rw [eq] at h; contradiction
    | some k => rw [ih eq,← eq]; exact h
  | beta | unpack | split => contradiction
  | _ => exact h

theorem Path.keyStable (p : Path s a b) (h : key a = some K) : key b = some K := by
  induction p with
  | refl => exact h
  | step p _ ih => exact ih (p.keyStable h)

theorem Conv.keys (p : Conv s a b) (h : key a = some K) (q : key b = some L) : K = L := by
  obtain ⟨_,l,r⟩ := p
  exact Option.some.inj ((l.keyStable h).symm.trans (r.keyStable q))

-- Injectivity of application applies here only to a rigid variable head.
theorem Path.atVar (p : Path s (.app (.var i) a) z) :
    ∃ x, z = .app (.var i) x ∧ Path s a x := by
  generalize eq : Expr.app (.var i) a = e at p
  induction p generalizing a with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step h _ ih =>
    subst_vars
    cases h with
    | app f x =>
      cases f
      obtain ⟨_,w,l⟩ := ih rfl
      exact ⟨_,w,.step x l⟩

theorem Conv.atVar (p : Conv s (.app (.var i) a) (.app (.var j) b)) :
    i = j ∧ Conv s a b := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,rfl,u⟩ := l.atVar
  obtain ⟨_,eq,v⟩ := r.atVar
  cases eq
  exact ⟨rfl,_,u,v⟩

theorem Conv.vars (p : Conv s (.var i) (.var j)) : i = j :=
  (Key.param.inj (p.keys (K := .param i 0) (L := .param j 0) rfl rfl)).1

theorem Conv.sorts (p : Conv s (.sort i) (.sort j)) : i = j :=
  Key.sort.inj (p.keys (K := .sort i) (L := .sort j) rfl rfl)

theorem fromHead (p : Head a b) : Conv s a b := by
  induction p with
  | beta => exact .beta
  | left _ ih => exact .app ih (.refl _)

end Yuta.Pilot.RawEq
