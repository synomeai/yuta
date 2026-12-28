import Std

/-! A symbolic rereader for the simply typed lambda calculus with products
and Boolean inputs. The two judgements below contain no machine states. -/
namespace Right.Model6

inductive Ty where
  | bit
  | prod (a b : Ty)
  | arr (a b : Ty)
  deriving DecidableEq, Repr

inductive Term where
  | var (i : Nat)
  | input (i : Nat)
  | lit (b : Bool)
  | lam (a : Ty) (body : Term)
  | app (f x : Term)
  | letE (x body : Term)
  | pair (x y : Term)
  | fst (x : Term)
  | snd (x : Term)
  | cases (t l r : Term)
  deriving DecidableEq, Repr

def infer (Γ : List Ty) : Term → Option Ty
  | .var i => Γ[i]?
  | .input _ | .lit _ => some .bit
  | .lam a e => .arr a <$> infer (a :: Γ) e
  | .app f x => do
      let .arr a b ← infer Γ f | none
      if infer Γ x = some a then some b else none
  | .letE x e => do infer ((← infer Γ x) :: Γ) e
  | .pair x y => do return .prod (← infer Γ x) (← infer Γ y)
  | .fst x => do
      let .prod a _ ← infer Γ x | none
      return a
  | .snd x => do
      let .prod _ b ← infer Γ x | none
      return b
  | .cases t l r => do
      let a ← infer Γ l
      if infer Γ t = some .bit ∧ infer Γ r = some a then some a else none

abbrev Facts := List (Nat × Bool)
inductive Val where
  | bit (b : Bool)
  | input (i : Nat)
  | pair (x y : Val)
  | clos (a : Ty) (body : Term) (env : List Val)

inductive Knows (Δ : Facts) : Val → Bool → Prop where
  | lit : Knows Δ (.bit b) b
  | given : Δ.lookup i = some b → Knows Δ (.input i) b

inductive Reading (Δ : Facts) : List Val → Term → Val → Prop where
  | var : ρ[i]? = some v → Reading Δ ρ (.var i) v
  | input : Reading Δ ρ (.input i) (.input i)
  | lit : Reading Δ ρ (.lit b) (.bit b)
  | lam : Reading Δ ρ (.lam a e) (.clos a e ρ)
  | app : Reading Δ ρ f (.clos a body σ) → Reading Δ ρ x u →
      Reading Δ (u :: σ) body v → Reading Δ ρ (.app f x) v
  | letE : Reading Δ ρ x u → Reading Δ (u :: ρ) e v → Reading Δ ρ (.letE x e) v
  | pair : Reading Δ ρ x u → Reading Δ ρ y v → Reading Δ ρ (.pair x y) (.pair u v)
  | fst : Reading Δ ρ x (.pair u v) → Reading Δ ρ (.fst x) u
  | snd : Reading Δ ρ x (.pair u v) → Reading Δ ρ (.snd x) v
  | cases : Reading Δ ρ t w → Knows Δ w b → Reading Δ ρ (if b then r else l) v →
      Reading Δ ρ (.cases t l r) v

inductive Tree where
  | lit (b : Bool)
  | fork (i : Nat) (l r : Tree)

inductive Branch (Δ : Facts) : Tree → Bool → Prop where
  | lit : Branch Δ (.lit b) b
  | fork : Δ.lookup i = some b → Branch Δ (if b then r else l) v →
      Branch Δ (.fork i l r) v

inductive Verified (e : Term) (k : Tree) : Facts → Prop where
  | leaf : Reading Δ [] e v → Knows Δ v b → Branch Δ k b → Verified e k Δ
  | split (i : Nat) : Verified e k ((i,false) :: Δ) → Verified e k ((i,true) :: Δ) →
      Verified e k Δ

structure Derivation (e : Term) (k : Tree) : Prop where
  typed : infer [] e = some .bit
  proof : Verified e k []

/- Executable machine. A reference is an index into an append-only list.
A retry may keep the entire table from the preceding attempt. -/
inductive Code where
  | bit (b : Bool)
  | input (i : Nat)
  | pair (x y : Code)
  | ref (i : Nat)
  deriving DecidableEq

abbrev Entry := Ty × Term × List Code
abbrev Table := List Entry

def intern (w : Entry) (T : Table) : Nat × Table :=
  if w ∈ T then (T.idxOf w,T) else (T.length,T ++ [w])

def Extends (T U : Table) := ∀ ⦃i : Nat⦄ ⦃w : Entry⦄, T[i]? = some w → U[i]? = some w

theorem internSpec (w : Entry) (T : Table) :
    Extends T (intern w T).2 ∧ (intern w T).2[(intern w T).1]? = some w := by
  unfold intern
  split
  · rename_i h
    exact ⟨fun _ _ e => e, by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h), List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)]⟩
  · constructor
    · intro i x h
      change (T ++ [w])[i]? = some x
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]
    · simp

mutual
  inductive Dec (T : Table) : Code → Val → Prop where
    | bit : Dec T (.bit b) (.bit b)
    | input : Dec T (.input i) (.input i)
    | pair : Dec T x u → Dec T y v → Dec T (.pair x y) (.pair u v)
    | ref : T[i]? = some (a,e,ρ) → Env T ρ σ → Dec T (.ref i) (.clos a e σ)
  inductive Env (T : Table) : List Code → List Val → Prop where
    | nil : Env T [] []
    | cons : Dec T x v → Env T ρ σ → Env T (x :: ρ) (v :: σ)
end

section
variable {T U W : Table} {x y : Code} {v : Val} {ρ : List Code} {σ : List Val}
  {i n : Nat} {Δ : Facts} {e : Term} {k : Tree} {b : Bool}

theorem Dec.mono (h : Dec T x v) (g : Extends T U) : Dec U x v := by
  induction h using Dec.rec (motive_2 := fun ρ σ _ => Env U ρ σ) with
  | bit => exact .bit
  | input => exact .input
  | pair _ _ a b => exact .pair a b
  | ref a _ b => exact .ref (g a) b
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b

theorem Env.mono (h : Env T ρ σ) (g : Extends T U) : Env U ρ σ := by
  induction ρ generalizing σ with
  | nil => cases h; exact .nil
  | cons _ _ ih => cases h with | cons a b => exact .cons (a.mono g) (ih b)

theorem Env.get (env : Env T ρ σ) (h : ρ[i]? = some x) :
    ∃ v, Dec T x v ∧ σ[i]? = some v := by
  induction ρ generalizing i σ with
  | nil => simp at h
  | cons _ _ ih =>
    cases env with | cons a rest =>
    cases i with
    | zero => simp at h; subst x; exact ⟨_,a,rfl⟩
    | succ i => simp only [List.getElem?_cons_succ] at h ⊢; exact ih rest h

inductive Result (α : Type) where
  | ok (x : α) (T : Table)
  | ask (i : Nat) (T : Table)
  | fail

def Result.next (r : Result α) (f : α → Table → Result β) : Result β :=
  match r with
  | .ok x T => f x T
  | .ask i T => .ask i T
  | .fail => .fail

theorem next_ok {r : Result α} {f : α → Table → Result β} {z : β}
    (h : r.next f = .ok z U) : ∃ x T, r = .ok x T ∧ f x T = .ok z U := by
  cases r <;> simp_all [Result.next]
  exact ⟨_,_,⟨rfl,rfl⟩,h⟩

def force (Δ : Facts) (x : Code) (T : Table) : Result Bool :=
  match x with
  | .bit b => .ok b T
  | .input i => match Δ.lookup i with
    | some b => .ok b T
    | none => .ask i T
  | _ => .fail

theorem force_ok (d : Dec T x v) (h : force Δ x T = .ok b U) :
    U = T ∧ Knows Δ v b := by
  cases d <;> simp [force] at h
  · exact ⟨h.2.symm,h.1 ▸ .lit⟩
  · split at h <;> cases h
    exact ⟨rfl,.given ‹_›⟩

def run (Δ : Facts) : Nat → List Code → Term → Table → Result Code
  | 0, _, _, _ => .fail
  | n+1, ρ, e, T =>
    match e with
    | .var i => match ρ[i]? with
      | some x => .ok x T
      | none => .fail
    | .input i => .ok (.input i) T
    | .lit b => .ok (.bit b) T
    | .lam a body =>
      let p := intern (a,body,ρ) T
      .ok (.ref p.1) p.2
    | .app f x =>
      (run Δ n ρ f T).next fun fn M =>
      (run Δ n ρ x M).next fun u N =>
        match fn with
        | .ref i => match N[i]? with
          | some (_,body,σ) => run Δ n (u :: σ) body N
          | none => .fail
        | _ => .fail
    | .letE x body =>
      (run Δ n ρ x T).next fun u M => run Δ n (u :: ρ) body M
    | .pair x y =>
      (run Δ n ρ x T).next fun u M =>
      (run Δ n ρ y M).next fun w N => .ok (.pair u w) N
    | .fst x => (run Δ n ρ x T).next fun u M =>
      match u with | .pair a _ => .ok a M | _ => .fail
    | .snd x => (run Δ n ρ x T).next fun u M =>
      match u with | .pair _ a => .ok a M | _ => .fail
    | .cases t l r =>
      (run Δ n ρ t T).next fun u M =>
      (force Δ u M).next fun b N => run Δ n ρ (if b then r else l) N

theorem Extends.trans (g : Extends T U) (h : Extends U W) : Extends T W :=
  fun _ _ e => h (g e)

theorem extract (env : Env T ρ σ) (ok : run Δ n ρ e T = .ok x U) :
    Extends T U ∧ ∃ v, Dec U x v ∧ Reading Δ σ e v := by
  induction n generalizing T U ρ σ e x with
  | zero => cases ok
  | succ n ih =>
    cases e <;> simp only [run] at ok
    case var i =>
      split at ok <;> cases ok
      obtain ⟨v,d,h⟩ := env.get ‹_›
      exact ⟨fun _ _ h => h,_,d,.var h⟩
    case input => cases ok; exact ⟨fun _ _ h => h,_,.input,.input⟩
    case lit => cases ok; exact ⟨fun _ _ h => h,_,.bit,.lit⟩
    case lam a body =>
      cases ok
      obtain ⟨g,h⟩ := internSpec (a,body,ρ) T
      exact ⟨g,_,.ref h (env.mono g),.lam⟩
    case app =>
      obtain ⟨fn,M,p,q⟩ := next_ok ok
      obtain ⟨g,_,df,rf⟩ := ih env p
      obtain ⟨u,N,s,t⟩ := next_ok q
      obtain ⟨h,_,du,ru⟩ := ih (env.mono g) s
      cases df.mono h with
      | ref key captured =>
        simp only [key] at t
        obtain ⟨j,v,d,r⟩ := ih (.cons du captured) t
        exact ⟨g.trans (h.trans j),v,d,.app rf ru r⟩
      | _ => cases t
    case letE =>
      obtain ⟨u,M,p,q⟩ := next_ok ok
      obtain ⟨g,_,du,ru⟩ := ih env p
      obtain ⟨h,v,d,r⟩ := ih (.cons du (env.mono g)) q
      exact ⟨g.trans h,v,d,.letE ru r⟩
    case pair =>
      obtain ⟨u,M,p,q⟩ := next_ok ok
      obtain ⟨g,_,du,ru⟩ := ih env p
      obtain ⟨w,N,s,t⟩ := next_ok q
      obtain ⟨h,_,dw,rw⟩ := ih (env.mono g) s
      cases t
      exact ⟨g.trans h,_,.pair (du.mono h) dw,.pair ru rw⟩
    case fst =>
      obtain ⟨u,M,p,q⟩ := next_ok ok
      obtain ⟨g,_,du,ru⟩ := ih env p
      cases du with
      | pair a _ => cases q; exact ⟨g,_,a,.fst ru⟩
      | _ => cases q
    case snd =>
      obtain ⟨u,M,p,q⟩ := next_ok ok
      obtain ⟨g,_,du,ru⟩ := ih env p
      cases du with
      | pair _ a => cases q; exact ⟨g,_,a,.snd ru⟩
      | _ => cases q
    case cases =>
      obtain ⟨u,M,p,q⟩ := next_ok ok
      obtain ⟨g,_,du,ru⟩ := ih env p
      obtain ⟨b,N,s,t⟩ := next_ok q
      obtain ⟨rfl,h⟩ := force_ok du s
      obtain ⟨j,v,d,r⟩ := ih (env.mono g) t
      exact ⟨g.trans j,v,d,.cases ru h r⟩

def trace (Δ : Facts) (T : Table) : Tree → Result Bool
  | .lit b => .ok b T
  | .fork i l r =>
    match Δ.lookup i with
    | none => .ask i T
    | some true => trace Δ T r
    | some false => trace Δ T l

theorem trace_ok (ok : trace Δ T k = .ok b U) : Branch Δ k b := by
  induction k with
  | lit => cases ok; exact .lit
  | fork i l r hl hr =>
    simp only [trace] at ok
    split at ok
    · cases ok
    · exact .fork (b := true) ‹_› (hr ok)
    · exact .fork (b := false) ‹_› (hl ok)

def trial (n : Nat) (e : Term) (k : Tree) (Δ : Facts) (T : Table) : Result Bool :=
  (run Δ n [] e T).next fun x M =>
  (force Δ x M).next fun b N =>
  (trace Δ N k).next fun c U => .ok (b == c) U

theorem trial_ok (ok : trial n e k Δ T = .ok true U) : Verified e k Δ := by
  obtain ⟨x,M,p,q⟩ := next_ok ok
  obtain ⟨_,_,d,r⟩ := extract .nil p
  obtain ⟨b,N,s,t⟩ := next_ok q
  obtain ⟨_,h⟩ := force_ok d s
  obtain ⟨c,W,u,j⟩ := next_ok t
  simp at j
  exact .leaf r h (j.1.symm ▸ trace_ok u)

def solve (n : Nat) (e : Term) (k : Tree) : Nat → Facts → Table → Bool
  | 0, _, _ => false
  | m+1, Δ, T =>
    match trial n e k Δ T with
    | .fail => false
    | .ok b _ => b
    | .ask i U =>
      solve n e k m ((i,false) :: Δ) U && solve n e k m ((i,true) :: Δ) U

def accept (n m : Nat) (e : Term) (k : Tree) :=
  infer [] e == some Ty.bit && solve n e k m [] []

theorem solve_ok {m : Nat} (ok : solve n e k m Δ T = true) : Verified e k Δ := by
  induction m generalizing Δ T with
  | zero => cases ok
  | succ m ih =>
    rw [solve] at ok
    split at ok
    · cases ok
    · subst_vars; exact trial_ok ‹_›
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact .split _ (ih a) (ih b)

theorem accept_derivation {m : Nat} (ok : accept n m e k = true) : Derivation e k :=
  ⟨eq_of_beq (Bool.and_eq_true_iff.mp ok).1,solve_ok (Bool.and_eq_true_iff.mp ok).2⟩

/- Concrete evaluation has no lookup table or facts. -/
abbrev Inputs := Nat → Bool
def Respects (δ : Inputs) (Δ : Facts) :=
  ∀ ⦃i b⦄, Δ.lookup i = some b → δ i = b

def ground (δ : Inputs) : Val → Val
  | .bit b => .bit b
  | .input i => .bit (δ i)
  | .pair x y => .pair (ground δ x) (ground δ y)
  | .clos a e ρ => .clos a e (ρ.map (ground δ))

def eval (δ : Inputs) : Nat → List Val → Term → Option Val
  | 0, _, _ => none
  | n+1, ρ, e =>
    match e with
    | .var i => ρ[i]?
    | .input i => some (.bit (δ i))
    | .lit b => some (.bit b)
    | .lam a body => some (.clos a body ρ)
    | .app f x => do
      let .clos _ body σ ← eval δ n ρ f | none
      eval δ n ((← eval δ n ρ x) :: σ) body
    | .letE x body => do eval δ n ((← eval δ n ρ x) :: ρ) body
    | .pair x y => do return .pair (← eval δ n ρ x) (← eval δ n ρ y)
    | .fst x => do
      let .pair a _ ← eval δ n ρ x | none
      return a
    | .snd x => do
      let .pair _ a ← eval δ n ρ x | none
      return a
    | .cases t l r => do
      let .bit b ← eval δ n ρ t | none
      eval δ n ρ (if b then r else l)

def Tree.eval (δ : Inputs) : Tree → Bool
  | .lit b => b
  | .fork i l r => if δ i then r.eval δ else l.eval δ

variable {δ : Inputs}

theorem Knows.sound (h : Knows Δ v b) (g : Respects δ Δ) :
    ground δ v = .bit b := by
  cases h with
  | lit => simp [ground]
  | given h => simp [ground,g h]

theorem Branch.sound (h : Branch Δ k b) (g : Respects δ Δ) : k.eval δ = b := by
  induction h with
  | lit => rfl
  | @fork i c _ _ _ h _ ih => cases c <;> simp_all [Tree.eval,g h]

theorem Reading.sound (h : Reading Δ σ e v) (g : Respects δ Δ) :
    ∃ N, ∀ n ≥ N, eval δ n (σ.map (ground δ)) e = some (ground δ v) := by
  induction h with
  | var h =>
    refine ⟨1, ?_⟩
    rintro (_|n) hn
    · omega
    simp [eval,List.getElem?_map,h]
  | input | lit | lam =>
    refine ⟨1, ?_⟩
    rintro (_|n) hn
    · omega
    simp [eval,ground]
  | app _ _ _ hf hx he =>
    obtain ⟨i,f⟩ := hf
    obtain ⟨j,x⟩ := hx
    obtain ⟨k,a⟩ := he
    refine ⟨i+j+k+1,?_⟩
    rintro (_|n) hn
    · omega
    simpa [eval,f n (by omega),x n (by omega),ground] using a n (by omega)
  | letE _ _ hx he =>
    obtain ⟨i,x⟩ := hx
    obtain ⟨j,a⟩ := he
    refine ⟨i+j+1,?_⟩
    rintro (_|n) hn
    · omega
    simpa [eval,x n (by omega)] using a n (by omega)
  | pair _ _ hx hy =>
    obtain ⟨i,x⟩ := hx
    obtain ⟨j,y⟩ := hy
    refine ⟨i+j+1,?_⟩
    rintro (_|n) hn
    · omega
    simp [eval,x n (by omega),y n (by omega),ground]
  | fst _ hx | snd _ hx =>
    obtain ⟨i,x⟩ := hx
    refine ⟨i+1,?_⟩
    rintro (_|n) hn
    · omega
    simp [eval,x n (by omega),ground]
  | cases _ h _ ht he =>
    obtain ⟨i,t⟩ := ht
    obtain ⟨j,a⟩ := he
    refine ⟨i+j+1,?_⟩
    rintro (_|n) hn
    · omega
    simpa [eval,t n (by omega),h.sound g] using a n (by omega)

theorem Respects.add (g : Respects δ Δ) (i : Nat) : Respects δ ((i,δ i) :: Δ) := by
  intro j b h
  by_cases eq : j = i
  · subst j; simpa [List.lookup] using h
  · exact g (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using h)

def Agrees (δ : Inputs) (e : Term) (k : Tree) :=
  ∃ N, ∀ n ≥ N, eval δ n [] e = some (.bit (k.eval δ))

theorem Verified.sound (h : Verified e k Δ) (g : Respects δ Δ) : Agrees δ e k := by
  induction h with
  | leaf r v t =>
    obtain ⟨i,a⟩ := r.sound g
    exact ⟨i, fun n hn => by rw [t.sound g,← v.sound g]; exact a n hn⟩
  | split i _ _ hl hr =>
    have p := g.add i
    cases h : δ i <;> rw [h] at p
    · exact hl p
    · exact hr p

theorem accept_right {m : Nat} (ok : accept n m e k = true) (δ : Inputs) :
    Agrees δ e k :=
  (accept_derivation ok).proof.sound (by intro i b h; cases h)

end

/- The static check covers both arms and even the bodies of unused
functions. It supplies the domain of every dynamic beta step. -/
mutual
  inductive Typed : Val → Ty → Prop where
    | bit : Typed (.bit b) .bit
    | input : Typed (.input i) .bit
    | pair : Typed u a → Typed w B → Typed (.pair u w) (.prod a B)
    | clos : TypedEnv σ Γ → infer (a :: Γ) e = some B →
        Typed (.clos a e σ) (.arr a B)
  inductive TypedEnv : List Val → List Ty → Prop where
    | nil : TypedEnv [] []
    | cons : Typed u a → TypedEnv σ Γ → TypedEnv (u :: σ) (a :: Γ)
end

variable {σ : List Val} {i : Nat} {v : Val} {Δ : Facts} {e : Term} {Γ : List Ty} {a : Ty}
theorem TypedEnv.get (h : TypedEnv σ Γ) (p : σ[i]? = some v) (t : Γ[i]? = some a) :
    Typed v a := by
  induction i generalizing σ Γ with
  | zero =>
    cases h with
    | nil => cases p
    | cons d _ => simp at p t; subst_vars; exact d
  | succ i ih =>
    cases h with
    | nil => cases p
    | cons _ r => exact ih r p t

theorem Reading.typed (r : Reading Δ σ e v) (env : TypedEnv σ Γ)
    (t : infer Γ e = some a) : Typed v a := by
  induction r generalizing Γ a with
  | var h => exact env.get h t
  | input => cases t; exact .input
  | lit => cases t; exact .bit
  | @lam _ A body =>
    cases h : infer (A :: Γ) body <;> simp [infer,h] at t
    subst a
    exact .clos env h
  | @app _ f _ _ _ x _ _ _ _ _ hf hx he =>
    cases h : infer Γ f with
    | none => simp [infer,h] at t
    | some B =>
      cases hf env h with
      | clos captured body =>
        simp [infer,h] at t
        obtain ⟨arg,rfl⟩ := t
        exact he (.cons (hx env arg) captured) body
  | @letE _ x _ _ _ _ _ hx he =>
    cases h : infer Γ x with
    | none => simp [infer,h] at t
    | some A => exact he (.cons (hx env h) env) (by simpa [infer,h] using t)
  | @pair _ x _ y _ _ _ hx hy =>
    cases h : infer Γ x <;> cases j : infer Γ y <;> simp [infer,h,j] at t
    subst a
    exact .pair (hx env h) (hy env j)
  | @fst _ x _ _ _ hx =>
    cases h : infer Γ x with
    | none => simp [infer,h] at t
    | some A =>
      cases hx env h with
      | pair p _ => simp [infer,h] at t; subst a; exact p
  | @snd _ x _ _ _ hx =>
    cases h : infer Γ x with
    | none => simp [infer,h] at t
    | some A =>
      cases hx env h with
      | pair _ p => simp [infer,h] at t; subst a; exact p
  | @cases _ _ _ b _ l _ _ _ _ _ he =>
    cases h : infer Γ l <;> simp [infer,h] at t
    obtain ⟨⟨_,j⟩,rfl⟩ := t
    cases b
    · exact he env h
    · exact he env j

theorem argument_typed {f x body : Term} {u : Val} {τ : List Val} {B : Ty}
    (rf : Reading Δ σ f (.clos a body τ)) (rx : Reading Δ σ x u)
    (env : TypedEnv σ Γ) (t : infer Γ (.app f x) = some B) : Typed u a := by
  cases h : infer Γ f with
  | none => simp [infer,h] at t
  | some A =>
    cases rf.typed env h with
    | clos => simp [infer,h] at t; exact rx.typed env t.1

/- The inner closure escapes its let, travels through a pair, and is
passed to another function. The first retry already has a nonempty table. -/
def captured : Term :=
  .letE (.input 0) (.lam .bit (.cases (.var 0) (.var 1) (.lit true)))

def sample : Term :=
  .letE (.pair captured (.input 1))
    (.app (.lam (.arr .bit .bit) (.app (.var 0) (.snd (.var 1)))) (.fst (.var 0)))

def expected : Tree := .fork 1 (.fork 0 (.lit false) (.lit true)) (.lit true)

example : (match trial 12 sample expected [] [] with
  | .ask 1 (_ :: _) => true | _ => false) = true := by decide
example : accept 12 2 sample expected = false := by decide
example : accept 12 3 sample expected = true := by decide
example : accept 12 3 sample (.lit true) = false := by decide
example : accept 12 3 (.letE (.lam .bit (.app (.var 0) (.lit true))) (.lit false))
    (.lit false) = false := by decide
example : (match run [] 3 [] (.pair (.lam .bit (.var 0)) (.lam .bit (.var 0))) [] with
  | .ok (.pair (.ref 0) (.ref 0)) [_] => true | _ => false) = true := by decide

theorem sample_right (δ : Inputs) : Agrees δ sample expected :=
  accept_right (n := 12) (m := 3) (by decide) δ

#print axioms extract
#print axioms accept_derivation
#print axioms Reading.typed
#print axioms argument_typed
#print axioms Reading.sound
#print axioms Verified.sound
#print axioms accept_right
#print axioms sample_right
end Right.Model6






