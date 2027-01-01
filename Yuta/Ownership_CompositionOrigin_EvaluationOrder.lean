import Yuta.Ownership_CompositionOrigin_Laws

/-!
Pédrot & Tabareau, The Fire Triangle, Thm 1 motivates separating value
indices from effectful substitution. McDermott & Mycroft, Galois Connecting
Call-by-Value and Call-by-Name, Definition 4.2 motivates the three tests. Here the
observation is equality in a lawful monad, not a lax comparison or conversion
in a dependent type theory. Clients are well-founded first-order trees.
-/
namespace CompositionOrigin.EvaluationOrder

inductive Tree (E : Type) (Out : E → Type) (V R : Type) where
  | ret (r : R)
  | read (k : V → Tree E Out V R)
  | act (e : E) (k : Out e → Tree E Out V R)

variable {E V W R A : Type} {Out : E → Type} {M : Type → Type}

def seqT (t : Tree E Out V A) (f : A → Tree E Out V R) : Tree E Out V R :=
  match t with
  | .ret a => f a
  | .read k => .read fun v => seqT (k v) f
  | .act e k => .act e fun b => seqT (k b) f

/-- Graft a fresh copy of u at each request, changing the free input to W. -/
def substT (u : Tree E Out W V) : Tree E Out V R → Tree E Out W R
  | .ret a => .ret a
  | .read k => seqT u fun v => substT u (k v)
  | .act e k => .act e fun b => substT u (k b)

def share (u : Tree E Out W V) (t : Tree E Out V R) :=
  seqT u fun v => substT (.ret v) t

variable [Monad M] (run : ∀ e : E, M (Out e))

def eval (x : M V) : Tree E Out V R → M R
  | .ret r => pure r
  | .read k => x >>= fun v => eval x (k v)
  | .act e k => run e >>= fun b => eval x (k b)

def once (x : M V) (t : Tree E Out V R) :=
  x >>= fun v => eval run (pure v) t

def Drop (x : M V) := (x >>= fun _ => pure ()) = pure ()
def Copy (x : M V) :=
  (x >>= fun v => x >>= fun w => pure (v,w)) = (x >>= fun v => pure (v,v))
def Swap (x : M V) (y : M A) :=
  (y >>= fun b => x >>= fun v => pure (v,b)) =
  (x >>= fun v => y >>= fun b => pure (v,b))

variable [LawfulMonad M]

theorem eval_seq (x : M V) (t : Tree E Out V A) (f : A → Tree E Out V R) :
    eval run x (seqT t f) = (eval run x t >>= fun a => eval run x (f a)) := by
  induction t <;> simp_all only [seqT, eval, pure_bind, bind_assoc]

theorem eval_subst (z : M W) (u : Tree E Out W V) (t : Tree E Out V R) :
    eval run z (substT u t) = eval run (eval run z u) t := by
  induction t <;> simp_all only [substT, eval, eval_seq]

theorem eval_share (z : M W) (u : Tree E Out W V) (t : Tree E Out V R) :
    eval run z (share u t) = once run (eval run z u) t := by
  simp only [share, eval_seq, eval_subst, eval, once]

theorem across (x : M V) (e : E) (k : Out e → Tree E Out V R)
    (sw : Swap x (run e)) (ih : ∀ b, eval run x (k b) = once run x (k b)) :
    eval run x (.act e k) = once run x (.act e k) := by
  have eq := congrArg (fun m : M (V × Out e) => m >>= fun p =>
    eval run (pure p.1) (k p.2)) sw
  simp only [eval, ih, once]
  simpa only [bind_assoc, pure_bind] using eq

theorem agree (x : M V) (d : Drop x) (c : Copy x) (s : ∀ e, Swap x (run e))
    (t : Tree E Out V R) : eval run x t = once run x t := by
  induction t with
  | ret r =>
    have h := congrArg (fun m : M Unit => m >>= fun _ => (pure r : M R)) d.symm
    simpa only [eval, once, bind_assoc, pure_bind] using h
  | read k ih =>
    have h := congrArg (fun m : M (V × V) => m >>= fun p =>
      eval run (pure p.2) (k p.1)) c
    simp only [eval, ih, once, pure_bind]
    simpa only [bind_assoc, pure_bind] using h
  | act e k ih => exact across run x e k (s e) ih

theorem exactTests (x : M V) :
    (∀ (B : Type) (t : Tree E Out V B), eval run x t = once run x t) ↔
    Drop x ∧ Copy x ∧ ∀ e, Swap x (run e) := by
  constructor
  · intro h
    refine ⟨?_, ?_, fun e => ?_⟩
    · simpa only [Drop, once, eval] using (h Unit (.ret ())).symm
    · simpa only [Copy, once, eval, pure_bind] using
        h (V × V) (.read fun v => .read fun w => .ret (v,w))
    · simpa only [Swap, once, eval, pure_bind] using
        h (V × Out e) (.act e fun b => .read fun v => .ret (v,b))
  · rintro ⟨d,c,s⟩ _ t
    exact agree run x d c s t

theorem substitution_iff (z : M W) (u : Tree E Out W V) :
    (∀ (B : Type) (t : Tree E Out V B),
      eval run z (substT u t) = eval run z (share u t)) ↔
    Drop (eval run z u) ∧ Copy (eval run z u) ∧ ∀ e, Swap (eval run z u) (run e) := by
  simp only [eval_subst, eval_share, exactTests]

/-- The first result selects the fibre. A subsequent computation in that
fibre can ask for the argument again. Pairing with the index keeps it visible. -/
def family (B : V → Type) (k : ∀ v, Tree E Out V (B v)) : Tree E Out V (Sigma B) :=
  .read fun v => seqT (k v) fun b => .ret ⟨v,b⟩

theorem fibre (x : M V) (d : Drop x) (c : Copy x) (s : ∀ e, Swap x (run e))
    (B : V → Type) (k : ∀ v, Tree E Out V (B v)) :
    eval run x (family B k) =
      (x >>= fun v => eval run (pure v) (k v) >>= fun b => pure (Sigma.mk v b)) := by
  rw [agree run x d c s]
  simp only [once, family, eval, pure_bind, eval_seq]

/-- With no intervening effects, consistency of a second observation in
every fibre requires exactly Copy, even if the computation cannot be dropped. -/
theorem diagonal_iff (x : M V) :
    (∀ (B : V → Type) (k : ∀ v, V → B v),
      (x >>= fun v => x >>= fun w => pure (Sigma.mk v (k v w))) =
      (x >>= fun v => pure (Sigma.mk v (k v v)))) ↔ Copy x := by
  constructor
  · intro h
    have eq := h (fun _ => V) (fun _ w => w)
    simpa only [bind_assoc, pure_bind, Copy] using congrArg
      (fun m : M (Σ _ : V, V) => m >>= fun p => pure (p.1, p.2)) eq
  · intro h B k
    simpa only [bind_assoc, pure_bind] using congrArg
      (fun m : M (V × V) => m >>= fun p => pure (Sigma.mk p.1 (k p.1 p.2))) h

section State
variable {S : Type} (ops : ∀ e : E, StateM S (Out e))

def peek (f : S → V) : StateM S V := fun s => (f s,s)

theorem peek_swap (f : S → V) (y : StateM S A) :
    Swap (peek f) y ↔ ∀ s, f (y.run s).2 = f s := by
  constructor
  · intro h s
    exact congrArg (fun m : StateM S (V × A) => (m.run s).1.1) h
  · intro h
    apply StateT.ext
    intro s
    change ((f (y.run s).2, (y.run s).1), (y.run s).2) =
      ((f s, (y.run s).1), (y.run s).2)
    rw [h]

/-- Total state with observable final store. The read may depend on
parts of memory that the available primitives leave observationally stable. -/
theorem state_iff (x : StateM S V) :
    (∀ (B : Type) (t : Tree E Out V B), eval ops x t = once ops x t) ↔
    (∀ s, (x.run s).2 = s) ∧
    ∀ e s, (x.run ((ops e).run s).2).1 = (x.run s).1 := by
  rw [exactTests]
  have rep (h : ∀ s, (x.run s).2 = s) : x = peek (fun s => (x.run s).1) := by
    apply StateT.ext
    intro s
    change x.run s = ((x.run s).1, s)
    exact Prod.ext rfl (h s)
  constructor
  · rintro ⟨d,_,sw⟩
    have h (s : S) : (x.run s).2 = s :=
      congrArg (fun m : StateM S Unit => (m.run s).2) d
    refine ⟨h, fun e => (peek_swap (fun s => (x.run s).1) (ops e)).mp ?_⟩
    rw [← rep h]
    exact sw e
  · rintro ⟨h,stable⟩
    rw [rep h]
    exact ⟨rfl,rfl,fun e => (peek_swap _ _).mpr (stable e)⟩

def toggle : StateM Bool Unit := fun s => ((),!s)

/-- A single use can be too late. -/
theorem lateRead :
    Drop (peek (id : Bool → Bool)) ∧ Copy (peek (id : Bool → Bool)) ∧
    ¬ Swap (peek (id : Bool → Bool)) toggle := by
  refine ⟨rfl,rfl,fun h => ?_⟩
  have bad : true = false := (peek_swap _ _).mp h false
  contradiction

end State

/-- Failure can be repeated and exchanged in Option, but not erased. -/
theorem failure :
    ¬ Drop (none : Option Bool) ∧ Copy (none : Option Bool) ∧
    ∀ (B : Type) (y : Option B), Swap (none : Option Bool) y := by
  refine ⟨(by intro h; cases h), rfl, ?_⟩
  intro B y
  cases y <;> rfl

/-- Existential choice, observed by arbitrary postconditions. -/
def Test (A : Type) := (A → Prop) → Prop
instance : Monad Test where
  pure a := fun p => p a
  bind m f := fun p => m fun a => f a p

instance : LawfulMonad Test := LawfulMonad.mk' Test
  (by intros; rfl) (by intros; rfl) (by intros; rfl)

def choose : Test Bool := fun p => p true ∨ p false

/-- Take a single primitive with semantics choose. Independent choices
can disagree with the index picked by the first choice. -/
theorem choice :
    Drop choose ∧ Swap choose choose ∧ ¬ Copy choose := by
  constructor
  · funext p
    exact or_self (p ())
  constructor
  · funext p
    change ((p (true,true) ∨ p (false,true)) ∨ (p (true,false) ∨ p (false,false))) =
      ((p (true,true) ∨ p (true,false)) ∨ (p (false,true) ∨ p (false,false)))
    apply propext
    grind
  · intro h
    have bad := congrArg (fun m : Test (Bool × Bool) => m (fun p => p.1 ≠ p.2)) h
    change (((true ≠ true ∨ true ≠ false) ∨ (false ≠ true ∨ false ≠ false)) =
      (true ≠ true ∨ false ≠ false)) at bad
    simp at bad

section VectorClient
open Yuta.ResourceClients.Dependent

/-- Fixed dependent client. The shared argument is evaluated strictly even
at zero uses. Charges count input requests, not allocation or elapsed time. -/
def observed (xs : List Bool) (t : Term) :=
  (output xs t, cost t, cost (compile t))

theorem vector_iff {u t : Term} {i j : Ix} (hu : Has u i) (ht : Has t j) :
    (Has (replace u t) (inst i j) ∧
      ∀ xs, observed xs (replace u t) =
        (output (output xs u) t, cost u, cost (compile u))) ↔
    (cost u = 0 ∨ cost t = 1) ∧
    (cost (compile u) = 0 ∨ cost (compile t) = 1) := by
  rw [← Laws.inline]
  constructor
  · rintro ⟨_, h⟩
    simpa only [observed, semanticSubst, Prod.mk.injEq, true_and] using h []
  · rintro ⟨a,b⟩
    refine ⟨typedSubst hu ht, fun xs => ?_⟩
    simp only [observed, semanticSubst, a, b]

theorem ghostGap :
    Has (replace .x (.ghost .x)) (.lit 0) ∧
    (∀ xs, output xs (replace .x (.ghost .x)) = output (output xs .x) (.ghost .x)) ∧
    cost (replace .x (.ghost .x)) = cost .x ∧
    cost (compile (replace .x (.ghost .x))) ≠ cost (compile .x) :=
  ⟨fun _ => rfl, fun xs => semanticSubst xs _ _, rfl, by decide⟩

end VectorClient

/-- Count requests on each branch. An operation with no possible reply
has no returning branch and can still block strict evaluation. -/
def countOnPaths : Nat → Tree E Out V R → Prop
  | n, .ret _ => n = 0
  | n, .read k => ∃ m, n = m + 1 ∧ ∀ v, countOnPaths m (k v)
  | n, .act _ k => ∀ b, countOnPaths n (k b)

omit [LawfulMonad M] in
theorem noRequests (x y : M V) (t : Tree E Out V R) (h : countOnPaths 0 t) :
    eval run x t = eval run y t := by
  induction t with
  | ret => rfl
  | read => simp [countOnPaths] at h
  | act e k ih =>
    rw [countOnPaths] at h
    simp only [eval, fun b => ih b (h b)]

theorem linear (x : M V) (s : ∀ e, Swap x (run e)) (t : Tree E Out V R)
    (h : countOnPaths 1 t) : eval run x t = once run x t := by
  induction t with
  | ret => simp [countOnPaths] at h
  | read k =>
    simp [countOnPaths] at h
    simp only [eval, once, pure_bind]
    exact congrArg (fun f : V → M R => x >>= f)
      (funext fun v => noRequests run x (pure v) (k v) (h v))
  | act e k ih =>
    rw [countOnPaths] at h
    exact across run x e k (s e) fun b => ih b (h b)

theorem linear_iff (z : M W) (u : Tree E Out W V) :
    (∀ (B : Type) (t : Tree E Out V B), countOnPaths 1 t →
      eval run z (substT u t) = eval run z (share u t)) ↔
    ∀ e, Swap (eval run z u) (run e) := by
  simp only [eval_subst, eval_share]
  constructor
  · intro h e
    simpa only [Swap, once, eval, pure_bind] using
      h (V × Out e) (.act e fun b => .read fun v => .ret (v,b))
        (by simp [countOnPaths])
  · intro s _ t ht
    exact linear run _ s t ht

end CompositionOrigin.EvaluationOrder
