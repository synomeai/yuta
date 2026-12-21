import research.T7
import research.K81

namespace Research.T7A
open K76 K81 OpenBoundary

-- No recursive occurrence of Prog, not even under an arrow.
structure Ops {I : Type} (J : Interface I) (X : I → Type) where
  ask : ∀ {i} (c : J.Cmd i), ((r : J.Reply c) → X (J.next c r)) → X i

abbrev Prog {I : Type} (J : Interface I) (V : I → Type) (i : I) :=
  ∀ (X : I → Type), Ops J X → (∀ j, V j → X j) → X i

variable {I B C : Type} {J : Interface I} {K : Interface B} {L : Interface C}
  {i : I} {V U W : I → Type} {ρ : I → B} {τ : B → C}

def ret (v : V i) : Prog J V i := fun _ _ k => k i v
def ask (c : J.Cmd i) (k : ∀ r, Prog J V (J.next c r)) : Prog J V i :=
  fun X a done => a.ask c (fun r => k r X a done)
def seq (p : Prog J V i) (k : ∀ j, V j → Prog J U j) : Prog J U i :=
  fun X a done => p X a (fun j v => k j v X a done)

theorem assoc (p : Prog J V i) (f : ∀ j, V j → Prog J U j)
    (g : ∀ j, U j → Prog J W j) :
    seq (seq p f) g = seq p (fun j v => seq (f j v) g) := rfl

-- Encode the T7 witness by natural-number recursion alone.
abbrev Task := Prog T7.readN (fun _ => Unit) ()
def ticks : Nat → Task
  | 0 => ret ()
  | n+1 => ask () (fun _ => ticks n)
def request : Task := ask () ticks

def runner (h : Handler J S V E Z) : Ops J (fun i => S i → Option (List E × Z)) where
  ask c k s := match h.step c s with
    | none => none
    | some ⟨r,e,t⟩ => (k r t).map (prepend e)
def execute (p : Prog J V i) (h : Handler J S V E Z) :=
  p _ (runner h) (fun _ v s => some ([],h.finish v s))

-- An implementation uses only nonrecursive programs too.
abbrev Translation (J : Interface I) (K : Interface B) (ρ : I → B) :=
  ∀ {i} (c : J.Cmd i), Prog K (Out ρ (Answer J c)) (ρ i)
def adapt (f : Translation J K ρ) {X : B → Type} (a : Ops K X) : Ops J (fun i => X (ρ i)) where
  ask c k := f c X a (fun _ ans => match ans with | .back _ (.done r) => k r)
def lowerP (f : Translation J K ρ) (p : Prog J V i) : Prog K (Out ρ V) (ρ i) :=
  fun _ a done => p _ (adapt f a) (fun j v => done _ (.back j v))
def chainP (f : Translation J K ρ) (g : Translation K L τ) : Translation J L (τ ∘ ρ) :=
  fun c => seq (lowerP (ρ := τ) g (f c)) (fun j v => ret (flatten (ρ := ρ) (τ := τ) j v))

-- External reference model only below this line.
def quoteP {i : I} (p : Comp J V i) : Prog J V i :=
  match p with
  | .ret v => ret v
  | .ask c k => ask c (fun r => quoteP (k r))
def tree (p : Prog J V i) : Comp J V i :=
  p (Comp J V) ⟨fun c k => .ask c k⟩ (fun _ v => .ret v)
theorem round (p : Comp J V i) : tree (quoteP p) = p := by
  induction p with
  | ret => rfl
  | ask c k ih => exact congrArg (Comp.ask c) (funext ih)

theorem simulate (p : Comp J V i) (h : Handler J S V E Z) (s : S i) :
    execute (quoteP p) h s = run h p s := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    simp only [execute,quoteP,ask,runner,run] at *
    cases h.step c s with
    | none => rfl
    | some z => obtain ⟨r,e,t⟩ := z; exact congrArg (Option.map (prepend e)) (ih r t)

theorem ticksEq (n : Nat) : ticks n = quoteP (T7.ticks n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ticks,ih]; rfl
theorem same (h : Handler T7.readN S (fun _ => Unit) E Z) (s : S ()) :
    execute request h s = run h T7.request s := by
  have e : request = quoteP T7.request := congrArg (ask (J := T7.readN) (i := ()) (V := fun _ => Unit) ()) (funext ticksEq)
  rw [e,simulate]

theorem distribute (p : Comp J V i) (k : ∀ j, V j → Comp J U j) :
    quoteP (K76.bind p k) = seq (quoteP p) (fun j x => quoteP (k j x)) := by
  induction p with
  | ret => rfl
  | ask c t ih =>
    rw [K76.bind,quoteP]
    exact congrArg (ask c) (funext ih)

def translate (f : Impl J K ρ) : Translation J K ρ := fun c => quoteP (f c)
theorem bridge (f : Impl J K ρ) (p : Comp J V i) :
    lowerP (translate f) (quoteP p) = quoteP (lower f p) := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    rw [lower,distribute]
    funext X a done
    apply congrArg (quoteP (f c) X a)
    funext b ans
    cases ans with
    | back j v => cases v with
      | done r => exact congrFun (congrFun (congrFun (ih r) X) a) done
end Research.T7A

namespace Research.T7A
open K76 K81 OpenBoundary
variable {I B : Type} {J : Interface I} {K : Interface B} {V U : I → Type}
  {i : I} {ρ : I → B}

-- Relational uniformity is a proof obligation, not an axiom about Lean functions.
def Uniform (p : Prog J V i) :=
  ∀ (X Y : I → Type) (a : Ops J X) (b : Ops J Y)
    (R : ∀ j, X j → Y j → Prop)
    (x : ∀ j, V j → X j) (y : ∀ j, V j → Y j),
    (∀ j v, R j (x j v) (y j v)) →
    (∀ j (c : J.Cmd j) (k : ∀ r, X (J.next c r)) (l : ∀ r, Y (J.next c r)),
      (∀ r, R _ (k r) (l r)) → R j (a.ask c k) (b.ask c l)) →
    R i (p X a x) (p Y b y)

theorem uniformRet (v : V i) : Uniform (J := J) (ret v) :=
  fun _ _ _ _ _ _ _ done _ => done _ v
theorem uniformAsk (c : J.Cmd i) (k : ∀ r, Prog J V (J.next c r))
    (h : ∀ r, Uniform (k r)) : Uniform (ask c k) :=
  fun X Y a b R x y done op => op i c _ _ (fun r => h r X Y a b R x y done op)
theorem uniformSeq {p : Prog J V i} {k : ∀ j, V j → Prog J U j}
    (h : Uniform p) (g : ∀ j v, Uniform (k j v)) : Uniform (seq p k) :=
  fun X Y a b R x y done op =>
    h X Y a b R _ _ (fun j v => g j v X Y a b R x y done op) op

theorem uniformLower (f : Translation J K ρ) (p : Prog J V i)
    (hf : ∀ j (c : J.Cmd j), Uniform (f c)) (hp : Uniform p) :
    Uniform (lowerP f p) := by
  intro X Y a b R x y done op
  refine hp _ _ (adapt f a) (adapt f b) (fun j => R (ρ j))
    (fun j v => x _ (.back j v)) (fun j v => y _ (.back j v))
    (fun j v => done _ _) ?_
  intro j c k l rel
  apply hf j c X Y a b R _ _ _ op
  intro _ ans
  cases ans with | back _ r => cases r with | done t => exact rel t

theorem uniformTicks (n : Nat) : Uniform (ticks n) := by
  induction n with
  | zero => exact uniformRet (J := T7.readN) (V := fun _ => Unit) (i := ()) ()
  | succ n ih => exact uniformAsk _ _ (fun _ => ih)
theorem uniformRequest : Uniform request := uniformAsk _ _ uniformTicks

-- Reference comparison in Lean: no claim of same-level self-instantiation in K7.
theorem represent (p : Prog J V i) (h : Uniform p) : quoteP (tree p) = p := by
  funext X a x
  exact h (Comp J V) X ⟨fun c k => .ask c k⟩ a
    (fun _ t v => quoteP t X a x = v) (fun _ v => .ret v) x
    (fun _ _ => rfl) (by
      intro j c k l rel
      change a.ask c (fun r => quoteP (k r) X a x) = a.ask c l
      exact congrArg (a.ask c) (funext rel))

theorem client {S : I → Type} {T : B → Type}
    {d : Rule J S} {e : Rule K T} {f : Impl J K ρ} {R : RelAt ρ S T}
    (op : Implements R d e f) (p : Prog J V i) (h : Uniform p)
    (P : Post V S) (Q : Post (Out ρ V) T)
    (out : ∀ j x s t, R j s t → P j x s → Q _ (.back _ x) t)
    {s : S i} {t : T (ρ i)} (rel : R i s t) (ok : wpOf d P (tree p) s) :
    wpOf e Q (tree (lowerP (translate f) p)) t := by
  have eq := bridge f (tree p)
  rw [represent p h] at eq
  rw [eq,round]
  exact K81.lift op _ P Q out rel ok

-- The result type alone need not enforce uniformity under an external oracle.
noncomputable def oracle : Prog T7.readN (fun _ => Bool) () := by
  classical
  exact fun X _ k => k () (decide (X () = Bool))
theorem gap : ¬ Uniform oracle := by
  intro h
  have z := h (fun _ => Bool) (fun _ => Bool → Bool)
    ⟨fun _ _ => false⟩ ⟨fun _ _ => (fun _ => false)⟩ (fun _ x y => x = y false)
    (fun _ v => v) (fun _ v => (fun _ => v)) (by intros; rfl) (by intros; rfl)
  have ne : (Bool → Bool) ≠ Bool := by
    intro e
    have sur : ∃ f : Bool → Bool → Bool, ∀ g, ∃ b, f b = g :=
      ⟨cast e.symm,fun g => ⟨cast e g,by simp⟩⟩
    obtain ⟨f,hf⟩ := sur
    obtain ⟨b,hb⟩ := hf (fun x => !(f x x))
    have d := congrFun hb b
    cases t : f b b <;> simp [t] at d
  simp [oracle,ne] at z
end Research.T7A

namespace Research.T7A
open K76 K81 OpenBoundary
variable {I B C : Type} {J : Interface I} {K : Interface B} {L : Interface C}
  {i : I} {V : I → Type} {ρ : I → B} {τ : B → C}

-- No Comp or tree in either the statement or proof of this fusion law.
theorem fuse (f : Translation J K ρ) (g : Translation K L τ) (p : Prog J V i) :
    lowerP (chainP f g) p =
      seq (lowerP g (lowerP f p)) (fun j v => ret (flatten (ρ := ρ) (τ := τ) j v)) := by
  have law {X : C → Type} (a : Ops L X) :
      adapt (chainP f g) a = adapt f (adapt g a) := by
    unfold adapt
    congr 1
    funext j c k
    apply congrArg (f c _ (adapt g a))
    funext b x
    cases x with | back _ v => cases v; rfl
  funext X a done
  unfold lowerP
  rw [law]
  rfl

-- Direct representation of a program by a transition on a local state.
inductive Step (S : Type) where
  | stop
  | read (k : Nat → S)

def eval (step : S → Step S) (reply : Nat → Nat) : Nat → Nat → S → Option (List Nat)
  | 0,_,_ => none
  | f+1,t,s => match step s with
    | .stop => some []
    | .read k => (eval step reply f (t+1) (k (reply t))).map (List.cons (reply t))

def counter : Option Nat → Step (Option Nat)
  | none => .read some
  | some 0 => .stop
  | some (n+1) => .read (fun _ => some n)

def schedule (reply : Nat → Nat) : Handler T7.readN (fun _ => Nat) (fun _ => Unit) Nat Unit where
  step _ t := some ⟨reply t,reply t,t+1⟩
  finish _ _ := ()

theorem counterLaw (r : Nat → Nat) (n t : Nat) :
    eval counter r (n+1) t (some n) =
      (run (schedule r) (T7.ticks n) t).map Prod.fst := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change (eval counter r (n+1) (t+1) (some n)).map (List.cons (r t)) =
      ((run (schedule r) (T7.ticks n) (t+1)).map (prepend (r t))).map Prod.fst
    rw [ih]
    cases run (schedule r) (T7.ticks n) (t+1) <;> rfl

theorem counterRun (r : Nat → Nat) :
    eval counter r (r 0 + 2) 0 none =
      (run (schedule r) T7.request 0).map Prod.fst := by
  change (eval counter r (r 0+1) 1 (some (r 0))).map (List.cons (r 0)) =
    ((run (schedule r) (T7.ticks (r 0)) 1).map (prepend (r 0))).map Prod.fst
  rw [counterLaw]
  cases run (schedule r) (T7.ticks (r 0)) 1 <;> rfl

theorem forever (r : Nat → Nat) (f t : Nat) :
    eval (fun _ : Unit => .read (fun _ => ())) r f t () = none := by
  induction f generalizing t with
  | zero => rfl
  | succ f ih => simp [eval,ih]
end Research.T7A

namespace Research.T7A
open K76 K81 OpenBoundary
variable {I B : Type} {J : Interface I} {K : Interface B} {V : I → Type}
  {i : I} {ρ : I → B} {S : I → Type} {T : B → Type}

-- A direct logical interpretation. No construction of a reference tree.
def predOps (d : Rule J S) : Ops J (fun j => S j → Prop) where
  ask c k s := d c s k
def wp (d : Rule J S) (P : Post V S) (p : Prog J V i) : S i → Prop :=
  p _ (predOps d) P

def preserves (R : RelAt ρ S T) (d : Rule J S) (e : Rule K T) (f : Translation J K ρ) :=
  ∀ j (c : J.Cmd j) s t, R j s t →
    ∀ (P : (r : J.Reply c) → S (J.next c r) → Prop)
      (Q : Post (Out ρ (Answer J c)) T),
    (∀ r u v, R _ u v → P r u → Q _ (.back _ (.done r)) v) →
    d c s P → wp e Q (f c) t

theorem liftDirect {d : Rule J S} {e : Rule K T} {f : Translation J K ρ} {R : RelAt ρ S T}
    (op : preserves R d e f) (p : Prog J V i) (h : Uniform p)
    (P : Post V S) (Q : Post (Out ρ V) T)
    (out : ∀ j x s t, R j s t → P j x s → Q _ (.back _ x) t)
    {s : S i} {t : T (ρ i)} (rel : R i s t) (ok : wp d P p s) :
    wp e Q (lowerP f p) t := by
  refine h _ _ (predOps d) (adapt f (predOps e))
    (fun j a b => ∀ u v, R j u v → a u → b v)
    P (fun j x => Q _ (.back j x)) out ?_ s t rel ok
  intro j c k l ih u v r pre
  exact op j c u v r k (fun _ ans => match ans with | .back _ (.done a) => l a)
    ih pre

theorem wpBridge (d : Rule J S) (P : Post V S) (p : Comp J V i) :
    wp d P (quoteP p) = wpOf d P p := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    funext s
    exact congrArg (d c s) (funext ih)
end Research.T7A

namespace Research.T7A
-- Uniformity says nothing about how often the interpreter calls a continuation.
def twice : Ops T7.readN (fun _ => List Nat) where
  ask _ k := k (0 : Nat) ++ k (1 : Nat)

theorem doubled (ticket : Nat) :
    (ask (J := T7.readN) (i := ()) (V := fun _ => Nat) ()
      (fun _ => ret ticket)) _ twice (fun _ t => [t]) = [ticket,ticket] := rfl
end Research.T7A
