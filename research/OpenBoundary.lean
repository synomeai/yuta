import research.IS1

namespace Research.OpenBoundary
open K76

-- Worlds are parameters of interpretations, not fields of the source tree.
variable {I : Type} {J K : Interface I} {i : I} {V U S T : I → Type}

-- A reply carries the exact post-index of the source operation.
inductive Answer (J : Interface I) {i : I} (c : J.Cmd i) : I → Type where
  | done (r : J.Reply c) : Answer J c (J.next c r)

abbrev Expansion (J K : Interface I) :=
  ∀ {i : I} (c : J.Cmd i), Comp K (Answer J c) i

def resume {c : J.Cmd i} (k : (r : J.Reply c) → Comp K V (J.next c r)) :
    ∀ j, Answer J c j → Comp K V j
  | _,.done r => k r

def expand {i : I} (f : Expansion J K) : Comp J V i → Comp K V i
  | .ret x => .ret x
  | .ask c k => bind (f c) (resume (J := J) (c := c) (fun r => expand f (k r)))

theorem expandBind (f : Expansion J K) (p : Comp J V i) (k : ∀ j, V j → Comp J U j) :
    expand f (bind p k) = bind (expand f p) (fun j x => expand f (k j x)) := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    simp only [K76.bind,expand,bindAssoc]
    apply congrArg (K76.bind (f c))
    funext j ans
    cases ans with
    | done r => exact ih r

-- A rule denotes when one request establishes a continuation.
-- The assumptions about nondeterminism, history and termination are explicit
-- obligations of an interpretation, not consequences of monotonicity.
abbrev Rule (J : Interface I) (S : I → Type) :=
  ∀ {i} (c : J.Cmd i), S i → ((r : J.Reply c) → S (J.next c r) → Prop) → Prop
abbrev Post (V S : I → Type) := ∀ i, V i → S i → Prop

def wpOf {i : I} (d : Rule J S) (Q : Post V S) : Comp J V i → S i → Prop
  | .ret v,s => Q _ v s
  | .ask c k,s => d c s (fun r => wpOf d Q (k r))

theorem sequencing (d : Rule J S) (Q : Post U S) (p : Comp J V i)
    (k : ∀ j, V j → Comp J U j) :
    wpOf d Q (bind p k) = wpOf d (fun j v => wpOf d Q (k j v)) p := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    funext s
    simp only [K76.bind,wpOf,ih]

abbrev Rel (S T : I → Type) := ∀ i, S i → T i → Prop

-- One proof per exported operation. No reference to the client's program.
def Implements (R : Rel S T) (d : Rule J S) (e : Rule K T) (f : Expansion J K) :=
  ∀ i (c : J.Cmd i) s t, R i s t →
    ∀ (P : (r : J.Reply c) → S (J.next c r) → Prop) (Q : Post (Answer J c) T),
    (∀ r u v, R _ u v → P r u → Q _ (.done r) v) →
    d c s P → wpOf e Q (f c) t

theorem liftClient {R : Rel S T} {d : Rule J S} {e : Rule K T} {f : Expansion J K}
    (op : Implements R d e f) (p : Comp J V i) (P : Post V S) (Q : Post V T)
    (out : ∀ j x s t, R j s t → P j x s → Q j x t) (rel : R i s t) :
    wpOf d P p s → wpOf e Q (expand f p) t := by
  induction p with
  | ret x => exact out _ x _ _ rel
  | ask c k ih =>
    rw [expand,sequencing]
    exact op _ c s t rel (fun r => wpOf d P (k r)) _ (fun r u v h => ih r h)

-- Recover the previous executable handler and trace WP as an instance.
def recorded (h : Handler J S V E Z) : Rule J (fun i => List E × S i) :=
  fun c w k => match h.step c w.2 with
    | none => False
    | some ⟨r,event,u⟩ => k r (w.1 ++ [event],u)

def finish (h : Handler J S V E Z) (Q : List E × Z → Prop) :
    Post V (fun i => List E × S i) := fun _ x w => Q (w.1,h.finish x w.2)

theorem handlerWP (h : Handler J S V E Z) (p : Comp J V i) (s : S i)
    (Q : List E × Z → Prop) (past : List E) :
    wpOf (recorded h) (finish h Q) p (past,s) =
      wp h p s (fun z => Q (past ++ z.1,z.2)) := by
  induction p generalizing past with
  | ret => simp [wpOf,finish,wp]
  | ask c k ih =>
    simp only [wpOf,recorded,wp]
    cases h.step c s with
    | none => rfl
    | some z =>
      obtain ⟨r,event,u⟩ := z
      simp [ih,Function.comp_def,prepend]

theorem adequacy (h : Handler J S V E Z) (p : Comp J V i) (s : S i)
    (Q : List E × Z → Prop) :
    wpOf (recorded h) (finish h Q) p ([],s) ↔
      ∃ z, K76.run h p s = some z ∧ Q z := by
  rw [handlerWP]
  simpa using wpExact h p s Q
end Research.OpenBoundary

namespace Research.OpenBoundary
open K76
variable {I : Type} {J K L : Interface I} {S T U : I → Type}

def chain (f : Expansion J K) (g : Expansion K L) : Expansion J L :=
  fun c => expand g (f c)

def through (R : Rel S T) (B : Rel T U) : Rel S U :=
  fun i s u => ∃ t, R i s t ∧ B i t u

-- Retain the intermediate postcondition as the image of the source
-- predicate under the first representation relation.
def image {i : I} {c : J.Cmd i} (R : Rel S T)
    (P : (r : J.Reply c) → S (J.next c r) → Prop) : Post (Answer J c) T
  | _,.done r,t => ∃ s, R _ s t ∧ P r s

theorem compose {R : Rel S T} {B : Rel T U} {d : Rule J S} {e : Rule K T}
    {z : Rule L U} {f : Expansion J K} {g : Expansion K L}
    (a : Implements R d e f) (b : Implements B e z g) :
    Implements (through R B) d z (chain f g) := by
  rintro i c s u ⟨t,st,tu⟩ P Q post pre
  refine liftClient b (f c) (image (J := J) (c := c) R P) Q ?_ tu
    (a _ c s t st P _ (fun _ _ _ h v => ⟨_,h,v⟩) pre)
  intro j ans t' u' rel accepted
  cases ans with
  | done r =>
    obtain ⟨s',rs,ok⟩ := accepted
    exact post r s' u' ⟨t',rs,rel⟩ ok

namespace Example
-- The public command adds two and returns the new value. A provider
-- implements it with two calls, while tracking a private call count.
def counter : Interface Unit := ⟨fun _ => Unit,fun _ => Nat,fun _ _ => ()⟩
abbrev N (_ : Unit) := Nat
abbrev Local (_ : Unit) := Nat × Nat
def addTwo : Rule counter N := fun _ n k => k (n+2) (n+2)
def inc : Rule counter Local :=
  fun _ s k => k (s.1+1) (s.1+1,s.2+1)
def twice : Expansion counter counter :=
  fun _ => .ask () (fun _ => .ask () (fun n => .ret (.done n)))
def dataOnly : Rel N Local := fun _ n s => n = s.1
theorem twoSteps : Implements dataOnly addTwo inc twice := by
  rintro i c n ⟨v,k⟩ e P Q post pre
  change n = v at e
  subst v
  exact post (n+2) (n+2) (n+2,k+2) rfl pre

-- The very same translation fails when the second command is not granted.
def limited : Rule counter Local :=
  fun _ s k => s.2 < 1 ∧ inc () s k
theorem limitedFails : ¬ Implements dataOnly addTwo limited twice := by
  intro law
  have h := law () () 0 (0,0) rfl (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ _ _ => trivial) trivial
  have bad : 1 < (1 : Nat) := h.2.1
  exact (Nat.lt_irrefl _) bad

-- With no requests a program is just a return. Its proof is application
-- of the final predicate; no dummy world, handler or effect is required.
def silent : Interface Unit :=
  ⟨fun _ => Empty,fun _ => Empty,fun _ _ => ()⟩
theorem pureOnly {V : Unit → Type} (x : Comp silent V i) : ∃ v, x = .ret v := by
  cases x with
  | ret v => exact ⟨v,rfl⟩
  | ask c => exact Empty.elim c
end Example
end Research.OpenBoundary

namespace Research.OpenBoundary
open K76
variable {I : Type} {J K L : Interface I} {V : I → Type}

theorem expandChain (f : Expansion J K) (g : Expansion K L) (p : Comp J V i) :
    expand (chain f g) p = expand g (expand f p) := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    rw [expand,expand,expandBind]
    unfold chain
    apply congrArg (K76.bind (expand g (f c)))
    funext j ans
    cases ans with
    | done r => exact ih r

-- A sensible total one-step contract can be given by pre/possible exits.
-- Nonemptiness prevents an impossible operation from promising everything.
structure Contract (J : Interface I) (S : I → Type) where
  pre : ∀ {i} (_c : J.Cmd i), S i → Prop
  exits : ∀ {i} (c : J.Cmd i), S i → (r : J.Reply c) → S (J.next c r) → Prop

def total (d : Contract J S) : Rule J S := fun c s k =>
  d.pre c s ∧ (∃ r t, d.exits c s r t) ∧ ∀ r t, d.exits c s r t → k r t

theorem cannotInvent (d : Contract J S) (c : J.Cmd i) (s : S i) :
    ¬ total d c s (fun _ _ => False) := by
  rintro ⟨_,⟨r,t,h⟩,all⟩
  exact all r t h

-- Preserving proofs alone does not guarantee executability.
def miracle : Rule J S := fun _ _ _ => True
theorem unrealizable (h : Handler J S V E Z) (c : J.Cmd i) (s : S i)
    (k : (r : J.Reply c) → Comp J V (J.next c r)) :
    wpOf (miracle (S := S)) (fun _ _ _ => False) (.ask c k) s ∧
    ¬ wpOf (recorded h) (finish h (fun _ => False)) (.ask c k) ([],s) := by
  refine ⟨trivial,?_⟩
  rw [adequacy]; simp
end Research.OpenBoundary

namespace Research.OpenBoundary.Example
-- A public observer of a single atomic increment-by-two may read on
-- either side. A callback after the first concrete increment sees more.
def atomicRead (n observed : Nat) := observed = n ∨ observed = n+2
theorem intermediate (n k : Nat) :
    inc (i := ()) () (n,k) (fun observed _ => ¬ atomicRead n observed) := by
  change ¬ atomicRead n (n+1)
  unfold atomicRead
  omega
end Research.OpenBoundary.Example
