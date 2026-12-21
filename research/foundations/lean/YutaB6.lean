import K11.H.Authority
namespace Yuta.B6
open K11.H.Boundary
variable {C X Y Z S T U : Type} {A : C → Type}

-- One observable layer. A request can only receive an answer of its own type.
inductive Layer (A : C → Type) (X S : Type)
  | ret (x : X)
  | req (c : C) (k : A c → S)
abbrev Core (A : C → Type) (X S : Type) := S → Layer A X S

-- Observation limit is distinct from completion and from a failed delivery.
def cut (p : Core A X S) : Nat → S → Task A (Option X)
  | 0,_ => .done none
  | n+1,s => match p s with
    | .ret x => .done (some x)
    | .req c k => .ask c (fun a => cut p n (k a))
def Eqv (p : Core A X S) (q : Core A X T) (s : S) (t : T) :=
  ∀ n, cut p n s = cut q n t

inductive Agree (R : S → T → Prop) : Layer A X S → Layer A X T → Prop where
  | ret (x) : Agree R (.ret x) (.ret x)
  | req (c) (k : A c → S) (l : A c → T) (h : ∀ a, R (k a) (l a)) :
      Agree R (.req c k) (.req c l)

def Stable (p : Core A X S) (q : Core A X T) (R : S → T → Prop) :=
  ∀ s t, R s t → Agree R (p s) (q t)

theorem sound (p : Core A X S) (q : Core A X T) (R : S → T → Prop)
    (ok : Stable p q R) (s : S) (t : T) (h : R s t) : Eqv p q s t := by
  intro n
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [cut,cut]
    have one := ok s t h
    generalize p s = u at one ⊢
    generalize q t = v at one ⊢
    cases one with
    | ret => rfl
    | req c k l r => exact congrArg (Task.ask c) (funext fun a => ih _ _ (r a))

theorem complete (p : Core A X S) (q : Core A X T) : Stable p q (Eqv p q) := by
  intro s t h
  have z (n : Nat) := h (n+1)
  cases e : p s <;> cases f : q t <;> simp only [cut,e,f] at z
  · have a := z 0
    cases a
    exact .ret _
  · cases z 0
  · cases z 0
  · rename_i c k d l
    have cd := (Task.ask.inj (z 0)).1
    subst d
    apply Agree.req
    intro a n
    exact congrFun (eq_of_heq (Task.ask.inj (z n)).2) a

theorem bisim (p : Core A X S) (q : Core A X T) (s : S) (t : T) :
    Eqv p q s t ↔ ∃ R, Stable p q R ∧ R s t :=
  ⟨fun h => ⟨_,complete p q,h⟩,fun ⟨r,k,h⟩ => sound p q r k s t h⟩

-- Convert a finite K11 task to a state machine with the task as its state.
def embed : Core A X (Task A X)
  | .done x => .ret x
  | .ask c k => .req c k

def mark : Task A X → Task A (Option X)
  | .done x => .done (some x)
  | .ask c k => .ask c (fun a => mark (k a))

inductive Fits : Nat → Task A X → Prop where
  | done (n x) : Fits (n+1) (.done x)
  | ask (n c) (k : A c → Task A X) (h : ∀ a, Fits n (k a)) : Fits (n+1) (.ask c k)

theorem finite {p : Task A X} {n : Nat} (h : Fits n p) : cut embed n p = mark p := by
  induction h with
  | done => rfl
  | ask n c k _ ih => exact congrArg (Task.ask c) (funext ih)

theorem runMark {W : Type} (w : WorldD A W) (t : Task A X) (s : W) :
    eval w (mark t) s = ((eval w t s).1.map some,(eval w t s).2) := by
  induction t generalizing s with
  | done => rfl
  | ask c k ih =>
    cases h : w s c with
    | mk a v => cases a <;> simp [mark,eval,h,ih]

def loop : Core (fun _ : Unit => Unit) Unit Unit :=
  fun _ => .req () (fun _ => ())
def ticks : Core (fun _ : Unit => Unit) Unit Nat :=
  fun n => .req () (fun _ => n+1)
def countdown : Core (fun _ : Unit => Unit) Unit Nat
  | 0 => .ret ()
  | n+1 => .req () (fun _ => n)
theorem forever (n : Nat) : Eqv loop ticks () n :=
  sound loop ticks (fun _ _ => True) (fun _ _ _ => .req _ _ _ (fun _ => trivial)) _ _ trivial

theorem noFixedBound (n : Nat) :
    cut loop n () = cut countdown n n ∧ cut loop (n+1) () ≠ cut countdown (n+1) n := by
  induction n with
  | zero => exact ⟨rfl,fun h => by cases h⟩
  | succ n ih =>
    refine ⟨congrArg (Task.ask ()) (funext fun _ => ih.1),?_⟩
    intro h
    rw [cut,cut] at h
    exact ih.2 (congrFun (eq_of_heq (Task.ask.inj h).2) ())
end Yuta.B6

namespace Yuta.B6
open K11.H.Boundary
variable {C X Y Z S T U : Type} {A : C → Type}
def right {V : Type} : Layer A Y T → Layer A Y (V ⊕ T)
  | .ret y => .ret y
  | .req c k => .req c (fun a => .inr (k a))

-- Composition introduces no extra external request or observation tick.
def seq (p : Core A X S) (q : Core A Y T) (f : X → T) : Core A Y (S ⊕ T)
  | .inr t => right (q t)
  | .inl s => match p s with
    | .ret x => right (q (f x))
    | .req c k => .req c (fun a => .inl (k a))

theorem tail (p : Core A X S) (q : Core A Y T) (f : X → T) (n : Nat) (t : T) :
    cut (seq p q f) n (.inr t) = cut q n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [cut,cut,seq]
    cases q t with
    | ret => rfl
    | req c k => exact congrArg (Task.ask c) (funext fun a => ih _)

theorem jump (p : Core A X S) (q : Core A Y T) (f : X → T) (n : Nat)
    {s : S} {x : X} (e : p s = .ret x) :
    cut (seq p q f) n (.inl s) = cut q n (f x) := by
  rw [← tail p q f]
  cases n with
  | zero => rfl
  | succ => rw [cut,cut,seq,seq,e]

def pureM (A : C → Type) (X : Type) : Core A X X := Layer.ret

theorem leftUnit (q : Core A Y T) (f : X → T) (x : X) :
    Eqv (seq (pureM A X) q f) q (.inl x) (f x) :=
  fun n => jump _ _ _ n rfl

theorem rightUnit (p : Core A X S) (s : S) :
    Eqv (seq p (pureM A X) id) p (.inl s) s := by
  intro n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [cut,cut,seq]
    cases p s with
    | ret => rfl
    | req c k => exact congrArg (Task.ask c) (funext fun a => ih _)

theorem assoc (p : Core A X S) (q : Core A Y T) (r : Core A Z U)
    (f : X → T) (g : Y → U) (s : S) :
    Eqv (seq (seq p q f) r g) (seq p (seq q r g) (Sum.inl ∘ f))
      (.inl (.inl s)) (.inl s) := by
  have aux (n : Nat) (t : T) :
      cut (seq (seq p q f) r g) n (.inl (.inr t)) = cut (seq q r g) n (.inl t) := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      cases e : q t with
      | ret y =>
        rw [jump _ _ _ _ (x := y) (by simp [seq,e,right]),jump _ _ _ _ e]
      | req c k =>
        rw [cut,cut,seq,seq,seq,e]
        exact congrArg (Task.ask c) (funext fun a => ih _)
  intro n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : p s with
    | ret x =>
      rw [jump _ _ _ _ e]
      change _ = cut (seq q r g) _ (.inl (f x))
      rw [← aux,cut,cut,seq,seq,seq,seq,e]
    | req c k =>
      rw [cut,cut,seq,seq,seq,e]
      exact congrArg (Task.ask c) (funext fun a => ih _)

-- Make return a terminal label. The empty reply set is essential here.
def Answer (A : C → Type) (X : Type) : X ⊕ C → Type
  | .inl _ => Empty
  | .inr c => A c
abbrev One (A : C → Type) (X S : Type) := Σ op : X ⊕ C, Answer A X op → S
def encode : Layer A X S → One A X S
  | .ret x => ⟨.inl x,fun a => nomatch a⟩
  | .req c k => ⟨.inr c,k⟩
def decode : One A X S → Layer A X S
  | ⟨.inl x,_⟩ => .ret x
  | ⟨.inr c,k⟩ => .req c k
theorem round (p : Layer A X S) : decode (encode p) = p := by cases p <;> rfl
theorem back (u : One A X S) : encode (decode u) = u := by
  obtain ⟨x|c,k⟩ := u
  · apply congrArg (fun j => (⟨.inl x,j⟩ : One A X S))
    funext a; cases a
  · rfl
end Yuta.B6

namespace Yuta.B6.Policy
open K11.H.Boundary K11.H.Authority
variable {S O P : Type}
abbrev Relation (S O : Type) := S → O → Prop
def enabledAt (r : Relation S O) (s : S) := ∃ o, r s o
def wp (r : Relation S O) (q : O → Prop) (s : S) :=
  enabledAt r s ∧ ∀ o, r s o → q o

theorem top (r : Relation S O) (s : S) :
    wp r (fun _ => True) s ↔ enabledAt r s :=
  ⟨And.left,fun h => ⟨h,fun _ _ => trivial⟩⟩
theorem recover (r : Relation S O) (s : S) (o : O) :
    r s o ↔ enabledAt r s ∧ ∀ q, wp r q s → q o := by
  exact ⟨fun h => ⟨⟨o,h⟩,fun _ k => k.2 o h⟩,
    fun ⟨e,h⟩ => h (r s) ⟨e,fun _ x => x⟩⟩
theorem separates (r d : Relation S O) (s : S) :
    (∀ q, wp r q s ↔ wp d q s) ↔ ∀ o, r s o ↔ d s o := by
  constructor
  · intro h o
    have e : enabledAt r s ↔ enabledAt d s := by rw [← top,← top,h]
    rw [recover r,recover d,e]
    simp only [h]
  · intro h q
    simp only [wp,enabledAt,h]
def chain (r : Relation S O) (d : Relation O P) : Relation S P :=
  fun s p => ∃ o, r s o ∧ d o p
theorem guardNeeded (r : Relation S O) (d : Relation O P) (s : S) (q : P → Prop) :
    wp r (wp d q) s ↔ wp (chain r d) q s ∧ ∀ o, r s o → enabledAt d o := by
  constructor
  · rintro ⟨⟨o,h⟩,k⟩
    obtain ⟨p,t⟩ := (k o h).1
    exact ⟨⟨⟨p,o,h,t⟩,fun a ⟨b,u,v⟩ => (k b u).2 a v⟩,fun _ e => (k _ e).1⟩
  · rintro ⟨⟨⟨_,o,h,_⟩,k⟩,l⟩
    exact ⟨⟨o,h⟩,fun b u => ⟨l b u,fun a v => k a ⟨b,u,v⟩⟩⟩
theorem hiddenBlock :
    let r : Relation Unit Bool := fun _ _ => True
    let d : Relation Bool Unit := fun b _ => b = true
    wp (chain r d) (fun _ => True) () ∧ ¬ wp r (wp d (fun _ => True)) () := by
  intro r d
  refine ⟨⟨⟨(),true,trivial,rfl⟩,fun _ _ => trivial⟩,?_⟩
  intro h
  obtain ⟨_,e⟩ := (h.2 false trivial).1
  cases e

def action (t : Ticket) (a : Action) : Relation Cell Cell :=
  fun s z => move s t a = some z
theorem grant (s : Cell) (t : Ticket) (a : Action) :
    wp (action t a) (fun _ => True) s ↔ May s t a := top _ _
theorem exits (s : Cell) (t : Ticket) :
    (wp (action t .resume) (fun _ => True) s ↔ t = s.ticket ∧ s.phase = .committed) ∧
    (wp (action t .recover) (fun _ => True) s ↔ t = s.ticket ∧ s.phase = .revoked) := by
  rw [grant,grant]
  exact (rights s t).2.2
end Yuta.B6.Policy

namespace Yuta.B6
open K11.H.Boundary K11.H.Authority
variable {C X L S T : Type} {A : C → Type}
-- Public footprint of a fixed starting state.
inductive Uses (p : Core A X S) (c : C) : S → Prop
  | now {s k} (e : p s = .req c k) : Uses p c s
  | later {s d k} (e : p s = .req d k) (b : A d) (u : Uses p c (k b)) : Uses p c s
inductive Seen (c : C) : Task A X → Prop
  | now (k) : Seen c (.ask c k)
  | later (d k) (a : A d) (u : Seen c (k a)) : Seen c (.ask d k)
theorem footprint (p : Core A X S) (s : S) (c : C) :
    Uses p c s ↔ ∃ n, Seen c (cut p n s) := by
  constructor
  · intro h
    induction h with
    | now e => exact ⟨1,by rw [cut,e]; exact .now _⟩
    | later e b _ ih =>
      obtain ⟨n,u⟩ := ih
      exact ⟨n+1,by rw [cut,e]; exact .later _ _ b u⟩
  · rintro ⟨n,h⟩
    induction n generalizing s with
    | zero => cases h
    | succ n ih =>
      rw [cut] at h
      cases e : p s with
      | ret => rw [e] at h; cases h
      | req d k =>
        rw [e] at h
        cases h with
        | now => exact .now e
        | later _ _ b u => exact .later e b (ih _ u)

theorem sameBoundary {p : Core A X S} {q : Core A X T} {s t}
    (e : Eqv p q s t) (c : C) : Uses p c s ↔ Uses q c t := by
  rw [footprint,footprint]
  simp only [e _]

namespace Upgrade
variable [DecidableEq C]
def wait (p : Core A X S) (c : C) (k : A c → S) (l : L) (n : Nat) :
    Pending A (Option X) L := ⟨c,fun a => cut p n (k a),l⟩

def nextStep (t : Ticket) (l : L) (task : Task A X) : Cell × Change A X L :=
  let r := advance (next t) l task
  (⟨next t,if r.1.slot.isSome then .ready else .owned⟩,r)

omit [DecidableEq C] in
theorem inject (t : Ticket) (l : L) (x y : Task A X) :
    nextStep t l x = nextStep t l y → x = y := by
  cases x <;> cases y <;> simp [nextStep,advance]

def after (t : Ticket) (l : L) (p : Core A X S) (c : C) (k : A c → S)
    (n : Nat) (a : A c) :=
  deliverDecision t (.success c a) ⟨t,some (wait p c k l n)⟩

theorem migration (t : Ticket) (l : L) (p : Core A X S) (q : Core A X T)
    (c : C) (k : A c → S) (j : A c → T) :
    (∀ n a, after t l p c k n a = after t l q c j n a) ↔
      ∀ a, Eqv p q (k a) (j a) := by
  have one {R : Type} (f : Core A X R) (g : A c → R) (n : Nat) (a : A c) :
      after t l f c g n a = some (nextStep t l (cut f n (g a))) :=
    successStored t (wait f c g l n) a
  constructor
  · intro h a n
    have e := h n a
    rw [one,one] at e
    exact inject t l _ _ (Option.some.inj e)
  · intro h n a
    rw [one,one,h a n]
theorem cancel (t : Ticket) (l : L) (p : Core A X S) (c : C) (k : A c → S) (n : Nat) :
    deliverDecision t (.canceled c) ⟨t,some (wait p c k l n)⟩ =
      some (⟨next t,.owned⟩,⟨next t,none⟩,[(none,l)]) :=
  canceledStored t (wait p c k l n)
end Upgrade
end Yuta.B6

namespace Yuta.B6
open K11.H.Boundary K11.H.Authority
variable {C X S T : Type} {A : C → Type}
def approx (p : Core A X S) (q : Core A X T) (n : Nat) (s : S) (t : T) :=
  cut p n s = cut q n t

theorem unfoldEq (p : Core A X S) (q : Core A X T) (n : Nat) (s : S) (t : T) :
    approx p q (n+1) s t ↔ Agree (approx p q n) (p s) (q t) := by
  constructor
  · intro h
    unfold approx at h
    rw [cut,cut] at h
    cases e : p s <;> cases f : q t <;> rw [e,f] at h
    · cases h; exact .ret _
    · cases h
    · cases h
    · rename_i c k d l
      have cd := (Task.ask.inj h).1
      subst d
      exact .req _ _ _ (fun a => congrFun (eq_of_heq (Task.ask.inj h).2) a)
  · intro h
    unfold approx
    rw [cut,cut]
    generalize p s = u at h ⊢
    generalize q t = v at h ⊢
    cases h with
    | ret => rfl
    | req c k l r => exact congrArg (Task.ask c) (funext fun a => r a)

theorem shrink (p : Core A X S) (q : Core A X T) (n : Nat) :
    ∀ s t, approx p q (n+1) s t → approx p q n s t := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro s t h
    rw [unfoldEq] at h ⊢
    generalize p s = u at h ⊢
    generalize q t = v at h ⊢
    cases h with
    | ret => exact .ret _
    | req c k l r => exact .req _ _ _ (fun a => ih _ _ (r a))

theorem fixed (p : Core A X S) (q : Core A X T) (n : Nat)
    (h : ∀ s t, approx p q n s t → approx p q (n+1) s t) (s : S) (t : T) :
    Eqv p q s t ↔ approx p q n s t :=
  ⟨fun e => e n,sound p q (approx p q n) (fun x y e => (unfoldEq p q n x y).mp (h x y e)) s t⟩

-- Strict drops must eliminate at least one remaining pair, even with duplicates.
theorem finiteDepth (p : Core A X S) (q : Core A X T) (all : List (S × T))
    (cover : ∀ s t, (s,t) ∈ all) :
    ∀ s t, Eqv p q s t ↔ approx p q all.length s t := by
  classical
  let rest (n : Nat) := all.filter fun v => decide (approx p q n v.1 v.2)
  have mem (n : Nat) (s t) : (s,t) ∈ rest n ↔ approx p q n s t := by
    simp [rest,cover]
  have down (n : Nat) (s t) : (s,t) ∈ rest (n+1) → (s,t) ∈ rest n := by
    rw [mem,mem]; exact shrink _ _ _ _ _
  have aux (xs : List (S × T)) (n : Nat) (sub : ∀ s t, (s,t) ∈ rest n → (s,t) ∈ xs) :
      ∀ s t, Eqv p q s t ↔ approx p q (n+xs.length) s t := by
    generalize hx : xs.length = len
    induction len generalizing xs n with
    | zero =>
      intro s t
      refine ⟨fun e => e _,fun e => ?_⟩
      have h := sub s t ((mem _ _ _).mpr e)
      simp [List.eq_nil_of_length_eq_zero hx] at h
    | succ len ih =>
      by_cases h : ∀ s t, approx p q n s t → approx p q (n+1) s t
      · intro s t
        refine ⟨fun e => e _,fun e => (fixed p q n h s t).mpr ?_⟩
        have back (k : Nat) : approx p q (n+k) s t → approx p q n s t := by
          induction k with
          | zero => exact id
          | succ k hk => exact fun z => hk (shrink p q _ s t z)
        exact back _ e
      · have ex : ∃ s t, approx p q n s t ∧ ¬ approx p q (n+1) s t := by
          exact Classical.byContradiction fun no => h fun s t e => Classical.byContradiction
            fun bad => no ⟨s,t,e,bad⟩
        obtain ⟨a,b,u,v⟩ := ex
        have member := sub a b ((mem _ _ _).mpr u)
        have size := List.length_erase_of_mem member
        have result := ih (xs.erase (a,b)) (n+1) (by
          intro s t z
          have ne : (s,t) ≠ (a,b) := by
            rintro e; cases e; exact v ((mem _ _ _).mp z)
          exact (List.mem_erase_of_ne ne).mpr (sub _ _ (down _ _ _ z))) (by omega)
        rw [show n+(len+1) = n+1+len by omega]
        exact result
  simpa using aux all 0 (fun s t _ => cover s t)
end Yuta.B6

namespace Yuta.B6.Check
open K11.H.Boundary
abbrev CPU (X S : Type) := Core (fun _ : Nat => Bool) X S
inductive Instr (X S : Type)
  | stop (x : X)
  | ask (label : Nat) (yes no : S)
def compile {X S : Type} (code : S → Instr X S) : CPU X S := fun s =>
  match code s with
  | .stop x => .ret x
  | .ask c y n => .req c (fun b => if b then y else n)
variable {X S T : Type}
def quote (p : CPU X S) (s : S) : Instr X S :=
  match p s with
  | .ret x => .stop x
  | .req c k => .ask c (k true) (k false)
theorem coverage (p : CPU X S) : compile (quote p) = p := by
  funext s
  unfold compile quote
  cases p s with
  | ret => rfl
  | req c k =>
    apply congrArg (Layer.req c)
    funext b
    cases b <;> rfl

variable [DecidableEq X] [DecidableEq S] [DecidableEq T]
def test (p : CPU X S) (q : CPU X T) (pairs : List (S × T)) (v : S × T) : Bool :=
  match p v.1, q v.2 with
  | .ret x,.ret y => decide (x = y)
  | .req c k,.req d l => decide (c = d) && decide ((k true,l true) ∈ pairs) &&
      decide ((k false,l false) ∈ pairs)
  | _,_ => false
theorem testSpec (p : CPU X S) (q : CPU X T) (pairs : List (S × T)) (s : S) (t : T) :
    test p q pairs (s,t) = true ↔ Agree (fun x y => (x,y) ∈ pairs) (p s) (q t) := by
  simp only [test]
  cases p s <;> cases q t
  · simp only [decide_eq_true_eq]
    constructor
    · rintro rfl; exact .ret _
    · intro h; cases h; rfl
  · constructor <;> intro h <;> cases h
  · constructor <;> intro h <;> cases h
  · simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨rfl,h⟩,k⟩
      apply Agree.req
      intro b
      cases b <;> assumption
    · intro h
      cases h with
      | req _ _ _ k => exact ⟨⟨rfl,k true⟩,k false⟩

def prune (p : CPU X S) (q : CPU X T) (pairs : List (S × T)) :
    Nat → List (S × T)
  | 0 => pairs
  | n+1 => let prev := prune p q pairs n; prev.filter (test p q prev)
theorem exactPrune (p : CPU X S) (q : CPU X T) (pairs : List (S × T))
    (cover : ∀ s t, (s,t) ∈ pairs) (n : Nat) (s : S) (t : T) :
    (s,t) ∈ prune p q pairs n ↔ approx p q n s t := by
  induction n generalizing s t with
  | zero => exact ⟨fun _ => rfl,fun _ => cover _ _⟩
  | succ n ih =>
    rw [prune,List.mem_filter,testSpec,ih]
    have eq : (fun x y => (x,y) ∈ prune p q pairs n) = approx p q n :=
      funext fun x => funext fun y => propext (ih x y)
    rw [eq,← unfoldEq]
    exact ⟨And.right,fun h => ⟨shrink p q n s t h,h⟩⟩
def check (p : CPU X S) (q : CPU X T) (pairs : List (S × T)) (s : S) (t : T) :=
  decide ((s,t) ∈ prune p q pairs pairs.length)
theorem certified (p : CPU X S) (q : CPU X T) (pairs : List (S × T))
    (cover : ∀ s t, (s,t) ∈ pairs) (s : S) (t : T) :
    check p q pairs s t = true ↔ Eqv p q s t := by
  rw [check,decide_eq_true_eq,exactPrune p q pairs cover,finiteDepth p q pairs cover]
end Yuta.B6.Check

namespace Yuta.B6.Online
open K11.H.Boundary Check
variable {S X L : Type}
-- Version identifiers can be part of S. An update preserves the ticket and escrow.
abbrev Slot (S L : Type) := Option (Nat × S × L)
abbrev Pool (S L : Type) := Nat → Slot S L
inductive Input (S : Type) where
  | answer (t : Ticket) (op : Nat) (value : Option Bool)
  | patch (session : Nat) (f : S → S)
abbrev Payment (X L : Type) := Option X × L
def beginAt (p : CPU X S) (gen : Nat) (s : S) (l : L) : Slot S L × List (Payment X L) :=
  match p s with
  | .ret x => (none,[(some x,l)])
  | .req _ _ => (some (gen,s,l),[])
def respond (p : CPU X S) (z : Slot S L) (g c : Nat) (v : Option Bool) :
    Slot S L × List (Payment X L) :=
  match z with
  | none => (none,[])
  | some (n,s,l) =>
    match p s with
    | .ret _ => (z,[])
    | .req d k =>
      if g = n ∧ c = d then
        match v with
        | none => (none,[(none,l)])
        | some b => beginAt p (n+1) (k b) l
      else (z,[])

def setAt (h : Pool S L) (i : Nat) (v : Slot S L) : Pool S L :=
  fun j => if j = i then v else h j
def modify (z : Slot S L) (f : S → S) : Slot S L :=
  z.map fun (g,s,l) => (g,f s,l)
def play (p : CPU X S) : List (Input S) → Pool S L → Pool S L × List (Payment X L)
  | [],h => (h,[])
  | .patch i f :: xs,h => play p xs (setAt h i (modify (h i) f))
  | .answer t c v :: xs,h =>
    let z := respond p (h t.session) t.generation c v
    let r := play p xs (setAt h t.session z.1)
    (r.1,z.2 ++ r.2)
def skip : List (Input S) → List (Input S) :=
  List.filter (fun e => match e with | .answer .. => true | .patch .. => false)

inductive Same (p : CPU X S) : Slot S L → Slot S L → Prop
  | empty : Same p none none
  | live (g l s t) (e : Eqv p p s t) : Same p (some (g,s,l)) (some (g,t,l))

def allowed (p : CPU X S) : Input S → Prop
  | .answer .. => True
  | .patch _ f => ∀ s, Eqv p p (f s) s

theorem startEq (p : CPU X S) (g : Nat) (l : L) {s t} (e : Eqv p p s t) :
    Same p (beginAt p g s l).1 (beginAt p g t l).1 ∧
    (beginAt p g s l).2 = (beginAt p g t l).2 := by
  have a := complete p p _ _ e
  unfold beginAt
  generalize p s = u at a ⊢
  generalize p t = v at a ⊢
  cases a with
  | ret => exact ⟨.empty,rfl⟩
  | req => exact ⟨.live _ _ _ _ e,rfl⟩

theorem stepEq (p : CPU X S) {a b : Slot S L} (h : Same p a b) (g c : Nat) (v : Option Bool) :
    Same p (respond p a g c v).1 (respond p b g c v).1 ∧
    (respond p a g c v).2 = (respond p b g c v).2 := by
  cases h with
  | empty => exact ⟨.empty,rfl⟩
  | live n l s t e =>
    have a := complete p p _ _ e
    simp only [respond]
    generalize p s = u at a ⊢
    generalize p t = w at a ⊢
    cases a with
    | ret => exact ⟨.live _ _ _ _ e,rfl⟩
    | req d k j r =>
      by_cases ok : g = n ∧ c = d
      · simp only [ok]
        cases v with
        | none => exact ⟨.empty,rfl⟩
        | some b => exact startEq p _ _ (r b)
      · simp only [ok,↓reduceIte]
        exact ⟨.live _ _ _ _ e,trivial⟩

theorem updates (p : CPU X S) (xs : List (Input S)) (h k : Pool S L)
    (rel : ∀ i, Same p (h i) (k i)) (ok : ∀ e ∈ xs, allowed p e) :
    (∀ i, Same p ((play p xs h).1 i) ((play p (skip xs) k).1 i)) ∧
    (play p xs h).2 = (play p (skip xs) k).2 := by
  induction xs generalizing h k with
  | nil => exact ⟨rel,rfl⟩
  | cons e xs ih =>
    have rest := fun a ha => ok a (List.mem_cons_of_mem _ ha)
    cases e with
    | patch i f =>
      have hf : ∀ s, Eqv p p (f s) s := ok (.patch i f) (by simp)
      apply ih _ k _ rest
      intro j
      by_cases hj : j = i
      · subst j
        simp only [setAt,↓reduceIte]
        have r := rel i
        generalize h i = a at r ⊢
        generalize k i = b at r ⊢
        cases r with
        | empty => exact .empty
        | live g l s t r =>
          exact .live _ _ _ _ (fun n => (hf s n).trans (r n))
      · simpa [setAt,hj] using rel j
    | answer t c v =>
      obtain ⟨e,w⟩ := stepEq p (rel t.session) t.generation c v
      have r := ih (setAt h t.session (respond p (h t.session) t.generation c v).1)
        (setAt k t.session (respond p (k t.session) t.generation c v).1)
        (by intro i; by_cases a : i = t.session
            · subst i; simpa [setAt] using e
            · simpa [setAt,a] using rel i) rest
      exact ⟨r.1,congrArg₂List w r.2⟩
  where
    congrArg₂List {a b c d : List (Payment X L)} (u : a = b) (v : c = d) : a ++ c = b ++ d := by rw [u,v]
end Yuta.B6.Online

namespace Yuta.B6.Online
open Check
variable {S X L : Type} [DecidableEq S] [DecidableEq X]
def pass (p : CPU X S) (states : List S) (pairs : List (S × S)) (e : Input S) :=
  match e with
  | .answer .. => true
  | .patch _ f => states.all fun s => Check.check p p pairs (f s) s

theorem verified (p : CPU X S) (states : List S) (pairs : List (S × S))
    (all : ∀ s, s ∈ states) (cover : ∀ s t, (s,t) ∈ pairs)
    (xs : List (Input S)) (h : Pool S L)
    (cert : xs.all (pass p states pairs) = true) :
    (∀ i, Same p ((play p xs h).1 i) ((play p (skip xs) h).1 i)) ∧
    (play p xs h).2 = (play p (skip xs) h).2 := by
  apply updates
  · intro i
    cases h i with
    | none => exact .empty
    | some z => exact .live _ _ _ _ (fun _ => rfl)
  · intro a ha
    have z := List.all_eq_true.mp cert a ha
    cases a with
    | answer => trivial
    | patch i f =>
      intro s
      exact (certified p p pairs cover _ _).mp (List.all_eq_true.mp z s (all s))
end Yuta.B6.Online
#print axioms Yuta.B6.bisim
#print axioms Yuta.B6.assoc
#print axioms Yuta.B6.finiteDepth
#print axioms Yuta.B6.Check.certified
#print axioms Yuta.B6.Online.verified
#print axioms Yuta.B6.Upgrade.migration
#print axioms Yuta.B6.Policy.guardNeeded

namespace Yuta.B6.Online
open K11.H.Boundary Check
variable {S X L : Type}
variable (price : L → Nat)
def heldValue (z : Slot S L) :=
  match z with
  | none => 0
  | some (_,_,l) => price l
def paid (xs : List (Payment X L)) := (xs.map (fun z => price z.2)).sum
def stock (ids : List Nat) (h : Pool S L) := (ids.map (fun i => heldValue price (h i))).sum

theorem balance (p : CPU X S) (z : Slot S L) (g c : Nat) (v : Option Bool) :
    let r := respond p z g c v
    heldValue price r.1 + paid price r.2 = heldValue price z := by
  cases z with
  | none => rfl
  | some z =>
    obtain ⟨n,s,l⟩ := z
    cases e : p s with
    | ret => simp [respond,e,paid]
    | req d k =>
      by_cases a : g = n ∧ c = d
      · cases v with
        | none => simp [respond,e,a,paid,heldValue]
        | some b => cases f : p (k b) <;> simp [respond,e,a,beginAt,f,paid,heldValue]
      · simp [respond,e,a,paid]

theorem other (ids : List Nat) (h : Pool S L) (i : Nat) (z : Slot S L) (absent : i ∉ ids) :
    stock price ids (setAt h i z) = stock price ids h := by
  unfold stock
  apply congrArg List.sum
  apply List.map_congr_left
  intro j m
  have ne : j ≠ i := by rintro rfl; contradiction
  simp [setAt,ne]
theorem replace (ids : List Nat) (h : Pool S L) (i : Nat) (z : Slot S L)
    (nd : ids.Nodup) (mem : i ∈ ids) :
    stock price ids (setAt h i z) + heldValue price (h i) =
    stock price ids h + heldValue price z := by
  induction ids with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have cons (u : Pool S L) : stock price (j::js) u = heldValue price (u j) + stock price js u := rfl
    rw [cons,cons]
    by_cases a : j = i
    · subst j; rw [other price js h i z out]; simp [setAt]; omega
    · have r := ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm a))
      rw [show setAt h i z j = h j by simp [setAt,a]]; omega

def key : Input S → Nat
  | .answer t _ _ => t.session
  | .patch i _ => i

theorem conservation (p : CPU X S) (xs : List (Input S)) (h : Pool S L)
    (ids : List Nat) (nd : ids.Nodup) (scope : ∀ a ∈ xs, key a ∈ ids) :
    stock price ids (play p xs h).1 + paid price (play p xs h).2 = stock price ids h := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih =>
    have m := scope a (by simp)
    have cont := fun h => ih h (fun x e => scope x (List.mem_cons_of_mem _ e))
    cases a with
    | patch i f =>
      let z := modify (h i) f
      have eq := replace price ids h i z nd m
      have same : heldValue price z = heldValue price (h i) := by
        unfold z; cases h i <;> rfl
      rw [play,cont]
      rw [same] at eq
      exact Nat.add_right_cancel eq
    | answer t c v =>
      let r := respond p (h t.session) t.generation c v
      let u := setAt h t.session r.1
      have eq := replace price ids h t.session r.1 nd m
      have b := balance price p (h t.session) t.generation c v
      have z := cont u
      have plus (x y : List (Payment X L)) : paid price (x ++ y) = paid price x + paid price y := by
        simp [paid]
      change stock price ids (play p xs u).1 + paid price (r.2 ++ (play p xs u).2) = _
      rw [plus]
      change heldValue price r.1 + paid price r.2 = heldValue price (h t.session) at b
      change stock price ids u + _ = _ at eq
      omega
end Yuta.B6.Online
#print axioms Yuta.B6.Online.conservation
