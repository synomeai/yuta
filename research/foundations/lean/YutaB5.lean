import K11.H.Boundary

namespace Yuta.B5
open K11.H K11.H.Dialog
variable {C A X Y Z D B : Type}

theorem unitR (p : Prog C A X) : bind p Prog.ret = p := by
  induction p with
  | ret => rfl
  | ask c k ih => exact congrArg (Prog.ask c) (funext ih)

theorem assoc (p : Prog C A X) (k : X → Prog C A Y) (g : Y → Prog C A Z) :
    bind (bind p k) g = bind p (fun x => bind (k x) g) := by
  induction p with
  | ret => rfl
  | ask c f ih => exact congrArg (Prog.ask c) (funext ih)

def request (A : Type) (c : C) : Prog C A A := .ask c Prog.ret
abbrev Translation (C A D B : Type) := ∀ (X : Type), Prog C A X → Prog D B X
def compositional (t : Translation C A D B) : Prop :=
  (∀ {X : Type} (x : X), t _ (.ret x) = .ret x) ∧
  (∀ {X Y : Type} (p : Prog C A X) (k : X → Prog C A Y),
      t _ (bind p k) = bind (t _ p) (fun x => t _ (k x)))
def recover (t : Translation C A D B) (c : C) := t _ (request A c)

theorem lowerBind (f : C → Prog D B A) (p : Prog C A X) (k : X → Prog C A Y) :
    lower f (bind p k) = bind (lower f p) (fun x => lower f (k x)) := by
  induction p with
  | ret => rfl
  | ask c g ih =>
    simp only [Dialog.bind,lower,assoc]
    exact congrArg (bind (f c)) (funext ih)

theorem classification (t : Translation C A D B) :
    compositional t ↔ ∀ {X : Type} (p : Prog C A X), t _ p = lower (recover t) p := by
  constructor
  · rintro ⟨h,l⟩ X p
    induction p with
    | ret x => exact h x
    | ask c k ih =>
      change t _ (bind (request A c) k) = _
      rw [l,lower]
      exact congrArg (bind (recover t c)) (funext ih)
  · intro h
    constructor
    · intro X x; rw [h]; rfl
    · intro X Y p k
      rw [h,h,lowerBind]
      exact congrArg (bind _) (funext fun x => (h (k x)).symm)

theorem unique (t : Translation C A D B) (f : C → Prog D B A)
    (e : ∀ {X : Type} (p : Prog C A X), t _ p = lower f p) : recover t = f := by
  funext c
  unfold recover
  rw [e]
  exact unitR (f c)

theorem chain (f : C → Prog D B A) (g : D → Prog Z Y B) (p : Prog C A X) :
    lower g (lower f p) = lower (fun c => lower g (f c)) p := by
  induction p with
  | ret => rfl
  | ask c k ih =>
    rw [lower,lowerBind,lower]
    exact congrArg (bind _) (funext ih)

-- Probe a session with a finite reply list, retaining the command that blocked.
def tape (C A : Type) : Handler C A C (List A) := fun answers c =>
  match answers with
  | [] => ([c],none)
  | a::rest => ([c],some (a,rest))

theorem emptyAsk (c : C) (k : A → Prog C A X) :
    run (tape C A) (.ask c k) [] = ([c],none) := rfl

theorem peel (c : C) (k : A → Prog C A X) (a : A) (xs : List A) :
    run (tape C A) (.ask c k) (a::xs) =
      let z := run (tape C A) (k a) xs
      (c::z.1,z.2) := rfl

theorem separated (p q : Prog C A X) :
    (∀ xs, run (tape C A) p xs = run (tape C A) q xs) ↔ p = q := by
  constructor
  · intro h
    induction p generalizing q with
    | ret x =>
      cases q with
      | ret y => simpa [run] using h []
      | ask c k => have e := h []; rw [emptyAsk,run] at e; cases e
    | ask c k ih =>
      cases q with
      | ret x => have e := h []; rw [emptyAsk,run] at e; cases e
      | ask d l =>
        have cd : c = d := by simpa only [emptyAsk,Prod.mk.injEq,List.cons.injEq,and_true] using h []
        subst d
        apply congrArg (Prog.ask c)
        funext a
        apply ih a
        intro xs
        have e := h (a::xs)
        simp only [peel,Prod.mk.injEq,List.cons.injEq,true_and] at e
        exact Prod.ext e.1 e.2
  · rintro rfl _; rfl

theorem complete (p q : Prog C A X) :
    (∀ (S E : Type) (w : Handler C A E S) s, run w p s = run w q s) ↔ p = q := by
  constructor
  · intro h; exact (separated p q).mp (h _ _ (tape C A))
  · rintro rfl _ _ _ _; rfl
end Yuta.B5

namespace Yuta.B5
open K11.H K11.H.Dialog
namespace Learn
variable {C X : Type}
-- Answered calls emit nothing. An unanswered call records its command and stops.
def inspect (C : Type) : Handler C Bool C (List Bool) := fun xs c =>
  match xs with
  | [] => ([c],none)
  | b::bs => ([],some (b,bs))

abbrev Samples (C X : Type) := List Bool → Out C (X × List Bool)
def sample (p : Prog C Bool X) : Samples C X := run (inspect C) p
def readTree : Nat → Samples C X → Option (Prog C Bool X)
  | 0,_ => none
  | n+1,f =>
    match f [] with
    | ([],some (x,[])) => some (.ret x)
    | ([c],none) => do
      let l ← readTree n (fun xs => f (true::xs))
      let r ← readTree n (fun xs => f (false::xs))
      return .ask c (fun b => if b then l else r)
    | _ => none
def depth : Prog C Bool X → Nat
  | .ret _ => 1
  | .ask _ k => max (depth (k true)) (depth (k false)) + 1
theorem readAsk (c : C) (k : Bool → Prog C Bool X) (n : Nat) :
    readTree (n+1) (sample (.ask c k)) =
      (do let l ← readTree n (sample (k true))
          let r ← readTree n (sample (k false))
          return .ask c (fun b => if b then l else r)) := by
  rw [readTree]
  rfl
theorem reconstruct (p : Prog C Bool X) (n : Nat) :
    readTree n (sample p) = if depth p ≤ n then some p else none := by
  induction p generalizing n with
  | ret x => cases n with
    | zero => rfl
    | succ n => rw [ite_eq_left (show depth (Prog.ret x : Prog C Bool X) ≤ n+1 from Nat.succ_le_succ (Nat.zero_le _)),readTree]; rfl
  | ask c k ih =>
    cases n with
    | zero => simp [readTree,depth]
    | succ n =>
      rw [readAsk,ih,ih]
      have e : (fun b : Bool => if b then k true else k false) = k := by funext b; cases b <;> rfl
      by_cases l : depth (k true) ≤ n <;> by_cases r : depth (k false) ≤ n <;>
        simp [depth,Nat.max_le,l,r,e]
theorem restored (p : Prog C Bool X) :
    readTree (depth p) (sample p) = some p := by simp [reconstruct]
-- A restricted observation does not identify an unused branch.
def blind (b : Bool) : Prog Nat Bool Bool := .ask 0 fun a => .ret (a && b)
theorem tooWeak :
    run (echo false) (blind true) () = run (echo false) (blind false) () ∧
    run (echo true) (blind true) () ≠ run (echo true) (blind false) () := by
  exact ⟨rfl,fun h => by cases h⟩
end Learn
end Yuta.B5

namespace Yuta.B5.Live
open K11.H K11.H.Dialog
variable {S E C X : Type}
structure Packet where
  version : Bool
  payload : Bool
  deriving BEq, Repr
def send (v b : Bool) : Packet := ⟨v,xor v b⟩
def openAt (v : Bool) (p : Packet) := xor v p.payload
def pinned (p : Packet) := openAt p.version p
theorem codec (v b : Bool) : pinned (send v b) = b := by cases v <;> cases b <;> rfl
theorem exactVersion (v u b : Bool) : openAt u (send v b) = b ↔ u = v := by
  cases v <;> cases u <;> cases b <;> decide

-- A version may change between issuing a request and consuming the reply.
abbrev Decode := Bool → Packet → Bool
def adapt (w : Handler C Bool E S) (atSend atRead : S → C → Bool)
    (dec : Decode) : Handler C Bool E S := fun s c =>
  let z := w s c
  (z.1,z.2.map fun (b,t) => (dec (atRead s c) (send (atSend s c) b),t))

theorem criterion (dec : Decode) :
    (∀ v u b, dec u (send v b) = b) ↔
    ∀ {S E C X : Type} (w : Handler C Bool E S) (v u : S → C → Bool)
      (p : Prog C Bool X) s, run (adapt w v u dec) p s = run w p s := by
  constructor
  · intro h S E C X w v u p s
    have eq : adapt w v u dec = w := by
      funext a c
      unfold adapt
      cases w a c with
      | mk es r => cases r with
        | none => rfl
        | some pair => simp [h]
    rw [eq]
  · intro h v u b
    have e := h (echo b) (fun _ _ => v) (fun _ _ => u) (request Bool 0) ()
    exact congrArg Prod.fst (Option.some.inj (congrArg Prod.snd e) : (dec u (send v b),()) = (b,()))

def pin : Decode := fun _ p => pinned p
def now : Decode := openAt
def changed : Handler Nat Bool Nat Unit :=
  adapt (echo true) (fun _ _ => false) (fun _ c => c == 1) now
theorem bad :
    run (echo true) route () = ([1,2],some (.ok 1,())) ∧
    run changed route () = ([1,3],some (.ok 1,())) := ⟨rfl,rfl⟩

-- A finite interleaving of independent outstanding calls, indexed by ticket.
-- none is a failed response. Outer none means no pending call.
inductive Event where
  | issue (id : Nat) (reply : Option Bool)
  | update (v : Bool)
  | finish (id : Nat)
  deriving Repr
inductive Signal where
  | busy | missing | delivered (x : Option Bool)
  deriving BEq, Repr
abbrev Pool (T : Type) := Nat → Option (Option T)
def put (p : Pool X) (i : Nat) (x : Option (Option X)) : Pool X :=
  fun j => if j = i then x else p j
def schedule {T : Type} (enc : Bool → Bool → T) (dec : Bool → T → Bool) :
    List Event → Bool → Pool T → List Signal
  | [],_,_ => []
  | .update v :: xs,_,p => schedule enc dec xs v p
  | .issue i b :: xs,v,p =>
    match p i with
    | some _ => .busy :: schedule enc dec xs v p
    | none => schedule enc dec xs v (put p i (some (b.map (enc v))))
  | .finish i :: xs,v,p =>
    match p i with
    | none => .missing :: schedule enc dec xs v p
    | some b => .delivered (b.map (dec v)) :: schedule enc dec xs v (put p i none)

def view (p : Pool Packet) : Pool Bool := fun i => (p i).map (Option.map pinned)
theorem written (p : Pool Packet) (i : Nat) (x : Option (Option Packet)) :
    view (put p i x) = put (view p) i (x.map (Option.map pinned)) := by
  funext j; by_cases e : j = i <;> simp [view,put,e]

theorem serial (xs : List Event) (v : Bool) (p : Pool Packet) :
    schedule send pin xs v p = schedule (fun _ => id) (fun _ => id) xs v (view p) := by
  induction xs generalizing v p with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | update u => exact ih u p
    | issue i b =>
      cases h : p i with
      | none =>
        have e : view p i = none := by simp [view,h]
        simp only [schedule,h,e,ih,written,Option.map_some]
        cases b <;> simp [codec]
      | some z =>
        have e : view p i = some (z.map pinned) := by simp [view,h]
        simp only [schedule,h,e,ih]
    | finish i =>
      cases h : p i with
      | none =>
        have e : view p i = none := by simp [view,h]
        simp only [schedule,h,e,ih]
      | some z =>
        have e : view p i = some (z.map pinned) := by simp [view,h]
        simp only [schedule,h,e,ih,written,Option.map_none,Option.map_id]
        rfl
end Yuta.B5.Live

namespace Yuta.B5.Update
open K11.H K11.H.Dialog
abbrev Config := Nat → Nat
inductive Op where
  | call (c : Nat)
  | install (f : Config)

-- Installation changes the translation of subsequent operations in this program.
def runtime (w : Handler Nat Bool Nat Unit) : Handler Op Bool Nat Config :=
  fun f op => match op with
  | .call c => let z := w () (f c); (z.1,z.2.map (fun p => (p.1,f)))
  | .install g => ([],some (true,g))

-- Specialize each continuation with the configuration in force there.
def specialize {X : Type} : Prog Op Bool X → Config → Prog Nat Bool (X × Config)
  | .ret x,f => .ret (x,f)
  | .ask (.call c) k,f => .ask (f c) fun b => specialize (k b) f
  | .ask (.install g) k,_ => specialize (k true) g

def erase {X : Type} (o : Out Nat ((X × Config) × Unit)) : Out Nat (X × Config) :=
  (o.1,o.2.map Prod.fst)

theorem compile {X : Type} (w : Handler Nat Bool Nat Unit) (p : Prog Op Bool X) (f : Config) :
    run (runtime w) p f = erase (run w (specialize p f) ()) := by
  induction p generalizing f with
  | ret => rfl
  | ask op k ih =>
    cases op with
    | install g => exact ih true g
    | call c =>
      simp only [run,specialize,runtime]
      cases w () (f c) with
      | mk events opt =>
        cases opt with
        | none => rfl
        | some t =>
          obtain ⟨b,⟨⟩⟩ := t
          simp only [Option.map_some,cont,ih]
          rfl

def self : Prog Op Bool Bool :=
  bind (request Bool (.call 1)) fun b =>
    bind (request Bool (.install (fun _ => if b then 2 else 3))) fun _ =>
      request Bool (.call 1)
theorem changes (b : Bool) :
    (run (runtime (echo b)) self id).1 = [1,if b then 2 else 3] := rfl
end Yuta.B5.Update

namespace Yuta.B5.Laws
open K11.H K11.H.Dialog
-- A return-preserving edit which suppresses only the first request.
def first : Translation Nat Bool Nat Bool := fun _ p =>
  match p with
  | .ret x => .ret x
  | .ask _ k => k true
theorem firstKeeps (X : Type) (x : X) : first X (.ret x) = .ret x := rfl
theorem notLocal : ¬ compositional first := by
  intro h
  have e := h.2 (request Bool 1) (fun _ => request Bool 2)
  change Prog.ask 2 (Prog.ret : Bool → Prog Nat Bool Bool) = .ret true at e
  cases e

def block : Translation Nat Bool Unit Empty := fun _ _ => .ask () (fun a => nomatch a)
theorem blockBind {X Y : Type} (p : Prog Nat Bool X) (k : X → Prog Nat Bool Y) :
    block _ (bind p k) = bind (block _ p) (fun x => block _ (k x)) := by
  apply congrArg (Prog.ask ())
  funext a
  cases a
theorem blockReturn : block Unit (.ret ()) ≠ .ret () := by intro h; cases h

-- A specification may allow several distinct runs at the same boundary.
def choice (x : Bool) := x = true ∨ x = false
theorem relationNeeded : ¬ ∃ f : Unit → Bool, ∀ b, choice b ↔ f () = b := by
  rintro ⟨f,h⟩
  have eq := ((h true).mp (.inl rfl)).symm.trans ((h false).mp (.inr rfl))
  cases eq
end Yuta.B5.Laws

namespace Yuta.B5.Typed
open K11.H K10.Z
-- Logical substitution is a pure arrow, embedded into dialog composition.
variable {n m l : Nat} {g : Ctx n} {h : Ctx m} {j : Ctx l}
def build (a : Inst g h) (t : Term n) : Dialog.Prog Nat Bool (Term m) :=
  .ret (sub a.args t)
theorem links (a : Inst g h) (b : Inst h j) (t : Term n) :
    Dialog.bind (build a t) (build b) = build (link a b) t := by
  change Dialog.Prog.ret (sub b.args (sub a.args t)) = _
  rw [sub_sub]; rfl
theorem noHole (a : Inst g h) : build a (.univ 0) ≠ .ret (.univ 1) := by
  intro e
  cases e
end Yuta.B5.Typed

namespace Yuta.B5.Spec
open K11.H K11.H.Dialog
variable {I X Y Z C A : Type}
abbrev Arrow (C A I X : Type) := I → Prog C A X
abbrev Req (C A I X : Type) := Arrow C A I X → Prop
def seq (f : Arrow C A I X) (g : Arrow C A X Y) : Arrow C A I Y :=
  fun i => bind (f i) g
def product (p : Req C A I X) (q : Req C A X Y) : Req C A I Y :=
  fun z => ∃ f g, p f ∧ q g ∧ seq f g = z
def singleton (f : Arrow C A I X) : Req C A I X := fun x => x = f
theorem compose (f : Arrow C A I X) (g : Arrow C A X Y) :
    product (singleton f) (singleton g) = singleton (seq f g) := by
  funext z
  apply propext
  simp [product,singleton,eq_comm]
theorem assocSpec (p : Req C A I X) (q : Req C A X Y) (r : Req C A Y Z) :
    product (product p q) r = product p (product q r) := by
  have law (f : Arrow C A I X) (g : Arrow C A X Y) (k : Arrow C A Y Z) :
      seq (seq f g) k = seq f (seq g k) := funext fun i => assoc (f i) g k
  funext z
  apply propext
  constructor
  · rintro ⟨_,k,⟨f,g,u,v,rfl⟩,w,rfl⟩
    exact ⟨f,_,u,⟨g,k,v,w,rfl⟩,(law f g k).symm⟩
  · rintro ⟨f,_,u,⟨g,k,v,w,rfl⟩,rfl⟩
    exact ⟨_,k,⟨f,g,u,v,rfl⟩,w,law f g k⟩
theorem refine {p p' : Req C A I X} {q q' : Req C A X Y}
    (l : ∀ f, p' f → p f) (r : ∀ g, q' g → q g) :
    ∀ z, product p' q' z → product p q z := by
  rintro z ⟨f,g,u,v,e⟩
  exact ⟨f,g,l f u,r g v,e⟩
end Yuta.B5.Spec
#print axioms Yuta.B5.classification
#print axioms Yuta.B5.complete
#print axioms Yuta.B5.Learn.reconstruct
#print axioms Yuta.B5.Live.criterion
#print axioms Yuta.B5.Live.serial
#print axioms Yuta.B5.Update.compile
#print axioms Yuta.B5.Typed.links
#print axioms Yuta.B5.Spec.assocSpec

namespace Yuta.B5
open K11.H K11.H.Dialog
variable {C A D B S U E : Type}
theorem probeRun (w : Handler C A E S) (c : C) (s : S) :
    run w (request A c) s = w s c := by
  unfold request
  rw [run]
  cases w s c with
  | mk es r => cases r <;> simp [cont,run]

-- Full semantic preservation by a compositional transformation can be checked
-- exactly on the generator commands, including logs on failure.
theorem generatorTest (t : Translation C A D B) (h : compositional t)
    (w : Handler C A E S) (v : Handler D B E U) (R : S → U → Prop) :
    Valid w v R (recover t) ↔
      ∀ {X : Type} (p : Prog C A X) s u, R s u →
        Related (Result R) (run w p s) (run v (t X p) u) := by
  constructor
  · intro ok X p s u r
    rw [(classification t).mp h p]
    exact preserve ok p r
  · intro ok s u c r
    have e := ok (request A c) s u r
    rw [probeRun] at e
    exact e
end Yuta.B5
#print axioms Yuta.B5.generatorTest

namespace Yuta.B5.Boundary
open K11.H K11.H.Dialog K11.H.Boundary
variable {C S X L : Type} {A : C → Type}
abbrev Plain (C S : Type) := WorldD (fun _ : C => Bool) S

def encoded (w : Plain C S) (pack : S → (c : C) → Bool → A c) : WorldD A S :=
  fun s c => ((w s c).1.map (pack s c),(w s c).2)

theorem transparent (w : Plain C S) (pack : S → (c : C) → Bool → A c)
    (read : (c : C) → A c → Bool) (ok : ∀ s c b, read c (pack s c b) = b)
    (p : Prog C Bool X) (s : S) :
    eval (encoded w pack) (adapt read p) s = eval w (adapt (fun _ => id) p) s := by
  induction p generalizing s with
  | ret => rfl
  | ask c k ih =>
    cases e : w s c with
    | mk a u => cases a <;> simp [adapt,eval,encoded,e,ok,ih]

theorem escrow [DecidableEq C] (w : Plain C S) (pack : S → (c : C) → Bool → A c)
    (read : (c : C) → A c → Bool) (ok : ∀ s c b, read c (pack s c b) = b)
    (p : Prog C Bool X) (s : S) (t : Ticket) (l : L) :
    let task := adapt read p
    let result := deliver (advance t l task) (replies (encoded w pack) task s t)
    result.1.slot = none ∧ result.2 = [((eval w (adapt (fun _ => id) p) s).1,l)] := by
  rw [← transparent w pack read ok p s]
  exact responsive _ _ _ _ _
end Yuta.B5.Boundary
#print axioms Yuta.B5.Boundary.escrow

namespace Yuta.B5.Live
variable {V W M : Type}
-- If the wire payload cannot be rewritten, metadata must separate exactly
-- the collisions which would require different answers.
theorem metadata (enc : V → Bool → W) (tag : V → M) :
    (∃ dec : M → W → Bool, ∀ v b, dec (tag v) (enc v b) = b) ↔
    ∀ v u b a, tag v = tag u → enc v b = enc u a → b = a := by
  constructor
  · rintro ⟨dec,h⟩ v u b a e f
    calc
      b = dec (tag v) (enc v b) := (h v b).symm
      _ = dec (tag u) (enc u a) := by rw [e,f]
      _ = a := h u a
  · intro h
    classical
    refine ⟨fun m w => decide (∃ v, tag v = m ∧ enc v true = w),?_⟩
    intro v b
    cases b with
    | true => exact decide_eq_true ⟨v,rfl,rfl⟩
    | false =>
      apply decide_eq_false
      rintro ⟨u,e,f⟩
      cases h u v true false e f

theorem oneBit (tag : Bool → M) :
    (∃ dec : M → Bool → Bool, ∀ v b, dec (tag v) (xor v b) = b) ↔ tag false ≠ tag true := by
  rw [metadata]
  constructor
  · intro h e; cases h false true false true e rfl
  · intro h v u b a e f
    cases v <;> cases u <;> cases b <;> cases a <;> simp_all

-- A different design translates the pending data before discarding the old tag.
def migrate (toV : Bool) (p : Packet) := send toV (pinned p)
theorem rewriteSafe (u : Bool) (p : Packet) : openAt u (migrate u p) = pinned p :=
  codec u (pinned p)
theorem migrations (u v : Bool) (p : Packet) : migrate v (migrate u p) = migrate v p := by
  simp [migrate,codec]
end Yuta.B5.Live

namespace Yuta.B5
open K11.H K11.H.Dialog
variable {C A X : Type}
-- The generator condition does not follow from a single chosen interpreter.
theorem generating (c : C) (k : A → Prog C A X) :
    Prog.ask c k = bind (request A c) k := rfl
theorem leftUnit {Y : Type} (x : X) (k : X → Prog C A Y) : bind (.ret x) k = k x := rfl
-- Even observing every execution does not choose a policy for allowed edits.
structure Installed where
  current : Prog Nat Bool Bool
  writable : Bool
def deploy (d : Installed) (p : Prog Nat Bool Bool) :=
  if d.writable then {d with current := p} else d
theorem policyIndependent (p q : Prog Nat Bool Bool) (hne : p ≠ q) :
    let x := Installed.mk p true
    let y := Installed.mk p false
    (∀ (S E : Type) (w : Handler Nat Bool E S) s, run w x.current s = run w y.current s) ∧
    (deploy x q).current = q ∧ ¬ ∃ r, (deploy y r).current = q := by
  exact ⟨fun _ _ _ _ => rfl,rfl,fun ⟨_,e⟩ => hne e⟩
end Yuta.B5
#print axioms Yuta.B5.Live.metadata
#print axioms Yuta.B5.Live.oneBit
