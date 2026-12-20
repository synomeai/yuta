import research.K77Linear

namespace Research.K78
open Yuta.K7
abbrev Heap := Bool → Nat
abbrev Permit := Nat → Bool → Bool
abbrev Ticket := Bool × Nat

def bump (h : Heap) (b : Bool) : Heap := fun j => if j = b then h j + 1 else h j
def ticket (g : Heap) (b : Bool) : Ticket := (b,g b)

-- The abstract payload type, one live result, and two erased linear receipts.
def ctx := Ctx.bind (.bind (.bind (.bind .nil .ghostReuse (.univ 0))
  .linear (.var 0)) .erased (.var 1)) .erased (.var 2)
def receipts : Term 4 := .sigma .erased .erased (.var 3) (.var 4)
def pack (i j : Fin 4) : Term 4 :=
  .pack (.sigma .linear .erased (.var 3) (wk receipts)) (.var 2)
    (.pack receipts (.var i) (.var j))
def leaf := pack 1 0
def payload (v : Nat) := Value.pair (some (.atom v)) none
theorem emitted : compile 16 ctx leaf = some (.pack (some (.var 0)) none) := rfl
example : (compile 16 ctx (pack 0 0)).isNone := rfl

inductive Cmd where
  | peek
  | put (b : Bool) (t : Ticket)
def sig : K76.Interface Unit := ⟨fun _ => Cmd,fun _ => Bool,fun _ _ => ()⟩
abbrev Tree := K76.Comp sig (fun _ => Bool)
abbrev Src := Tree ()
def ret (b : Bool) : Src := .ret b
def ask (c : Cmd) (k : Bool → Src) : Src := .ask c k

-- Both possible continuations must have a valid capability history.
def Valid {u : Unit} (g : Heap) : Tree u → Prop
  | .ret _ => True
  | .ask .peek k => ∀ b : Bool, Valid g (k b)
  | .ask (.put b t) k =>
    t = ticket g b ∧ Valid (bump g b) (k true) ∧ Valid g (k false)

structure World where
  data : Heap
  gen : Heap
  time : Nat
abbrev Obs := Heap × Nat × Value
def step (a : Permit) (c : Cmd) (w : World) : Option (Σ _ : Bool, Bool × World) :=
  match c with
  | .peek =>
    let b := decide (w.data false ≠ 0)
    some ⟨b,b,w⟩
  | .put b t =>
    if t = ticket w.gen b then
      if a w.time b then some ⟨true,true,⟨bump w.data b,bump w.gen b,w.time+1⟩⟩
      else some ⟨false,false,{ w with time := w.time+1 }⟩
    else none
def model (a : Permit) : K76.Handler sig (fun _ => World) (fun _ => Bool) Bool Obs where
  step := step a
  finish := fun b w => (w.data,w.time,payload (w.data b))

-- No ticket or epoch is carried by the machine.
inductive Instr where
  | stop (slot : Bool) (body : Code)
  | read (yes no : Instr)
  | write (b : Bool) (yes no : Instr)

def emitTree {u : Unit} (body : Code) : Tree u → Instr
  | .ret b => .stop b body
  | .ask .peek k => .read (emitTree body (k true)) (emitTree body (k false))
  | .ask (.put b _) k => .write b (emitTree body (k true)) (emitTree body (k false))

def build (x : Tree u) := (compile 16 ctx leaf).map (fun body => emitTree body x)

structure Provider (S : Type) where
  view : S → Heap
  get : S → Bool → Nat
  inc : S → Bool → S
  reads : ∀ s, get s = view s
  writes : ∀ s b, view (inc s b) = bump (view s) b

def direct : Provider Heap := ⟨id,id,bump,fun _ => rfl,fun _ _ => rfl⟩

-- Reversed fields, private successful-write counter.
structure Store where
  right : Nat
  left : Nat
  count : Nat
def decode (s : Store) : Heap := fun b => if b then s.right else s.left
def update (s : Store) (b : Bool) : Store :=
  if b then {s with right := s.right+1, count := s.count+1}
  else {s with left := s.left+1, count := s.count+1}
def packed : Provider Store :=
  ⟨decode,decode,update,fun _ => rfl,by intro s b; funext j; cases b <;> cases j <;> rfl⟩
def migrate (h : Heap) : Store := ⟨h true,h false,0⟩
theorem migration (h : Heap) : packed.view (migrate h) = h := by
  funext b; cases b <;> rfl

def exec (p : Provider S) (a : Permit) (s : S) (i : Nat) : Instr → Option (List Bool × Obs)
  | .stop b body => (Yuta.K7.run 4 [.atom (p.get s b)] body).map fun v => ([],p.view s,i,v)
  | .read y n =>
    let b := decide (p.get s false ≠ 0)
    (if b then exec p a s i y else exec p a s i n).map (K76.prepend b)
  | .write b y n =>
    if a i b then (exec p a (p.inc s b) (i+1) y).map (K76.prepend true)
    else (exec p a s (i+1) n).map (K76.prepend false)

def execute (p : Provider S) (a : Permit) (s : S) (i : Nat) (x : Tree u) :=
  (build x).bind (exec p a s i)

theorem correct (p : Provider S) (a : Permit) (x : Tree u) (g : Heap) (s : S) (i : Nat)
    (ok : Valid g x) :
    execute p a s i x = K76.run (model a) x ⟨p.view s,g,i⟩ := by
  simp only [execute,build,emitted,Option.map_some,Option.bind_some]
  induction x generalizing g s i with
  | ret b =>
    simp [emitTree,exec,K76.run,model,p.reads,payload,Yuta.K7.run]
  | ask c k ih =>
    erw [K76.run]
    change Cmd at c
    cases c with
    | peek =>
      cases e : decide (p.view s false ≠ 0) <;>
        simp only [emitTree,exec,p.reads,e,model,step] <;>
        first | exact congrArg (Option.map (K76.prepend true)) (ih true g s i (ok true))
              | exact congrArg (Option.map (K76.prepend false)) (ih false g s i (ok false))
    | put b t =>
      obtain ⟨eq,y,n⟩ := ok
      cases e : a i b <;> simp [emitTree,exec,model,step,e,eq,
        ih true _ (p.inc s b) (i+1) y,ih false g s (i+1) n,p.writes]
end Research.K78

namespace Research.K78
open Yuta.K7

-- A client guarantee can mention any projection of the shared observation.
theorem replace {p : Provider S} {q : Provider T} {s : S} {t : T}
    (same : p.view s = q.view t) (a : Permit) (x : Src) (g : Heap) (i : Nat)
    (ok : Valid g x) :
    execute p a s i x = execute q a t i x := by
  rw [correct p a x g s i ok,correct q a x g t i ok,same]

theorem preserve {p : Provider S} {s : S} (a : Permit) (x : Src) (g : Heap) (i : Nat)
    (ok : Valid g x) (Q : List Bool × Obs → Prop)
    (proof : K76.wp (model a) x ⟨p.view s,g,i⟩ Q) :
    ∃ z, execute p a s i x = some z ∧ Q z := by
  rw [correct p a x g s i ok]
  exact (K76.wpExact ..).mp proof

-- Observers need only the returned value for this direction.
def result (o : Option (List Bool × Obs)) := o.map fun z => z.2.2.2
theorem dataBoundary (p : Provider S) (q : Provider T) (s : S) (t : T)
    (a : Permit) (i : Nat) (g : Heap) :
    (∀ x : Src, Valid g x →
      result (execute p a s i x) = result (execute q a t i x)) ↔ p.view s = q.view t := by
  constructor
  · intro h
    funext b
    have e := h (ret b) trivial
    rw [correct p a (ret b) g s i trivial,correct q a (ret b) g t i trivial] at e
    simpa [result,ret,K76.run,model,payload] using e
  · exact fun e x ok => congrArg result (replace e a x g i ok)

-- The version needed to resume unmodified clients is independent of storage.
theorem authorityBoundary (g h : Heap) :
    (∀ x : Src, Valid g x → Valid h x) ↔ g = h := by
  constructor
  · intro all
    funext b
    have ok := all (ask (.put b (ticket g b)) (fun _ => ret b)) ⟨rfl,trivial,trivial⟩
    exact congrArg Prod.snd ok.1
  · rintro rfl x ok; exact ok

-- On refusal update the other cell, then retry with the original receipt.
def route (g : Heap) (b : Bool) : Src :=
  ask (.put b (ticket g b)) fun first =>
    if first then ret b else
      ask (.put (!b) (ticket g (!b))) fun _ =>
        ask (.put b (ticket g b)) fun _ => ret b
def client (g : Heap) : Src := ask .peek (route g)

theorem legal (g : Heap) : Valid g (client g) := by
  intro b
  exact ⟨rfl,trivial,rfl,⟨by simp [ticket,bump],trivial,trivial⟩,⟨rfl,trivial,trivial⟩⟩

def recoverAt (i : Nat) : Permit := fun j _ => decide (j ≠ i)
theorem recovered (p : Provider S) (s : S) (g : Heap) (i : Nat) :
    let h := p.view s
    let b := decide (h false ≠ 0)
    execute p (recoverAt i) s i (client g) =
      some ([b,false,true,true],bump (bump h (!b)) b,i+3,payload (h b+1)) := by
  cases e : decide (p.view s false ≠ 0) <;>
    simp [execute,build,emitted,client,route,ask,ret,emitTree,exec,p.reads,p.writes,recoverAt,K76.prepend,e,bump,Yuta.K7.run,payload] <;> omega

theorem upgrade (h g : Heap) (a : Permit) (i : Nat) :
    execute direct a h i (client g) = execute packed a (migrate h) i (client g) :=
  replace (p := direct) (q := packed) (s := h) (t := migrate h)
    (migration h).symm a _ g i (legal g)

-- Changing address or reusing the ticket after success is invalid even
-- when the numerical epochs happen to coincide at the two addresses.
def twice (g : Heap) (b : Bool) : Src :=
  ask (.put b (ticket g b)) fun _ => ask (.put b (ticket g b)) fun _ => ret b
theorem replay (g : Heap) (b : Bool) : ¬ Valid g (twice g b) := by
  intro h
  have e : ticket g b = ticket (bump g b) b := h.2.1.1
  simp [ticket,bump] at e

def wrong (g : Heap) (b : Bool) : Src := ask (.put b (ticket g (!b))) fun _ => ret b
theorem mixed (g : Heap) (b : Bool) : ¬ Valid g (wrong g b) := by
  intro h
  have e : ticket g (!b) = ticket g b := h.1
  simp [ticket] at e

-- Computing the code is insufficient to authorize an installation.
theorem erasedCollision (g : Heap) (b : Bool) :
    build (wrong g b) = build (ask (.put b (ticket g b)) (fun _ => ret b)) := rfl
end Research.K78

namespace Research.K78

-- A producer describes the authority that reaches each return. No need to
-- reveal which internal sequence of writes constructed it.
def Post {u : Unit} (g : Heap) (Q : Bool → Heap → Prop) : Tree u → Prop
  | .ret b => Q b g
  | .ask .peek k => ∀ b : Bool, Post g Q (k b)
  | .ask (.put b t) k =>
    t = ticket g b ∧ Post (bump g b) Q (k true) ∧ Post g Q (k false)

theorem bindLaw (g : Heap) (x : Tree u) (k : Bool → Src) :
    Valid g (K76.bind x (fun _ b => k b)) ↔ Post g (fun b h => Valid h (k b)) x := by
  induction x generalizing g with
  | ret => rfl
  | ask c f ih =>
    change Cmd at c
    cases c with
    | peek => exact forall_congr' (fun b => ih b g)
    | put b _ => exact and_congr_right (fun _ => and_congr (ih true _) (ih false _))

theorem link (g : Heap) (x : Tree u) (k : Bool → Src) (Q : Bool → Heap → Prop)
    (provided : Post g Q x) (needed : ∀ b h, Q b h → Valid h (k b)) :
    Valid g (K76.bind x (fun _ b => k b)) := by
  rw [bindLaw]
  induction x generalizing g with
  | ret b => exact needed b g provided
  | ask c f ih =>
    change Cmd at c
    cases c with
    | peek => exact fun b => ih b g (provided b)
    | put b _ => exact ⟨provided.1,ih true _ provided.2.1,ih false _ provided.2.2⟩

-- Only the remaining permit stream is relevant at a cut in the execution.
def Future (a d : Permit) (i : Nat) := ∀ j, i ≤ j → a j = d j
theorem remaining (p : Provider S) (s : S) (i : Nat) (c : Instr) (eq : Future a d i) :
    exec p a s i c = exec p d s i c := by
  induction c generalizing s i with
  | stop => rfl
  | read _ _ y n => simp only [exec,y s i eq,n s i eq]
  | write b _ _ y n =>
    have more : Future a d (i+1) := fun j h => eq j (by omega)
    simp only [exec,eq i (by omega),y _ _ more,n _ _ more]

theorem resume {p : Provider S} {q : Provider T} {s : S} {t : T} (same : p.view s = q.view t)
    (x : Src) (ok : Valid g x) (future : Future a d i) :
    execute p a s i x = execute q d t i x := by
  rw [replace same a x g i ok]
  simp only [execute,build,emitted,Option.map_some,Option.bind_some]
  exact remaining q t i _ future

-- A change in the visible result cannot be hidden just by promising
-- the same behavior for the two cells in isolation.
theorem brokenFrame :
    let bad : Heap → Bool → Heap := fun h _ => fun b => h b + 1
    (∀ h b, bad h b b = h b + 1) ∧ ¬ (∀ h b, bad h b = bump h b) := by
  refine ⟨fun _ _ => rfl,fun e => ?_⟩
  have impossible : 1 = (0 : Nat) := congrFun (e (fun _ => 0) false) true
  contradiction

end Research.K78

namespace Research.K78

-- The deployment witness binds an actual code tree to a checked source.
def Certified (g : Heap) (x : Src) (c : Instr) := Valid g x ∧ build x = some c
theorem installed (p : Provider S) (s : S) (a : Permit) (i : Nat)
    (cert : Certified g x c) (Q : List Bool × Obs → Prop)
    (contract : K76.wp (model a) x ⟨p.view s,g,i⟩ Q) :
    ∃ z, exec p a s i c = some z ∧ Q z := by
  simpa [execute,cert.2] using preserve (p := p) (s := s) a x g i cert.1 Q contract

-- The abstract contract is proved independently of which provider is linked.
theorem recoverySpec (h g : Heap) (i : Nat) :
    let b := decide (h false ≠ 0)
    K76.wp (model (recoverAt i)) (client g) ⟨h,g,i⟩
      (fun z => z = ([b,false,true,true],bump (bump h (!b)) b,i+3,payload (h b+1))) := by
  apply (K76.wpExact ..).mpr
  refine ⟨_,?_,rfl⟩
  have e := correct direct (recoverAt i) (client g) g h i (legal g)
  exact e.symm.trans (recovered direct h g i)

theorem deployment (p : Provider S) (s : S) (g : Heap) (i : Nat) :
    let b := decide (p.view s false ≠ 0)
    ∃ c, Certified g (client g) c ∧
      exec p (recoverAt i) s i c = some
        ([b,false,true,true],bump (bump (p.view s) (!b)) b,i+3,payload (p.view s b+1)) := by
  have cert : Certified g (client g) (emitTree (.pack (some (.var 0)) none) (client g)) :=
    ⟨legal g,rfl⟩
  obtain ⟨z,e,rfl⟩ := installed p s (recoverAt i) i cert _ (recoverySpec (p.view s) g i)
  exact ⟨_,cert,e⟩
end Research.K78

namespace Research.K78

def checkTree {u : Unit} (g : Heap) : Tree u → Bool
  | .ret _ => true
  | .ask .peek k => checkTree g (k true) && checkTree g (k false)
  | .ask (.put b t) k =>
      decide (t = ticket g b) && checkTree (bump g b) (k true) && checkTree g (k false)

theorem checkExact (g : Heap) (x : Tree u) : checkTree g x = true ↔ Valid g x := by
  induction x generalizing g with
  | ret => exact iff_of_true rfl trivial
  | ask c k ih =>
    change Cmd at c
    cases c with
    | peek =>
      erw [checkTree,Bool.and_eq_true,ih true,ih false]
      exact ⟨fun h b => by cases b; exact h.2; exact h.1,fun h => ⟨h true,h false⟩⟩
    | put b _ =>
      erw [checkTree,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih true,ih false,and_assoc]
      rfl

def issue (g : Heap) (x : Src) := if checkTree g x then build x else none
theorem issueExact (g : Heap) (x : Src) (c : Instr) :
    issue g x = some c ↔ Certified g x c := by
  unfold issue Certified
  rw [← checkExact]
  split <;> simp_all
end Research.K78
