import K11.H.Link

namespace Yuta.K11.H.Dialog
variable {C A D B X Y S U E : Type}

-- Replies guide control flow. Logs are for observers, not for the client.
inductive Prog (C A X : Type)
  | ret (x : X)
  | ask (c : C) (k : A → Prog C A X)

abbrev Handler (C A E S : Type) := S → C → Out E (A × S)

def run (w : Handler C A E S) : Prog C A X → S → Out E (X × S)
  | .ret x,s => ([],some (x,s))
  | .ask c k,s => cont (w s c) fun (a,t) => run w (k a) t

theorem abort (w : Handler C A E S) (c : C) (k : A → Prog C A X) (s : S)
    (es : List E) (h : w s c = (es,none)) :
    run w (.ask c k) s = (es,none) := by rw [run,h]; rfl

def bind : Prog C A X → (X → Prog C A Y) → Prog C A Y
  | .ret x,f => f x
  | .ask c k,f => .ask c (fun a => bind (k a) f)

theorem runBind (w : Handler C A E S) (p : Prog C A X) (f : X → Prog C A Y) (s : S) :
    run w (bind p f) s = cont (run w p s) (fun (x,t) => run w (f x) t) := by
  induction p generalizing s with
  | ret => simp [bind,run,cont]
  | ask c k ih =>
    simp only [bind,run,seqAssoc]
    apply congrArg (cont (w s c))
    funext ⟨a,t⟩
    exact ih a t

def lower (block : C → Prog D B A) : Prog C A X → Prog D B X
  | .ret x => .ret x
  | .ask c k => bind (block c) fun a => lower block (k a)

def Valid (w : Handler C A E S) (v : Handler D B E U) (R : S → U → Prop)
    (block : C → Prog D B A) :=
  ∀ s u c, R s u → Related (Result R) (w s c) (run v (block c) u)

theorem preserve {w : Handler C A E S} {v : Handler D B E U}
    {R : S → U → Prop} {block : C → Prog D B A} (p : Valid w v R block)
    (t : Prog C A X) {s u} (h : R s u) :
    Related (Result R) (run w t s) (run v (lower block t) u) := by
  induction t generalizing s u with
  | ret => exact .done _ ⟨rfl,h⟩
  | ask c k ih =>
    rw [lower,runBind,run]
    apply horizontal (p s u c h)
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨e,r⟩
    change a = b at e
    subst b
    exact ih a r

theorem exchange {w : Handler C A E S} {v : Handler C A E U}
    {R : S → U → Prop}
    (p : ∀ s u c, R s u → Related (Result R) (w s c) (v u c))
    (t : Prog C A X) {s u} (h : R s u) :
    Related (Result R) (run w t s) (run v t u) := by
  induction t generalizing s u with
  | ret => exact .done _ ⟨rfl,h⟩
  | ask c k ih =>
    rw [run,run]
    apply horizontal (p s u c h)
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨e,r⟩
    change a = b at e
    subst b
    exact ih a r

-- The first-order script model embeds when replies do not affect control.
def script : List C → Prog C A Unit
  | [] => .ret ()
  | c::cs => .ask c (fun _ => script cs)

def fromWorld (w : World C E S) : Handler C Unit E S :=
  fun s c => let o := one w c s; (o.1,o.2.map ((),·))

theorem replayEq (w : World C E S) (cs : List C) (s : S) :
    run (fromWorld w) (script cs) s =
    ((audit w cs s).1,(audit w cs s).2.map ((),·)) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [run,script,fromWorld,audit]
    cases h : one w c s with
    | mk l m =>
      cases m with
      | none => rfl
      | some t =>
        have e := ih t
        simp [cont,e]

-- Runtime ABI for this experiment. Only the driver supplies selectors.
-- Applying the selector in K7 picks a branch before using the linear payload.
def selector (b : Bool) : K7.Value :=
  .closure (.lam (.var (if b then 1 else 0))) []

def finish : K7.Value :=
  .closure (.app (.app (.var 0) (.var 1)) (.var 2)) [.atom 1,.atom 0]

def start (o : Object) : Option K7.Value := do
  let f :: _ ← Yuta.K11.instantiate o | none
  K7.run 256 [f,Interaction.tag 2,Interaction.tag 3,.atom 1,finish]
    (.app (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))

inductive Exit where
  | ok (n : Nat)
  | limit
  | invalid
  | vmError
  deriving BEq, Repr

abbrev Session := Prog Nat Bool Exit

def resume (k : K7.Value) (b : Bool) :=
  K7.run 256 [k,selector b] (.app (.var 0) (.var 1))

def drive : Nat → Option K7.Value → Session
  | _,none => .ret .vmError
  | _,some (.atom n) => .ret (.ok n)
  | 0,_ => .ret .limit
  | n+1,some (.pair (some (.atom c)) (some k)) =>
      .ask c fun b => drive n (resume k b)
  | _,_ => .ret .invalid

-- Two environments publish identical first events. They can never
-- both be represented by one fixed command script for this client.
def echo (bit : Bool) : Handler Nat Bool Nat Unit :=
  fun s c => ([c],some (bit,s))

def route : Session := .ask 1 fun b => .ask (if b then 2 else 3) fun a =>
  .ret (.ok (if a then 1 else 0))

theorem fixed (bit : Bool) (cs : List Nat) :
    (run (echo bit) (script cs) ()).1 = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [script,run,cont,echo] at *; exact ih

theorem noScript : ¬ ∃ cs : List Nat, ∀ b : Bool,
    (run (echo b) (script cs) ()).1 = (run (echo b) route ()).1 := by
  rintro ⟨cs,h⟩
  have e := h true
  have f := h false
  rw [fixed] at e f
  have bad : [2] = [3] := List.cons.inj (e.symm.trans f) |>.2
  contradiction

-- Offline certificate for this two-request protocol, separate from run.
def checkEnd : Session → Bool → Bool
  | .ret (.ok n),a => n == (if a then 1 else 0)
  | _,_ => false

def checkNext : Session → Bool → Bool
  | .ask c k,b => c == (if b then 2 else 3) && checkEnd (k true) true && checkEnd (k false) false
  | _,_ => false

def checkRoute : Session → Bool
  | .ask c k => c == 1 && checkNext (k true) true && checkNext (k false) false
  | _ => false

theorem endSound (p : Session) (a : Bool) (h : checkEnd p a = true) :
    p = .ret (.ok (if a then 1 else 0)) := by
  cases p with
  | ask => contradiction
  | ret e => cases e <;> simp [checkEnd] at h ⊢; exact h

theorem nextSound (p : Session) (b : Bool) (h : checkNext p b = true) :
    p = .ask (if b then 2 else 3) (fun a => .ret (.ok (if a then 1 else 0))) := by
  cases p with
  | ret => contradiction
  | ask c k =>
    simp [checkNext] at h
    rw [h.1.1]
    apply congrArg (Prog.ask _)
    funext a
    cases a
    · exact endSound _ _ h.2
    · exact endSound _ _ h.1.2

theorem routeSound (p : Session) (h : checkRoute p = true) : p = route := by
  cases p with
  | ret => contradiction
  | ask c k =>
    simp [checkRoute] at h
    rw [h.1.1]
    unfold route
    apply congrArg (Prog.ask _)
    funext b
    cases b
    · exact nextSound _ _ h.2
    · exact nextSound _ _ h.1.2

end Yuta.K11.H.Dialog
