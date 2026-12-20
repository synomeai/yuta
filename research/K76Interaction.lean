import research.K75Family

namespace Research.K76

-- The state index describes the resources available on entry. A refusal is
-- a reply. Failure of the interpreter itself is represented by outer none.
structure Interface (I : Type) where
  Cmd : I → Type
  Reply : {i : I} → Cmd i → Type
  next : {i : I} → (c : Cmd i) → Reply c → I

inductive Comp (J : Interface I) (V : I → Type) : I → Type where
  | ret {i} (v : V i) : Comp J V i
  | ask {i} (c : J.Cmd i) (k : (r : J.Reply c) → Comp J V (J.next c r)) : Comp J V i

structure Handler (J : Interface I) (S V : I → Type) (E Z : Type) where
  step : {i : I} → (c : J.Cmd i) → S i → Option (Σ r : J.Reply c, E × S (J.next c r))
  finish : {i : I} → V i → S i → Z

variable {I : Type} {J : Interface I} {S V U : I → Type} {E Z : Type} {i : I}

def prepend (e : E) (z : List E × Z) := (e :: z.1,z.2)
def run (h : Handler J S V E Z) {i : I} : Comp J V i → S i → Option (List E × Z)
  | .ret v, s => some ([],h.finish v s)
  | .ask c k, s => match h.step c s with
    | none => none
    | some ⟨r,e,t⟩ => (run h (k r) t).map (prepend e)

-- Induction directly on requests, threading the trace backwards.
def wp (h : Handler J S V E Z) {i : I} : Comp J V i → S i → (List E × Z → Prop) → Prop
  | .ret v, s, Q => Q ([],h.finish v s)
  | .ask c k, s, Q => match h.step c s with
    | none => False
    | some ⟨r,e,t⟩ => wp h (k r) t (Q ∘ prepend e)

theorem wpExact (h : Handler J S V E Z) (x : Comp J V i) (s : S i) (Q : List E × Z → Prop) :
    wp h x s Q ↔ ∃ z, run h x s = some z ∧ Q z := by
  induction x generalizing Q with
  | ret => simp [wp,run]
  | ask c k ih =>
    simp only [wp,run]
    cases h.step c s with
    | none => simp
    | some z =>
      obtain ⟨r,e,t⟩ := z
      dsimp
      rw [ih]
      cases run h (k r) t <;> simp

-- Values can be passed to continuations. Only the chosen continuation runs.
def bind {i : I} (x : Comp J V i) (f : ∀ j, V j → Comp J U j) : Comp J U i :=
  match x with
  | .ret v => f _ v
  | .ask c k => .ask c fun r => bind (k r) f

def count {i : I} : Comp J V i → Nat → Prop
  | .ret _, n => n = 0
  | .ask _ k, n => ∃ r m, count (k r) m ∧ n = m + 1

-- Exactly one event per executed request. The unused result cannot drop a request.
theorem charged (h : Handler J S V E Z) (x : Comp J V i) (s : S i)
    (e : run h x s = some z) : count x z.1.length := by
  induction x generalizing z with
  | ret => simp [run] at e; subst z; rfl
  | ask c k ih =>
    simp only [run] at e
    cases hs : h.step c s with
    | none => simp [hs] at e
    | some p =>
      rw [hs] at e
      obtain ⟨r,d,t⟩ := p
      cases a : run h (k r) t with
      | none => simp [a] at e
      | some b =>
        simp [a] at e
        subst z
        exact ⟨r,_,ih r t a,rfl⟩

namespace Alloc
open Linked
inductive Cmd : Nat → Type where
  | alloc (p v : Nat) : Cmd n
  | free : Cmd (n+1)
def signature : Interface Nat where
  Cmd := Cmd
  Reply
    | .alloc .. => Bool
    | .free => Unit
  next
    | .alloc (n := n) .., b => if b then n+1 else n
    | .free (n := n), _ => n

def handler (b : K5.Provider) : Handler signature (fun n => Packet (n+1))
    (fun n => PLift (n = 0)) K5.Event (Packet 1) where
  step := by
    intro i c a
    change Cmd i at c
    cases c with
    | alloc p v =>
      exact match K5.request b a p v with
        | .denied old => some ⟨false,.alloc b p v none,old⟩
        | .granted out => some ⟨true,.alloc b p v (some (out.slots 0)),out⟩
    | free =>
      exact (K5.dropHead b a (a.slots 0)).map fun t => ⟨(),.free b (a.slots 0),t⟩
  finish := by intro i e a; cases e.down; exact a

def encode (eval : X → Nat) {n : Nat} : K5.Program X n → Comp signature (fun i => PLift (i = 0)) n
  | .ret => .ret ⟨rfl⟩
  | .alloc x v y z => .ask (Cmd.alloc (eval x) v) (fun r => match (show Bool from r) with
    | true => encode eval y
    | false => encode eval z)
  | .free t => .ask Cmd.free fun _ => encode eval t

theorem agrees (b : K5.Provider) (eval : X → Nat) (t : K5.Program X n) (a : Packet (n+1)) :
    run (handler b) (encode eval t) a = K5.exec b eval t a := by
  induction t with
  | ret => rfl
  | alloc x v y z iy iz =>
    rw [encode,K5.exec]
    erw [run]
    have hs : (handler b).step (Cmd.alloc (eval x) v) a =
        (match K5.request b a (eval x) v with
        | .denied old => some ⟨false,.alloc b (eval x) v none,old⟩
        | .granted out => some ⟨true,.alloc b (eval x) v (some (out.slots 0)),out⟩) := rfl
    erw [hs]
    cases e : K5.request b a (eval x) v with
    | denied old => exact congrArg (Option.map (prepend _)) (iz old)
    | granted out => exact congrArg (Option.map (prepend _)) (iy out)
  | free t ih =>
    rw [encode,K5.exec]
    erw [run]
    have hs : (handler b).step Cmd.free a =
        (K5.dropHead b a (a.slots 0)).map (fun t => ⟨(),.free b (a.slots 0),t⟩) := rfl
    erw [hs]
    cases e : K5.dropHead b a (a.slots 0) with
    | none => rfl
    | some t => exact congrArg (Option.map (prepend _)) (ih t)
end Alloc

namespace Loan
open K71 K72
-- The raw K7.2 tree deliberately keeps phase validation separate.
def signature : Interface Unit :=
  ⟨fun _ => Op × Nat,fun _ => Bool,fun _ _ => ()⟩
abbrev Job := Comp signature (fun _ => Phase) ()
def handler (a : Allow) : Handler signature (fun _ => World) (fun _ => Phase) Event (World × Phase) where
  step c s :=
    let (o,p) := (show Op × Nat from c)
    match (if a o p then spec s p o else none) with
    | none => some ⟨false,(o,p,none),s⟩
    | some (v,u) => some ⟨true,(o,p,some v),u⟩
  finish q w := (w,q)
def encode : Program → Job
  | .ret p => .ret p
  | .ask o a y n => .ask (o,a) fun b => if (show Bool from b) then encode y else encode n
def observe (r : Result World Phase) := (r.log,r.state,r.result)

theorem agrees (a : Allow) (w : World) (t : Program) :
    K76.run (handler a) (encode t) w = some (observe (K72.run spec a w t)) := by
  induction t generalizing w with
  | ret => rfl
  | ask o p y n iy ine =>
    rw [encode,K72.run]
    erw [K76.run]
    have hs : (handler a).step (i := ()) (o,p) w =
        match (if a o p then spec w p o else none) with
        | none => some ⟨false,(o,p,none),w⟩
        | some (v,u) => some ⟨true,(o,p,some v),u⟩ := rfl
    erw [hs]
    cases (if a o p then spec w p o else none) with
    | none => exact congrArg (Option.map (prepend (o,p,none))) (ine w)
    | some z =>
      obtain ⟨v,u⟩ := z
      exact congrArg (Option.map (prepend (o,p,some v))) (iy u)

def postAt (c : K74.State.Contract) (a : Allow) (w : World)
    (z : List Event × World × Phase) := c.post a w ⟨z.1,z.2.1,z.2.2⟩

theorem correctWP (c : K74.State.Contract) (t : Program) :
    K74.State.Correct c t ↔ ∀ a w, c.pre a w →
      valid w.phase t = true ∧ wp (handler a) (encode t) w (postAt c a w) := by
  unfold K74.State.Correct
  simp only [wpExact,agrees,Option.some.injEq]
  constructor
  · intro f a w h; exact ⟨(f a w h).1,_,rfl,(f a w h).2⟩
  · intro f a w h; obtain ⟨v,_,rfl,q⟩ := f a w h; exact ⟨v,q⟩

end Loan
end Research.K76
