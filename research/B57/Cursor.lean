import research.B57.Pause
import research.InductiveTree
import YutaLang.Display
import research.B51.Typing
import research.UK35.Bridge
namespace B57
open Research.K76
inductive Answer where
  | grant | deny | revoked
  deriving Repr, DecidableEq
inductive Exit where
  | done | denied (returned : List Nat) | canceled (returned : List Nat)
  deriving Repr, DecidableEq

-- The live representation retains a suffix. It never constructs the tree.
inductive Cursor where
  | more (xs : List Nat)
  | halt (why : Exit)
  deriving Repr, DecidableEq

def request : Cursor → Option Nat
  | .more (x::_) => some (x+1)
  | _ => none

def advance : Cursor → Answer → Cursor
  | .more (_::xs),.grant => .more xs
  | .more (x::xs),.deny => .halt (.denied (x::xs))
  | .more (x::xs),.revoked => .halt (.canceled (x::xs))
  | q,_ => q

def remaining : Cursor → List Nat
  | .more xs | .halt (.denied xs) | .halt (.canceled xs) => xs
  | .halt .done => []

def port : Interface Unit where
  Cmd _ := Nat
  Reply _ := Answer
  next _ _ := ()

abbrev Plan := Comp port (fun _ => Exit) ()
def loop : List Nat → Plan
  | [] => .ret .done
  | x::xs => .ask (x+1) fun
    | .grant => loop xs
    | .deny => .ret (.denied (x::xs))
    | .revoked => .ret (.canceled (x::xs))

def denote : Cursor → Plan
  | .more xs => loop xs
  | .halt e => .ret e

def follow (ys : List Nat) : ∀ i, Exit → Comp port (fun _ => Exit) i
  | (),.done => loop ys
  | (),.denied xs => .ret (.denied (xs++ys))
  | (),.canceled xs => .ret (.canceled (xs++ys))

theorem chain (xs ys : List Nat) :
    Research.K76.bind (loop xs) (follow ys) = loop (xs++ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [loop,Research.K76.bind,List.cons_append,loop]
    congr 1
    funext r
    cases r
    · exact ih
    · rfl
    · rfl

structure World where
  cell : Nat
  replies : List Answer
  log : List (Nat × Answer) := []
  deriving Repr, DecidableEq

def update (x : Nat) (r : Answer) (s : World) : World :=
  ⟨if r = .grant then x else s.cell, s.replies.tail, (x,r)::s.log⟩

def handler : Step port (fun _ => World) := fun x s =>
  match s.replies with
  | [] => none
  | r::_ => some ⟨r,update x r s⟩

structure Snapshot where
  world : World
  cursor : Cursor
  spare : Nat
  deriving Repr, DecidableEq

def reflect (z : Snapshot) : Rest port (fun _ => World) (fun _ => Exit) :=
  ⟨(),z.world,denote z.cursor,z.spare⟩

def run : Nat → World → Cursor → Snapshot
  | 0,w,q => ⟨w,q,0⟩
  | n+1,w,q =>
    match request q,w.replies with
    | some x,r::_ => run n (update x r w) (advance q r)
    | _,_ => ⟨w,q,n+1⟩

theorem simulation (n : Nat) (w : World) (q : Cursor) :
    reflect (run n w q) = drive handler n w (denote q) := by
  induction n generalizing w q with
  | zero => rfl
  | succ n ih =>
    cases q with
    | halt => rfl
    | more xs =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        obtain ⟨c,rs,h⟩ := w
        cases rs with
        | nil => rfl
        | cons r rs =>
          cases r <;> exact ih _ _

-- Appending responses after a pause is different from increasing fuel.
def supply (w : World) (bs : List Answer) := {w with replies := w.replies ++ bs}
def refill (z : Snapshot) (bs : List Answer) :=
  run z.spare (supply z.world bs) z.cursor

theorem delayed (n : Nat) (w : World) (q : Cursor) (bs : List Answer) :
    refill (run n w q) bs = run n (supply w bs) q := by
  induction n generalizing w q with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c,rs,h⟩ := w
    cases q with
    | halt => rfl
    | more xs =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        cases rs with
        | nil => rfl
        | cons r rs => exact ih (update (x+1) r ⟨c,r::rs,h⟩) (advance (.more (x::xs)) r)

def paid : List (Nat × Answer) → List Nat
  | [] => []
  | (x,.grant)::h => paid h ++ [x-1]
  | _::h => paid h

theorem conservation (n : Nat) (w : World) (q : Cursor) :
    let z := run n w q
    paid z.world.log ++ remaining z.cursor = paid w.log ++ remaining q ∧
    z.world.log.length + z.spare = w.log.length + n ∧
    z.world.log.length + z.world.replies.length = w.log.length + w.replies.length := by
  induction n generalizing q w with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨c,rs,h⟩ := w
    cases q with
    | halt => simp [run,request]
    | more xs =>
      cases xs with
      | nil => simp [run,request]
      | cons x xs =>
        cases rs with
        | nil => simp [run,request]
        | cons r rs =>
          cases r with
          | grant =>
            have a := ih ⟨x+1,rs,(x+1,.grant)::h⟩ (.more xs)
            simp [run,request,advance,update,remaining,paid] at a ⊢
            obtain ⟨e,f,g⟩ := a
            exact ⟨e,by omega,by omega⟩
          | deny | revoked => cases n <;> simp [run,request,advance,update,remaining,paid] <;> omega
end B57
