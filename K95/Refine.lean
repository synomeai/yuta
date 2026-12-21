import K95.Environment

namespace Yuta.K95
-- A replacement carries a migration and a proof for each old observation.
-- Commands may fail. Both the outcome and the successor must be preserved.
structure Service (Cmd Out : Type) where
  State : Type
  step : State → Cmd → Option Out × State

variable {C O : Type} {a b c : Service C O}
structure Refinement (a b : Service C O) where
  migrate : a.State → b.State
  square : ∀ s x, b.step (migrate s) x = Prod.map id migrate (a.step s x)

def Refinement.chain (f : Refinement a b) (g : Refinement b c) : Refinement a c where
  migrate := g.migrate ∘ f.migrate
  square s x := by
    simp only [Function.comp_apply,g.square,f.square]
    rfl

def trace (a : Service C O) (s : a.State) : List C → List (Option O) × a.State
  | [] => ([],s)
  | x::xs =>
    let (y,t) := a.step s x
    let (ys,u) := trace a t xs
    (y::ys,u)

theorem preserved (f : Refinement a b) (s : a.State) (xs : List C) :
    trace b (f.migrate s) xs = Prod.map id f.migrate (trace a s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [trace,f.square,Prod.map,id_eq,ih]

inductive Cmd | read | write (x : Bool) | reject
def store (flip : Bool) : Service Cmd Bool where
  State := Bool
  step s x := match x with
    | .read => (some (xor s flip),s)
    | .write v => (some v,xor v flip)
    | .reject => (none,s)
def change : Refinement (store false) (store true) where
  migrate x := !(x : Bool)
  square s x := by
    change Bool at s
    cases s <;> cases x <;> simp [store]
end Yuta.K95
