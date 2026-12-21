import research.K91
import research.K76Interaction

namespace Research.T7
open K91 K76

-- Uniform finite replies. Children are indexed by the actual reply.
variable {I : Type} (C : I → Type) (V : I → Type) {m : Nat}
  (next : ∀ i, C i → Fin m → I)
abbrev api : Interface I where
  Cmd := C
  Reply _ := Fin m
  next := fun {i} c => next i c

abbrev shape : Shape where
  Index := I
  tags := 2
  fields
    | 0 => .field .ghostReuse I (fun i => .field .linear (V i) (fun _ => .nil))
    | 1 => .field .ghostReuse I (fun i => .field .linear (C i) (fun _ => .nil))
  arity | 0 => 0 | 1 => m
  child | 0,_,j => Fin.elim0 j
        | 1,a,j => next a.1 a.2.1 j
  result | 0,a => a.1 | 1,a => a.1

def encode {i} (p : Comp (api C next) V i) : Tree (shape C V next) i :=
  match p with
  | .ret v => Tree.node (S := shape C V next) 0 ⟨i,v,()⟩ (fun j => Fin.elim0 j)
  | .ask c k => Tree.node (S := shape C V next) 1 ⟨i,c,()⟩ (fun j => encode (k j))

def decode {i : I} (x : Tree (shape C V next) i) : Comp (api C next) V i :=
  fold (S := shape C V next) (fun i _ => Comp (api C next) V i)
    (fun (c : Fin 2) => match c with
      | 0 => fun a _ _ => .ret a.2.1
      | 1 => fun a _ ih => .ask a.2.1 ih) x

theorem round {i} (p : Comp (api C next) V i) :
    decode C V next (encode C V next p) = p := by
  induction p with
  | ret => rfl
  | ask c k ih => exact congrArg (Comp.ask c) (funext ih)

-- Finite branching and inductive construction imply a uniform depth bound.
theorem bounded {m} (P : Fin m → Nat → Prop) (h : ∀ j, ∃ n, P j n) :
    ∃ b, ∀ j, ∃ n, P j n ∧ n ≤ b := by
  induction m with
  | zero => exact ⟨0,fun j => Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := ih (fun j => P j.succ) (fun j => h j.succ)
    refine ⟨max a b,Fin.cases ⟨a,ha,Nat.le_max_left _ _⟩ ?_⟩
    intro j
    obtain ⟨n,p,e⟩ := hb j
    exact ⟨n,p,Nat.le_trans e (Nat.le_max_right _ _)⟩

def Depth {S : Shape} : {i : S.Index} → Tree S i → Nat → Prop
  | _,_,0 => True
  | _,.node _ _ xs,n+1 => ∃ j, Depth (xs j) n

theorem finite {S : Shape} {i} (x : Tree S i) : ∃ b, ∀ n, Depth x n → n ≤ b := by
  induction x with
  | node c a xs ih =>
    obtain ⟨b,h⟩ := bounded (fun j k => ∀ n, Depth (xs j) n → n ≤ k) ih
    refine ⟨b+1,?_⟩
    intro n p
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      obtain ⟨j,hj⟩ := p
      obtain ⟨_,u,v⟩ := h j
      exact Nat.succ_le_succ (Nat.le_trans (u _ hj) v)

def readN : Interface Unit where
  Cmd _ := Unit
  Reply _ := Nat
  next _ _ := ()
abbrev Job := Comp readN (fun _ => Unit) ()
def ticks : Nat → Job
  | 0 => .ret ()
  | n+1 => .ask () (fun _ => ticks n)
def request : Job := .ask () ticks
theorem trace (n : Nat) : count request (n+1) := by
  refine ⟨n,n,?_,rfl⟩
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨(0 : Nat),n,ih,rfl⟩

theorem impossible {S : Shape} {i} (x : Tree S i) :
    ¬ (∀ n, count request n → Depth x n) := by
  intro h
  obtain ⟨b,hb⟩ := finite x
  exact Nat.not_succ_le_self b (hb _ (h _ (trace b)))
end Research.T7

namespace Research.T7
open K76
-- The counterexample itself needs only a first-order counter at runtime.
-- This evaluator interprets a compact instruction rather than expanding
-- a distinct subtree for every possible natural number.
def handler (r : Nat) : Handler readN (fun _ => Unit) (fun _ => Unit) Nat Unit where
  step _ _ := some ⟨r,r,()⟩
  finish _ _ := ()
theorem ticksRun (r n : Nat) :
    run (handler r) (ticks n) () = some (List.replicate n r,()) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run (handler r) (ticks n) ()).map (prepend r) = _
    rw [ih,List.replicate_succ]; rfl
theorem compact (r : Nat) :
    run (handler r) request () = some (r :: List.replicate r r,()) := by
  change (run (handler r) (ticks r) ()).map (prepend r) = _
  rw [ticksRun]; rfl
end Research.T7
