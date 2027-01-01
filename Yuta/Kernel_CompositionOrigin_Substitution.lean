import Yuta.Kernel_CompositionOrigin_Relation
import Yuta.Kernel_SubstitutionAction

/-! Construct the term itself from the shared environment. A diagonal
duplicates access to syntax, not physical storage. The only binder convention used in the construction is a fresh
index zero and successor for older names. Kernel operations enter in proofs. -/
namespace CompositionOrigin.Substitution
open Yuta.Relational (seq)
open Yuta.Term Yuta.Metatheory CompositionOrigin.Relation

/-- Shared input followed by independent maps and a constructor. -/
def fork {E A B : Type} (f : E → A → B) (a : E → A) (s : E) : B :=
  f s (a s)

def node {E A B C : Type} (k : A → B → C) (a : E → A) (b : E → B) :=
  fork (k ∘ a) b

/-- A fresh entry and the previous environment determine every lookup. -/
def pair {X : Type} (x : X) (s : Nat → X) : Nat → X
  | 0 => x
  | i+1 => s i

def under {X : Type} (z : X) (w : X → X) (s : Nat → X) :=
  pair z (w ∘ s)

section
variable {X : Type} (read : X → Expr) (z : X) (w : X → X)

mutual
def walk : Expr → (Nat → X) → Expr
  | .univ l => fun _ => .univ l
  | .var i => fun s => read (s i)
  | .pi k b a t => node (.pi k b) (walk a) (walk t ∘ under z w)
  | .lam k b a t => node (.lam k b) (walk a) (walk t ∘ under z w)
  | .app f x => node .app (walk f) (walk x)
  | .sigma b c a t => node (.sigma b c) (walk a) (walk t ∘ under z w)
  | .pack a x y => fork (node Expr.pack (walk a) (walk x)) (walk y)
  | .split x m t => fork (node Expr.split (walk x) (walk m ∘ under z w))
      (walk t ∘ under z w ∘ under z w)
  | .global k => fun _ => .global k
  | .fam k xs => Expr.fam k ∘ batch xs
  | .intro k j xs => Expr.intro k j ∘ batch xs
  | .elim k p m bs x => fork (node (Expr.elim k p) (walk m) (batch bs)) (walk x)
def batch : List Expr → (Nat → X) → List Expr
  | [] => fun _ => []
  | t::ts => node List.cons (walk t) (batch ts)
end

end

def rename (r : Nat → Nat) (t : Expr) := walk Expr.var 0 Nat.succ t r
def weaken (t : Expr) := rename Nat.succ t
def extend : Sub → Sub := under (Expr.var 0) weaken
def build (t : Expr) := walk id (Expr.var 0) weaken t

theorem walkRun {X : Type} (read : X → Expr) (z : X) (w : X → X)
    (hz : read z = .var 0) (hw : ∀ x, read (w x) = lift 1 (read x))
    (t : Expr) (s : Nat → X) : walk read z w t s = run (read ∘ s) t := by
  have push (v : Nat → X) : read ∘ under z w v = up (read ∘ v) := by
    funext i; cases i with
    | zero => exact hz
    | succ i => exact hw _
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ v, batch read z w xs v = xs.map (run (read ∘ v))) generalizing s with
  | _ => simp_all [walk,batch,node,fork]

theorem renameRun (r : Nat → Nat) (t : Expr) :
    rename r t = run (Expr.var ∘ r) t :=
  walkRun _ _ _ rfl (fun i => by simp [lift,mapVars]) t r

theorem weakenLift (t : Expr) : weaken t = lift 1 t := by
  rw [weaken,renameRun]
  exact congrFun (runShift 1) t

theorem extendUp (s : Sub) : extend s = up s := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact weakenLift _

theorem correct (t : Expr) (s : Sub) : build t s = run s t :=
  walkRun id _ _ rfl weakenLift t s

theorem instantiate (t : Expr) (xs : List Expr) :
    build t (plug xs) = Yuta.Term.subst xs t := by rw [correct,runPlug]

/-- The composite computes the actual reduct under a lambda. -/
theorem beta (k : YutaUsage.Calls) (b : YutaUsage.Grant) (a t u : Expr) :
    Red (.app (.lam k b a t) u) (build t (plug [u])) := by
  rw [instantiate]
  exact .beta

theorem identity (t : Expr) : build t Expr.var = t := by rw [correct,idRun]; rfl

def route (r : Sub) (s : Sub) : Sub := fun i => build (r i) s

theorem fusion (t : Expr) (r s : Sub) :
    build (build t r) s = build t (route r s) := by
  have e : route r s = run s ∘ r := funext fun i => correct _ _
  simp only [correct,runRun,e]

theorem relational (t : Expr) (r : Sub) :
    seq (graph (route r)) (graph (build t)) = graph (build (build t r)) := by
  funext s u
  simp [seq,graph,fusion]

theorem pull (t : Expr) (r : Sub) :
    pre (graph (build (build t r))) = pre (graph (route r)) ∘ pre (graph (build t)) := by
  rw [← relational,comp]

/-- With the routing action fixed, an environment interpretation that
commutes with routing is determined by its value at the identity. -/
theorem unique (t : Expr) (f : Sub → Expr) (unit : f Expr.var = t)
    (law : ∀ r s, build (f r) s = f (route r s)) : f = build t := by
  funext s
  have p := law Expr.var s
  have e : route Expr.var s = s := funext fun i => rfl
  rw [unit,e] at p
  exact p.symm

/-- Without extending the environment, the free variable becomes bound. -/
theorem capture :
    let s := plug [Expr.var 0]
    let body := Expr.var 1
    build body (extend s) = .var 1 ∧ build body s = .var 0 := by
  simp [correct,extendUp,up,plug,lift,mapVars]

/-- Sharing syntax is essential for the binary constructor. Independent
maps on two copies of the environment are preceded by the diagonal. -/
theorem distribute {A B C : Type} (k : A → B → C) (a : Sub → A) (b : Sub → B) :
    graph (node k a b) =
    seq (graph (fun s : Sub => (s,s)))
      (seq (graph (Prod.map a b)) (graph (Function.uncurry k))) := by
  funext s c
  simp [seq,graph,node,fork]

end CompositionOrigin.Substitution
