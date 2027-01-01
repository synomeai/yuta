import Yuta.Kernel_CoGeneration_Observation
import Yuta.Kernel_CoGeneration_Allocation

/-! Substitution on the vector language. The binder evaluates its left child
once. Substituting an open computation charges it at each free occurrence. -/
namespace CoGeneration.Kernel.Replace
open CompositionOrigin.Incidence

def cons {A : Type} (x : A) (s : Nat → A) : Nat → A
  | 0 => x
  | i+1 => s i

def walk {A : Type} (v : A → Expr) (z : A) (w : A → A) :
    Expr → (Nat → A) → Expr
  | .empty, _ => .empty
  | .var i, s => v (s i)
  | .push b x, s => .push b (walk v z w x s)
  | .cat x y, s => .cat (walk v z w x s) (walk v z w y s)
  | .bind x y, s => .bind (walk v z w x s) (walk v z w y (cons z (w ∘ s)))

abbrev ren := walk Expr.var 0 Nat.succ
def weak (x : Expr) := ren x Nat.succ
abbrev sub := walk id (.var 0) weak
def lift (s : Nat → Expr) := cons (.var 0) (weak ∘ s)

/-- This traversal is the initial interpretation of exactly the rules
that also compute type and charge. The raw function covers rejected input. -/
def reader {A : Type} (v : A → Expr) (z : A) (w : A → A) :
    Alg S (fun _ => (Nat → A) → Expr)
  | _, .nil, _ | _, .ext .., _ | _, .empty .., _ => fun _ => .empty
  | _, .var _ i .., _ => fun s => v (s i)
  | _, .push _ b .., k => fun s => .push b (k () s)
  | _, .cat .., k => fun s => .cat (k false s) (k true s)
  | _, .bind .., k => fun s => .bind (k false s) (k true (cons z (w ∘ s)))

def raw : Ix → Expr
  | .ctx _ => .empty
  | .vec _ x _ => x

theorem generated {A : Type} (v : A → Expr) (z : A) (w : A → A) (i) (t : Tree S i) :
    walk v z w (raw i) = fold (reader v z w) i t := by
  have h := (initial (fun j _ => walk v z w (raw j)) (reader v z w)).mp (by
    intro j a k
    change Rule _ at a
    cases a <;> rfl)
  exact congrFun (congrFun h i) t

def bump (r : Nat → Nat) := cons 0 (Nat.succ ∘ r)

theorem renRen (x : Expr) (r s : Nat → Nat) :
    ren (ren x r) s = ren x (s ∘ r) := by
  induction x generalizing r s with
  | bind x y u v =>
    have e : bump s ∘ bump r = bump (s ∘ r) := by funext i; cases i <;> rfl
    unfold bump at e
    simp only [ren,walk,u,v,e]
  | _ => simp_all only [ren,walk,Function.comp_apply]

theorem before (x : Expr) (r : Nat → Nat) (s : Nat → Expr) :
    sub (ren x r) s = sub x (s ∘ r) := by
  induction x generalizing r s with
  | bind x y u v =>
    have e : lift s ∘ bump r = lift (s ∘ r) := by funext i; cases i <;> rfl
    unfold lift bump at e
    simp only [sub,ren,walk,u,v,e]
  | _ => simp_all only [sub,ren,walk,Function.comp_apply,id_eq]

theorem after (x : Expr) (s : Nat → Expr) (r : Nat → Nat) :
    ren (sub x s) r = sub x (fun i => ren (s i) r) := by
  induction x generalizing r s with
  | bind x y u v =>
    have e : (fun i => ren (lift s i) (bump r)) = lift (fun i => ren (s i) r) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (renRen (s i) Nat.succ (bump r)).trans (renRen (s i) r Nat.succ).symm
    unfold lift bump ren at e
    simp only [sub,ren,walk,u,v,e]
  | _ => simp_all only [sub,ren,walk,id_eq]

theorem fusion (x : Expr) (r s : Nat → Expr) :
    sub (sub x r) s = sub x (fun i => sub (r i) s) := by
  induction x generalizing r s with
  | bind x y u v =>
    have e : (fun i => sub (lift r i) (lift s)) = lift (fun i => sub (r i) s) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (before (r i) Nat.succ (lift s)).trans (after (r i) s Nat.succ).symm
    unfold lift sub at e
    simp only [sub,walk,u,v,e]
  | _ => simp_all only [sub,walk,id_eq]

theorem identity (x : Expr) : sub x Expr.var = x := by
  have e : lift Expr.var = Expr.var := by funext i; cases i <;> rfl
  unfold lift at e
  induction x <;> simp_all only [sub,walk,id_eq]

abbrev Result := List Bool × Nat
abbrev Input := Nat → Result

def val (v : List Bool) : Result := (v,0)
def extend (v : List Bool) (d : Input) := cons (val v) d

def eval : Expr → Input → Result
  | .empty, _ => val []
  | .var i, d => d i
  | .push b x, d => ((eval x d).1 ++ [b],(eval x d).2 + 1)
  | .cat x y, d => ((eval x d).1 ++ (eval y d).1,(eval x d).2 + (eval y d).2)
  | .bind x y, d =>
    let a := eval x d
    let b := eval y (extend a.1 d)
    (b.1,a.2+b.2)

theorem renameEval (x : Expr) (r : Nat → Nat) (d : Input) :
    eval (ren x r) d = eval x (d ∘ r) := by
  induction x generalizing d r with
  | bind x y u v =>
    have e (l) : extend l d ∘ bump r = extend l (d ∘ r) := by funext i; cases i <;> rfl
    unfold bump at e
    simp only [ren,walk,eval,u,v,e]
  | _ => simp_all only [ren,walk,eval,Function.comp_apply]

def route (s : Nat → Expr) (d : Input) : Input := fun i => eval (s i) d

theorem evalSub (x : Expr) (s : Nat → Expr) (d : Input) :
    eval (sub x s) d = eval x (route s d) := by
  induction x generalizing d s with
  | bind x y u v =>
    have e (l) : route (lift s) (extend l d) = extend l (route s d) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact renameEval (s i) Nat.succ (extend l d)
    unfold lift at e
    simp only [sub,walk,eval,u,v,e]
  | _ => simp_all only [sub,walk,eval,id_eq,route]

/-- Inputs price the open expressions. A test sees the exact value and
the residual budget, not the implementation of the expression. -/
abbrev Test := Input × Nat × Result
def ok (x : Expr) (t : Test) :=
  pay (eval x t.1).1 (eval x t.1).2 t.2.1 = some t.2.2

theorem pulls (s : Nat → Expr) : Pulls ok ok (fun x => sub x s) :=
  fun ⟨d,h,v⟩ => ⟨(route s d,h,v),fun x => by simp only [ok,evalSub]⟩

theorem closedSub (s : Nat → Expr) : Continuous ok ok (fun x => sub x s) :=
  pullsContinuous _ _ (pulls s)

theorem exactObs (x y : Expr) : le ok x y ↔ eval x = eval y := by
  constructor
  · intro e
    funext d
    let a := eval x d
    have test (h : Nat) (k : a.2 ≤ h) :=
      e (d,h,a.1,h-a.2) (by simp only [ok,pay]; exact ite_eq_left k)
    have t := test (a.2 + (eval y d).2) (by omega)
    simp only [ok,pay,ite_eq_left (show (eval y d).2 ≤ a.2 + (eval y d).2 by omega),
      Option.some.injEq,Prod.mk.injEq] at t
    change a = eval y d
    exact Prod.ext t.1.symm (by omega)
  · intro e t
    simp only [ok,e,imp_self]

def Maps (g d : Ctx) (s : Nat → Expr) (ρ : Input) :=
  ∀ i n, g[i]? = some n → infer d (s i) = some (n,(ρ i).2)

theorem renameType {g d : Ctx} (x : Expr) (r : Nat → Nat)
    (h : ∀ i, d[r i]? = g[i]?) : infer d (ren x r) = infer g x := by
  induction x generalizing g d r with
  | var i => simp [ren,walk,infer,h]
  | bind x y u v =>
    have e (n : Nat) (i : Nat) : (n::d)[bump r i]? = (n::g)[i]? := by
      cases i with
      | zero => rfl
      | succ i => exact h i
    unfold bump at e
    simp only [ren,walk,infer,u r h]
    cases infer g x with
    | none => rfl
    | some a => simp [v _ (e a.1)]
  | empty => rfl
  | push b x u => simp only [ren,walk,infer,u r h]
  | cat x y u v => simp only [ren,walk,infer,u r h,v r h]

theorem lifted {g d s ρ} (m : Maps g d s ρ) (n : Nat) (v : List Bool) :
    Maps (n::g) (n::d) (lift s) (extend v ρ) := by
  intro i k e
  cases i with
  | zero => simp at e; subst k; rfl
  | succ i =>
    exact (renameType (g := d) (d := n::d) (s i) Nat.succ
      (fun _ => rfl)).trans (m i k e)

theorem typed (i) (t : Tree S i) (d : Ctx) :
    match i with
    | .ctx _ => True
    | .vec g x n => ∀ s ρ, Maps g d s ρ → infer d (sub x s) = some (n,(eval x ρ).2) := by
  induction t generalizing d with
  | node a k ih =>
    change Rule _ at a
    cases a with
    | nil | ext => trivial
    | empty => exact fun _ _ _ => rfl
    | var g i n e => exact fun _ _ h => h i n e
    | push g b x n =>
      intro s ρ m
      simp [sub,walk,infer,eval,ih () d s ρ m]
    | cat g x y n l =>
      intro s ρ m
      simp [sub,walk,infer,eval,ih false d s ρ m,ih true d s ρ m]
    | bind g x y n l =>
      intro s ρ m
      have b := ih true (n::d) _ _ (lifted m n (eval x ρ).1)
      unfold lift at b
      simp [sub,walk,infer,eval,ih false d s ρ m,b]

-- The untyped input reads the same store as the erased evaluator.
def input (g : Ctx) (d : Env g) : Input := fun i => val (((store g d).drop i).headD [])

theorem atVar (g : Ctx) (i n) (e : g[i]? = some n) (d : Env g) :
    input g d i = val (lookup g i n e d).toList := by
  simp only [input,List.headD_eq_head?_getD,List.head?_drop,found g i n e d,Option.getD_some]

theorem input_cons {g : Ctx} {n} (d : Env g) (v : Vector Bool n) :
    input (n::g) ⟨d,v⟩ = extend v.toList (input g d) := by
  funext i
  cases i <;> rfl

theorem agrees (i) (t : Tree S i) :
    match i, fold interpret i t, fold charge i t with
    | .ctx _, _, r => r = 0
    | .vec g x _, f, r => ∀ d, eval x (input g d) = ((f d).toList,r) := by
  induction t with
  | node a k ih =>
    change Rule _ at a
    cases a with
    | nil => rfl
    | ext => exact ih ()
    | empty =>
      intro d
      have h : fold charge _ (k ()) = 0 := sound _ (k ())
      simp [eval,fold,charge,interpret,h,val]
    | var g i n e =>
      intro d
      have h : fold charge _ (k ()) = 0 := sound _ (k ())
      simp [eval,fold,charge,interpret,h,atVar g i n e d,val]
    | push g b x n =>
      intro d
      simp [eval,fold,charge,interpret,Vector.toList_push,ih () d]
    | cat g x y n l =>
      intro d
      simp [eval,fold,charge,interpret,ih false d,ih true d]
    | bind g x y n l =>
      intro d
      have b := ih true ⟨d,fold interpret _ (k false) d⟩
      rw [input_cons] at b
      simp only [eval,fold,charge,interpret,ih false d,b]


variable {g d : Ctx} {x : Expr} {n : Nat} {s : Nat → Expr}
def Typed (g d : Ctx) (s : Nat → Expr) :=
  ∀ i m, g[i]? = some m → Nonempty (Tree S (.vec d (s i) m))

theorem prices (h : Typed g d s) (v : Env d) :
    Maps g d s (route s (input d v)) := by
  intro i m e
  obtain ⟨t⟩ := h i m e
  unfold route
  rw [agrees _ t v]
  exact sound _ t

/-- One observation connects the original derivation, substituted
derivation with a local split, and the independently erased evaluator. -/
theorem fundamental (t : Tree S (.vec g x n)) (m : Typed g d s)
    (v : Env d) (h : Nat) (Q : List Bool → Nat → Prop) :
    let a := eval x (route s (input d v))
    Valid (.vec d (sub x s) n) a.2 ∧ a.1.length = n ∧
    (Nonempty (Joint (fits charge) (.vec d (sub x s) n) h) ↔ a.2 ≤ h) ∧
    ((∃ k, run (store d v) (sub x s) h = some (a.1,k) ∧ Q a.1 k ∧
      ∀ f, run (store d v) (sub x s) (h+f) = some (a.1,k+f)) ↔
      a.2 ≤ h ∧ Q a.1 (h-a.2)) := by
  let a := eval x (route s (input d v))
  have b : infer d (sub x s) = some (n,a.2) := typed _ t d s _ (prices m v)
  obtain ⟨proof⟩ := (checking ..).mpr b
  let p := erase _ _ proof
  have e : a = ((fold interpret _ p v).toList,fold charge _ p) :=
    (evalSub x s (input d v)).symm.trans (agrees _ p v)
  refine ⟨(checking ..).mpr b,?_,?_,?_⟩
  · change a.1.length = n
    rw [e]
    simp
  · rw [accepts,b]
    simp [a]
  · have value : a.1 = (fold interpret _ p v).toList := congrArg Prod.fst e
    have j := Kernel.fundamental proof (CompositionOrigin.Telescope.unit (telescope d)) v h Q
    simp only [CompositionOrigin.Telescope.readUnit,id_eq] at j
    change (∃ k, run (store d v) (sub x s) h = some (a.1,k) ∧ Q a.1 k ∧
      ∀ f, run (store d v) (sub x s) (h+f) = some (a.1,k+f)) ↔
      a.2 ≤ h ∧ Q a.1 (h-a.2)
    rw [value]
    exact j

/-- Restrict tests to actual typed substitutions and executable stores.
This does not assume that every abstract price table is realizable. -/
structure Client (g : Ctx) where
  target : Ctx
  inst : Nat → Expr
  valid : Typed g target inst
  env : Env target
  budget : Nat
  result : Result

def passes (g : Ctx) (x : Expr) (c : Client g) :=
  run (store c.target c.env) (sub x c.inst) c.budget = some c.result

def abstractTest (c : Client g) : Test :=
  (route c.inst (input c.target c.env),c.budget,c.result)

theorem operational (t : Tree S (.vec g x n)) (c : Client g) :
    passes g x c ↔ ok x (abstractTest c) := by
  obtain ⟨p⟩ := build _ _ _ _ (typed _ t c.target c.inst _ (prices c.valid c.env))
  simp only [passes,ok,abstractTest,correct _ p c.env,← evalSub,agrees _ p c.env]

variable {e : Ctx} {r : Nat → Expr}

theorem composeTyped (a : Typed g d s) (b : Typed d e r) :
    Typed g e (fun i => sub (s i) r) := by
  have env (Γ : Ctx) : Nonempty (Env Γ) := by
    induction Γ with
    | nil => exact ⟨()⟩
    | cons n _ ih => obtain ⟨v⟩ := ih; exact ⟨⟨v,Vector.replicate n false⟩⟩
  obtain ⟨v⟩ := env e
  intro i l h
  obtain ⟨t⟩ := a i l h
  exact build _ _ _ _ (typed _ t e r _ (prices b v))

theorem clientPulls (a : Typed g d s) :
    Pulls (passes g) (passes d) (fun x => sub x s) := by
  intro c
  refine ⟨⟨c.target,_,composeTyped a c.valid,c.env,c.budget,c.result⟩,?_⟩
  intro y
  simp only [passes,fusion]

theorem contract (a : Typed g d s) :
    Continuous (passes g) (passes d) (fun x => sub x s) :=
  pullsContinuous _ _ (clientPulls a)

theorem soundObs {y : Expr} (t : Tree S (.vec g x n)) (u : Tree S (.vec g y n))
    (h : le ok x y) : le (passes g) x y :=
  fun c k => (operational u c).mpr (h _ ((operational t c).mp k))

end CoGeneration.Kernel.Replace
