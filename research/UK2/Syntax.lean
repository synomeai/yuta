import YutaCore.Usage

namespace UK2
open YutaCore (Mode Calls)
-- Raw de Bruijn indices, checked at lookup. Methods and motives are ordinary
-- lambdas, so extending the syntax adds no new binding convention.
inductive Expr where
  | univ (level : Nat)
  | var (i : Nat)
  | pi (k : Calls) (b : Mode) (a t : Expr)
  | lam (k : Calls) (b : Mode) (a t : Expr)
  | app (f x : Expr)
  | sigma (b c : Mode) (a t : Expr)
  | pack (s x y : Expr)
  | split (x m t : Expr)
  | global (id : String)
  | fam (id : String) (indices : List Expr)
  | intro (id : String) (tag : Nat) (args : List Expr)
  | elim (id : String) (routes : List (List Bool)) (motive : Expr)
      (arms : List Expr) (subject : Expr)
  deriving Repr, Inhabited
-- Transparent structural equality, including nested constructor arguments.
mutual
def Expr.eqb : Expr → Expr → Bool
  | .univ i,.univ j | .var i,.var j => i == j
  | .global i,.global j => i == j
  | .pi k b a t,.pi l c x y | .lam k b a t,.lam l c x y =>
    k == l && b == c && a.eqb x && t.eqb y
  | .sigma b c a t,.sigma e f x y => b == e && c == f && a.eqb x && t.eqb y
  | .app a t,.app x y => a.eqb x && t.eqb y
  | .pack s a t,.pack r x y | .split s a t,.split r x y => s.eqb r && a.eqb x && t.eqb y
  | .fam i xs,.fam j ys => i == j && Expr.eqbs xs ys
  | .intro i k xs,.intro j l ys => i == j && k == l && Expr.eqbs xs ys
  | .elim i p a xs t,.elim j q b ys u =>
    i == j && p == q && a.eqb b && Expr.eqbs xs ys && t.eqb u
  | _,_ => false
def Expr.eqbs : List Expr → List Expr → Bool
  | [],[] => true
  | x::xs,y::ys => x.eqb y && Expr.eqbs xs ys
  | _,_ => false
end

theorem Expr.eqb_iff (a b : Expr) : a.eqb b = true ↔ a = b := by
  induction a using Expr.rec
    (motive_2 := fun xs => ∀ ys, Expr.eqbs xs ys = true ↔ xs = ys) generalizing b with
  | nil | cons => rename_i ys; cases ys <;> simp_all [Expr.eqbs]
  | _ => cases b <;> simp_all [Expr.eqb,and_assoc]

instance : BEq Expr := ⟨Expr.eqb⟩
instance : LawfulBEq Expr where
  eq_of_beq := (Expr.eqb_iff _ _).mp
  rfl := (Expr.eqb_iff _ _).mpr rfl

def embed : YutaCore.Term n → Expr
  | .univ l => .univ l
  | .var i => .var i.val
  | .pi k b a t => .pi k b (embed a) (embed t)
  | .lam k b a t => .lam k b (embed a) (embed t)
  | .app f x => .app (embed f) (embed x)
  | .sigma b c a t => .sigma b c (embed a) (embed t)
  | .pack s x y => .pack (embed s) (embed x) (embed y)
  | .split x m t => .split (embed x) (embed m) (embed t)

-- Simultaneous substitution. Bound variables are fixed, incoming open
-- terms are weakened by the number of crossed binders.
def mapVars (f : Nat → Nat → Expr) (d : Nat) : Expr → Expr
  | .univ l => .univ l
  | .var i => if i < d then .var i else f d (i-d)
  | .pi k b a t => .pi k b (mapVars f d a) (mapVars f (d+1) t)
  | .lam k b a t => .lam k b (mapVars f d a) (mapVars f (d+1) t)
  | .app g x => .app (mapVars f d g) (mapVars f d x)
  | .sigma b c a t => .sigma b c (mapVars f d a) (mapVars f (d+1) t)
  | .pack s x y => .pack (mapVars f d s) (mapVars f d x) (mapVars f d y)
  | .split x m t => .split (mapVars f d x) (mapVars f (d+1) m) (mapVars f (d+2) t)
  | .global i => .global i
  | .fam i xs => .fam i (xs.map (mapVars f d))
  | .intro i j xs => .intro i j (xs.map (mapVars f d))
  | .elim i p m bs x => .elim i p (mapVars f d m) (bs.map (mapVars f d)) (mapVars f d x)

def lift (n : Nat) := mapVars (fun d i => .var (i+n+d)) 0
def subst (xs : List Expr) := mapVars (fun d i =>
  match xs[i]? with
  | some x => lift d x
  | none => .var (i-xs.length+d)) 0

-- Replace the pair binder by two component binders in one traversal.
-- An outer variable at i+1 becomes i+2, including under nested binders.
def exposePair (s : Expr) := mapVars (fun d i =>
  if i = 0 then .pack (lift (2+d) s) (.var (1+d)) (.var d)
  else .var (i+1+d)) 0

def apps := List.foldl Expr.app
abbrev E := Except String

-- A single head step. Only direct children marked by the route descend.
def step : Expr → Option Expr
  | .app (.lam _ _ _ t) x => some (subst [x] t)
  | .split (.pack _ x y) _ t => some (subst [y,x] t)
  | .elim i p m bs (.intro k j xs) => do
    guard (i == k)
    let b ← bs[j]?
    let bits ← p[j]?
    guard (bits.length == xs.length)
    return apps b ((xs.zip bits).flatMap fun (x,r) =>
      if r then [x,.elim i p m bs x] else [x])
  | _ => none

def conversionExhausted := "conversion budget exhausted"
def checkingExhausted := "checking budget exhausted"

def norm : Nat → Expr → E Expr
  | 0,_ => throw conversionExhausted
  | n+1,t => do
    let go := norm n
    if let some u := step t then return ← go u
    let u ← match t with
      | .pi k b a e => pure (Expr.pi k b (← go a) (← go e))
      | .lam k b a e => pure (.lam k b (← go a) (← go e))
      | .app f x => pure (.app (← go f) (← go x))
      | .sigma b c a e => pure (.sigma b c (← go a) (← go e))
      | .pack s x y => pure (.pack (← go s) (← go x) (← go y))
      | .split x m e => pure (.split (← go x) (← go m) (← go e))
      | .fam i xs => pure (.fam i (← xs.mapM go))
      | .intro i j xs => pure (.intro i j (← xs.mapM go))
      | .elim i p m bs x => pure (.elim i p (← go m) (← bs.mapM go) (← go x))
      | _ => pure t
    if let some v := step u then go v else return u

end UK2
