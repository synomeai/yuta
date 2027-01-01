import Yuta.Kernel_CoGeneration_Kernel
import Yuta.Kernel_CompositionOrigin_Comprehension

namespace CoGeneration.Kernel
open CompositionOrigin.Telescope

def Env : Ctx → Type
  | [] => Unit
  | n::g => Sigma (fun _ : Env g => Vector Bool n)

def telescope : ∀ g, Tel (Env g)
  | [] => .nil
  | n::g => .snoc (telescope g) (fun _ => Vector Bool n)

abbrev Store := List (List Bool)
def store : ∀ g, Env g → Store
  | [], _ => []
  | _::g, d => d.2.toList :: store g d.1

def lookup : ∀ g : Ctx, ∀ i n : Nat, g[i]? = some n → Env g → Vector Bool n
  | [], _, _, e, _ => by simp at e
  | _::_, 0, _, e, d => by simp at e; subst_vars; exact d.2
  | _::g, i+1, n, e, d => lookup g i n e d.1

theorem found (g : Ctx) (i n : Nat) (e : g[i]? = some n) (d : Env g) :
    (store g d)[i]? = some (lookup g i n e d).toList := by
  induction g generalizing i with
  | nil => simp at e
  | cons m g ih =>
    cases i with
    | zero => simp at e; subst n; rfl
    | succ i => exact ih i e d.1

def Meaning : Ix → Type
  | .ctx _ => Unit
  | .vec g _ n => Env g → Vector Bool n

def interpret : Alg S Meaning
  | _, .nil, _ | _, .ext .., _ => ()
  | _, .empty _, _ => fun _ => #v[]
  | _, .var g i n e, _ => lookup g i n e
  | _, .push _ b .., k => fun d => (k () d).push b
  | _, .cat .., k => fun d => k false d ++ k true d
  | _, .bind .., k => fun d => k true ⟨d,k false d⟩

/-- Independent erasure. No type annotations, resource formula,
derivation, or typed environment is passed to this evaluator. -/
abbrev Run := Nat → Option (List Bool × Nat)
def run (d : Store) : Expr → Run
  | .empty, h => some ([],h)
  | .var i, h => d[i]?.map fun x => (x,h)
  | .push b x, h => (run d x h).bind fun u =>
    if u.2 = 0 then none else some (u.1 ++ [b],u.2-1)
  | .cat x y, h => (run d x h).bind fun u =>
    (run d y u.2).map fun v => (u.1 ++ v.1,v.2)
  | .bind x y, h => (run d x h).bind fun u => run (u.1::d) y u.2

def pay (xs : List Bool) (r : Nat) : Run := fun h =>
  if r ≤ h then some (xs,h-r) else none

theorem payBind (v w : List Bool) (a b : Nat) (k : List Bool → Run)
    (e : k v = pay w b) (h : Nat) :
    ((pay v a h).bind fun x => k x.1 x.2) = pay w (a+b) h := by
  simp only [pay]
  split
  · simp only [Option.bind_some,e,pay]
    split <;> split <;> simp_all <;> omega
  · rw [Option.bind_none,ite_eq_right (by omega)]

theorem correct (i) (t : Tree S i) :
    match i, fold interpret i t, fold charge i t with
    | .ctx _, _, _ => True
    | .vec g e _, f, r => ∀ d, run (store g d) e = pay (f d).toList r := by
  induction t with
  | node a k ih =>
    change Rule _ at a
    cases a with
    | nil | ext => trivial
    | empty =>
      intro d
      funext h
      have z : fold charge _ (k ()) = 0 := sound _ (k ())
      simp [run,fold,interpret,charge,pay,z]
    | var g i n e =>
      intro d
      funext h
      have z : fold charge _ (k ()) = 0 := sound _ (k ())
      simp [run,fold,interpret,charge,pay,z,found g i n e d]
    | push g b x n =>
      intro d
      funext h
      have u := ih ()
      change ∀ d, run (store g d) x = _ at u
      simp only [run,fold,interpret,charge,u d,Vector.toList_push]
      refine payBind _ _ _ 1 (fun l r =>
        if r = 0 then none else some (l ++ [b],r-1)) ?_ h
      funext r
      cases r <;> simp [pay]
    | cat g x y n m =>
      intro d
      funext h
      have u := ih false
      have v := ih true
      change ∀ d, run (store g d) x = _ at u
      change ∀ d, run (store g d) y = _ at v
      simp only [run,fold,interpret,charge,u d,v d,Vector.toList_append]
      refine payBind _ _ _ _ (fun l r =>
        (pay (fold interpret _ (k true) d).toList (fold charge _ (k true)) r).map
          fun z => (l ++ z.1,z.2)) ?_ h
      funext r
      unfold pay
      split <;> rfl
    | bind g x y n m =>
      intro d
      funext h
      have u := ih false
      have v := ih true
      change ∀ d, run (store g d) x = _ at u
      change ∀ d, run (store (n::g) d) y = _ at v
      simp only [run,fold,interpret,charge,u d]
      have w := v ⟨d,fold interpret _ (k false) d⟩
      exact payBind _ _ _ _ (fun l => run (l :: store g d) y) w h

/-- A single guarantee for a generated proof. Typed interpretation uses
the original tree. Execution sees only the erased term and the raw store.
The result assertion may inspect the remaining budget. -/
theorem fundamental {g : Ctx} {e : Expr} {n r : Nat}
    (p : Proof (.vec g e n) r) {D : Type} (c : Col D (telescope g)) (d : D)
    (h : Nat) (Q : List Bool → Nat → Prop) :
    let env := read (telescope g) c d
    let v : Vector Bool n := fold interpret _ (erase _ _ p) env
    let exec := run (store g env) e
    (∃ k, exec h = some (v.toList,k) ∧ Q v.toList k ∧
      ∀ f, exec (h+f) = some (v.toList,k+f)) ↔ r ≤ h ∧ Q v.toList (h-r) := by
  let t := erase _ _ p
  have a : r = fold charge _ t := (computedIff ..).mp ⟨recover _ _ p⟩
  let env := read (telescope g) c d
  have u : run (store g env) e = pay (fold interpret _ t env).toList r := by
    rw [a]
    exact correct _ t env
  dsimp only
  rw [u]
  simp only [pay]
  constructor
  · rintro ⟨k,b,q,_⟩
    split at b
    · cases b; exact ⟨by assumption,q⟩
    · contradiction
  · rintro ⟨b,q⟩
    refine ⟨_,ite_eq_left b,q,?_⟩
    intro f
    rw [ite_eq_left (by omega),show h+f-r = h-r+f by omega]

theorem predict (g : Ctx) (e : Expr) (n r : Nat) (a : infer g e = some (n,r)) (d : Env g) :
    ∃ v : Vector Bool n, ∀ h, run (store g d) e h =
      if r ≤ h then some (v.toList,h-r) else none := by
  obtain ⟨t⟩ := build g e n r a
  have eq : infer g e = some (n,fold charge _ t) := sound _ t
  obtain rfl : r = fold charge _ t := (Prod.mk.inj (Option.some.inj (a.symm.trans eq))).2
  exact ⟨fold interpret _ t d,congrFun (correct _ t d)⟩

end CoGeneration.Kernel
