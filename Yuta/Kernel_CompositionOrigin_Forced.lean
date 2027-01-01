import Yuta.Kernel_CompositionOrigin_Substitution

/-! Is the choice of binder extension forced? Fix only the structural
traversal and the number of binders on each edge of the syntax tree. -/
namespace CompositionOrigin.Forced
open Yuta.Term Yuta.Metatheory CompositionOrigin.Substitution

section
variable (U : Sub → Sub)
mutual
def walk : Expr → Sub → Expr
  | .univ l => fun _ => .univ l
  | .var i => fun s => s i
  | .pi k b a t => node (.pi k b) (walk a) (walk t ∘ U)
  | .lam k b a t => node (.lam k b) (walk a) (walk t ∘ U)
  | .app f x => node .app (walk f) (walk x)
  | .sigma b c a t => node (.sigma b c) (walk a) (walk t ∘ U)
  | .pack a x y => fork (node Expr.pack (walk a) (walk x)) (walk y)
  | .split x m t => fork (node Expr.split (walk x) (walk m ∘ U))
      (walk t ∘ U ∘ U)
  | .global k => fun _ => .global k
  | .fam k xs => Expr.fam k ∘ many xs
  | .intro k j xs => Expr.intro k j ∘ many xs
  | .elim k p m bs x => fork (node (Expr.elim k p) (walk m) (many bs)) (walk x)
def many : List Expr → Sub → List Expr
  | [] => fun _ => []
  | t::ts => node List.cons (walk t) (many ts)
end
end

def shift : Sub := fun i => .var (i+1)
def compose (U : Sub → Sub) (r s : Sub) : Sub := fun i => walk U (r i) s

structure Scoped (U : Sub → Sub) : Prop where
  fresh : ∀ s, U s 0 = .var 0
  square : ∀ s, compose U shift (U s) = compose U s shift

variable {U V : Sub → Sub}

theorem Scoped.old (h : Scoped U) (s : Sub) (i : Nat) :
    U s (i+1) = walk U (s i) shift := congrFun (h.square s) i

theorem agree (P : Sub → Prop)
    (same : ∀ s, P s → U s = V s) (closed : ∀ s, P s → P (U s))
    (t : Expr) : ∀ s, P s → walk U t s = walk V t s := by
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ s, P s → many U xs s = many V xs s) with
  | nil => rfl
  | cons _ _ ih it s hs => simp only [many,node,fork,Function.comp_apply,ih s hs,it s hs]
  | _ =>
    intro s hs
    have h1 := closed s hs
    have h2 := closed _ h1
    have e := same s hs
    have d := same _ h1
    simp only [walk,node,fork,Function.comp_apply,← e,← d] <;> congr 1 <;> solve | apply_assumption <;> assumption

def Ren (s : Sub) := ∀ i, ∃ j, s i = .var j

def step (s : Sub) : Sub
  | 0 => .var 0
  | i+1 => match s i with
    | .var j => .var (j+1)
    | t => t

theorem stable (s : Sub) (hs : Ren s) : Ren (step s) := by
  intro i
  cases i with
  | zero => exact ⟨0,rfl⟩
  | succ i =>
    obtain ⟨j,h⟩ := hs i
    exact ⟨j+1, by simp [step,h]⟩

def derive (s : Sub) : Sub
  | 0 => .var 0
  | i+1 => walk step (s i) shift

theorem derivedScoped : Scoped derive := by
  constructor
  · exact fun _ => rfl
  intro s
  funext i
  change walk step (s i) shift = walk derive (s i) shift
  apply agree Ren _ stable _ _ (fun j => ⟨j+1,rfl⟩)
  intro r hr
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨j,h⟩ := hr k
    simp [step,derive,h,walk,shift]

theorem forced (h : Scoped U) : U = derive := by
  funext s i
  cases i with
  | zero => exact h.fresh s
  | succ i =>
    rw [h.old,derive]
    symm
    apply agree Ren _ stable _ _ (fun j => ⟨j+1,rfl⟩)
    intro r hr
    funext k
    cases k with
    | zero => exact (h.fresh r).symm
    | succ k =>
      obtain ⟨j,e⟩ := hr k
      simp [step,h.old,e,walk,shift]

/- Comparison only. The construction above does not invoke up or run. -/
theorem reference (t : Expr) (s : Sub) : walk up t s = run s t := by
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ s, many up xs s = xs.map (run s)) generalizing s with
  | _ => simp_all [walk,many,node,fork]

theorem referenceScoped : Scoped up := by
  constructor
  · exact fun _ => rfl
  intro s
  funext i
  change lift 1 (s i) = walk up (s i) shift
  rw [reference,← runShift]
  rfl

theorem verified (t : Expr) (s : Sub) : walk derive t s = run s t := by
  rw [← forced referenceScoped,reference]

theorem naiveUnit (t : Expr) : walk id t Expr.var = t := by
  induction t using Expr.rec
    (motive_2 := fun xs => many id xs Expr.var = xs) with
  | _ => simp_all [walk,many,node,fork]

theorem naiveFusion (t : Expr) (r s : Sub) :
    walk id (walk id t r) s = walk id t (compose id r s) := by
  induction t using Expr.rec
    (motive_2 := fun xs => many id (many id xs r) s = many id xs (compose id r s)) with
  | _ => simp_all [walk,many,node,fork,compose]

theorem naiveFails : ¬ Scoped id := by
  intro h
  have e : Expr.var 1 = .var 0 := h.fresh shift
  cases e

/-- Fixing the new name alone permits capture of an old one. -/
def stale (s : Sub) : Sub
  | 0 => .var 0
  | i+1 => s i

theorem freshOnly : (∀ s, stale s 0 = .var 0) ∧ ¬ Scoped stale := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have e : Expr.var 0 = .var 1 := h.old Expr.var 0
  cases e

#print axioms forced
#print axioms derivedScoped
#print axioms verified
#print axioms naiveFusion
#print axioms freshOnly
end CompositionOrigin.Forced
