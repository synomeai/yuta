import Foundations.F4
import K95

namespace Yuta.F5
open K7 Mixed K1

def renamePlan {n m : Nat} (ρ : Ren n m) : Plan n → Plan m
  | .missing => .missing
  | .var i => .var (ρ i)
  | .lam b t => .lam b (renamePlan (up ρ) t)
  | .app f x => .app (renamePlan ρ f) (renamePlan ρ x)
  | .pack b c x y => .pack b c (renamePlan ρ x) (renamePlan ρ y)
  | .split b c r t => .split b c (renamePlan ρ r) (renamePlan (up (up ρ)) t)

def shift (p : Plan n) := renamePlan Fin.succ p

-- Plan morphisms must account for binders, including both fields of split.
def replace {n m : Nat} (σ : Fin n → Plan m) : Plan n → Plan m
  | .missing => .missing
  | .var i => σ i
  | .lam b t => .lam b (replace (Fin.cases (.var 0) (fun i => shift (σ i))) t)
  | .app f x => .app (replace σ f) (replace σ x)
  | .pack b c x y => .pack b c (replace σ x) (replace σ y)
  | .split b c r t => .split b c (replace σ r)
      (replace (Fin.cases (.var 0) (Fin.cases (.var 1) (fun i => shift (shift (σ i))))) t)

-- A node records what the actual scanner saw, not an estimate from a solver.
structure Node (ports n : Nat) where
  ctx : Ctx n
  term : Term n
  cost : Demand n
  plan : Plan n
  origin : Fin ports → Nat
  scanned : scan exactView ctx term = some (cost,plan)

variable {a : Node k n} {b : Node k m} {c : Node k l}

structure Edge (a : Node k n) (b : Node k m) where
  σ : Sub n m
  matrix : Mat D m n
  plans : Fin n → Plan m
  typed : Images a.ctx b.ctx σ
  applied : b.term = sub σ a.term
  images : ∀ i, scan exactView b.ctx (σ i) = some (fun j => matrix j i,plans i)
  budget : Maps (modes a.ctx) (modes b.ctx) matrix
  measured : b.cost = act matrix a.cost
  projected : b.plan = replace plans a.plan
  shared : b.origin = a.origin
  valid : contextOK exactView b.ctx && contracts exactView b.term
  runnable : (emit (layout a.ctx) a.plan).isSome → (emit (layout b.ctx) b.plan).isSome

-- Keep intermediate obligations. The flattened result is for application,
-- never accepted in place of a path of checked edges.
structure Route (a : Node k n) (b : Node k m) where
  σ : Sub n m
  matrix : Mat D m n
  transform : Plan n → Plan m
  typed : Images a.ctx b.ctx σ
  applied : b.term = sub σ a.term
  budget : Maps (modes a.ctx) (modes b.ctx) matrix
  measured : b.cost = act matrix a.cost
  projected : b.plan = transform a.plan
  shared : b.origin = a.origin
  valid : contextOK exactView b.ctx && contracts exactView b.term
  runnable : (emit (layout a.ctx) a.plan).isSome → (emit (layout b.ctx) b.plan).isSome

def Edge.route (e : Edge a b) : Route a b :=
  ⟨e.σ,e.matrix,replace e.plans,e.typed,e.applied,e.budget,e.measured,e.projected,
   e.shared,e.valid,e.runnable⟩

def Route.thenDo (f : Route a b) (g : Route b c) : Route a c where
  σ := sub g.σ ∘ f.σ
  matrix := mul g.matrix f.matrix
  transform := g.transform ∘ f.transform
  typed := f.typed.comp g.typed
  applied := by rw [g.applied,f.applied,sub_sub]
  budget := f.budget.comp g.budget
  measured := by rw [g.measured,f.measured,compose]
  projected := by rw [g.projected,f.projected]; rfl
  shared := g.shared.trans f.shared
  valid := g.valid
  runnable := g.runnable ∘ f.runnable

inductive Path : {n m : Nat} → Node k n → Node k m → Type where
  | edge {n m : Nat} {a : Node k n} {b : Node k m} : Edge a b → Path a b
  | join {n m l : Nat} {a : Node k n} {b : Node k m} {c : Node k l} : Path a b → Path b c → Path a c

def flatten {n m : Nat} {a : Node k n} {b : Node k m} : Path a b → Route a b
  | .edge e => e.route
  | .join p q => (flatten p).thenDo (flatten q)

theorem checked (p : Path a b) {T : Term n} (ht : Has a.ctx a.term T)
    (ok : OK (modes a.ctx) a.cost) :
    checkWith exactView b.ctx b.term =
      some (sub (flatten p).σ T,(flatten p).transform a.plan) := by
  let r := flatten p
  have ty : Has b.ctx b.term (sub r.σ T) := r.applied.symm ▸ ht.subst r.typed
  have fit : OK (modes b.ctx) b.cost := r.measured.symm ▸ r.budget _ ok
  have inferred := complete ty
  unfold infer at inferred
  change _ = some (sub r.σ T,r.transform a.plan)
  rw [← r.projected]
  simp [checkWith,r.valid,inferred,b.scanned,guard,fit.1,fit.2]

end Yuta.F5

namespace Yuta.F5.Example
open K7 Mixed K1 F4.Sample

def ty : Term n := .sigma .linear .linear fnTy fnTy
def two := Ctx.bind (.bind .nil .linear fnTy) .linear fnTy
def pair (i j : Fin 2) : Node 1 2 :=
  ⟨two,.pack ty (.var i) (.var j),
   (fun k => hi .linear * basis i k + hi .linear * basis j k),
   .pack true true (.var i) (.var j),fun _ => 17,rfl⟩
def switch (i : Fin 2) : Fin 2 := i.rev
def perm : Mat D 2 2 := fun i j => basis (switch j) i

def swap (i j : Fin 2) : Edge (pair i j) (pair (switch i) (switch j)) where
  σ := fun k => .var (switch k)
  matrix := perm
  plans := fun k => .var (switch k)
  typed := by intro k; revert k; simp [Fin.forall_fin_succ]; constructor <;> exact sound rfl
  applied := rfl
  images := fun _ => rfl
  budget := (checkBounds_exact _).mp (by change checkBounds (modes two) (modes two) perm = true; decide)
  measured := by
    funext k; revert i j k
    simp [Fin.forall_fin_succ]
    repeat' first | constructor | rfl
  projected := rfl
  shared := rfl
  valid := rfl
  runnable := by
    intro _
    revert i j
    simp [Fin.forall_fin_succ]
    decide

def twice : Path (pair 0 1) (pair 0 1) := .join (.edge (swap 0 1)) (.edge (swap 1 0))
example : (flatten twice).σ 0 = .var 0 := rfl
example : (flatten twice).transform (pair 0 1).plan = (pair 0 1).plan := rfl

-- All three slot types are definitionally identical.
def one (u : Mode) := Ctx.bind .nil u fnTy
theorem sameType (u v : Mode) : Images (one u) (one v) Term.var := by
  intro i; revert i; simp [Fin.forall_fin_succ]; exact sound rfl
#guard !checkBounds (modes (one .linear)) (modes (one .erased)) eye
#guard !checkBounds (modes (one .erased)) (modes (one .linear)) eye
#guard checkBounds (modes (one .linear)) (modes (one .linear)) (mul eye eye)
#guard !(K98.executable (one .erased) (.var 0))
#guard K98.executable (one .linear) (.var 0)

-- Erased/live usage can hide a missing declaration identity even when
-- all K7 types and counts at both ends are identical.
def named (id : Nat) : Node 1 1 :=
  ⟨one .linear,.var 0,basis 0,.var 0,fun _ => id,rfl⟩
example : ¬Nonempty (Edge (named 0) (named 1)) := by
  rintro ⟨e⟩
  have bad := congrFun e.shared 0
  contradiction
end Yuta.F5.Example

namespace Yuta.F5.Example
open K7 Mixed K1
def inputType := Ctx.bind .nil .linear (.univ 1)
def emptyMatrix : Mat D 0 1 := Fin.elim0
example : Images inputType .nil (single (.univ 0)) := plug Has.univ
#guard checkBounds (modes inputType) (modes .nil) emptyMatrix
#guard K98.executable inputType (.var 0)
#guard (checkWith exactView .nil (.univ 0)).isSome
#guard !K98.executable .nil (.univ 0)
example : checkWith exactView two (pair 0 1).term =
    some (sub (flatten twice).σ ty,(flatten twice).transform (pair 0 1).plan) :=
  checked twice (sound rfl) (by unfold OK; decide)
end Yuta.F5.Example
