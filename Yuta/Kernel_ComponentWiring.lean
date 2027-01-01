import Yuta.Kernel_ResourceConservation

open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Wiring
open Yuta.Term Yuta.Metatheory

-- g lists requirements, h supplies them. Both see the same globals.
structure Wire (d : Env) (g h : Ctx) where
  sub : Sub
  cost : Uses → Uses
  typed : Maps d sub g h
  linear : Linear cost
  globals : ∀ a i, (a,i) ∈ d.globals.zipIdx → cost (delta (g.length+i)) = delta (h.length+i)
  localUse : ∀ i b, g[i]? = some b → Spends d h (sub i) (cost (delta i))
  bound : InBudget (resources d h) (cost (ceiling (resources d g)))

variable {d : Env} {g h k l : Ctx}

theorem Wire.safe (w : Wire d g h) : Safe d g h w.cost :=
  (w.linear.add.budget_iff _ _).mpr w.bound

theorem Wire.valid (w : Wire d g h) : Assignment d w.sub g h w.cost :=
  ⟨w.typed,⟨w.linear,w.globals,w.linear.capture_of_budget w.safe⟩,w.localUse⟩

def Wire.ofAssignment {s F} (a : Assignment d s g h F) (safe : Safe d g h F) : Wire d g h :=
  ⟨s,F,a.1,a.2.1.linear,a.2.1.globals,a.2.2,(a.2.1.linear.add.budget_iff _ _).mp safe⟩

def unit (d : Env) (g : Ctx) : Wire d g g where
  sub := Expr.var
  cost := id
  typed := by
    intro i b e
    rw [idRun]
    exact .var e
  linear := Yuta.Typing.idLinear
  globals := fun _ _ _ => rfl
  localUse := fun _ _ e => .var e
  bound := budget_iff_within.mpr (Usage.self _)

def join (sig : Signature d) (a : Wire d g h) (b : Wire d h k) : Wire d g k where
  sub := run b.sub ∘ a.sub
  cost := b.cost ∘ a.cost
  typed := by
    intro i v e
    rw [← runRun]
    exact substitution sig (a.typed i v e) b.typed
  linear := b.linear.comp a.linear
  globals := by
    intro e i mem
    simp only [Function.comp_apply,a.globals e i mem,b.globals e i mem]
  localUse := fun i v e => spendSub (F := b.cost) (u := a.cost (delta i)) sig (a.localUse i v e) b.valid
  bound := b.safe _ a.bound

theorem wireEq {a b : Wire d g h} (s : a.sub = b.sub) (c : a.cost = b.cost) : a = b := by
  cases a; cases b; congr

variable (sig : Signature d) (a : Wire d g h) (b : Wire d h k)
theorem leftId : join sig (unit d g) a = a :=
  wireEq (by funext i; simp [join,unit]) rfl

theorem rightId : join sig a (unit d h) = a :=
  wireEq (by funext i; simp [join,unit,idRun]) rfl

theorem assoc (c : Wire d k l) : join sig (join sig a b) c = join sig a (join sig b c) :=
  wireEq (by funext i; simp [join,runRun]) rfl

theorem staged {ty t : Expr} (ok : (Request.mk g ty).check d t = .ok ()) :
    Yuta.Typing.Types (asSig d) k (run b.sub (run a.sub t)) (run b.sub (run a.sub ty)) ∧
    ∃ u, (Request.mk g ty).measure d t true = .ok u ∧
      Spends d k (run b.sub (run a.sub t)) (b.cost (a.cost u)) ∧
      InBudget (resources d k) (b.cost (a.cost u)) := by
  let w := join (signature (checkedEnv ok)) a b
  simp only [runRun]
  exact conservation ok w.valid w.safe

theorem beta (calls mode ty body arg) :
    step (.app (.lam calls mode ty body) arg) = some (run (plug [arg]) body) := by
  rw [runPlug]; rfl

theorem fixedGlobal (s : Sub) (name : String) (value : Expr) (diff : value ≠ .global name) :
    run s (.global name) ≠ value := by rw [runGlobal]; exact Ne.symm diff

-- Fill a local slot before or after wiring the rest of its context.
theorem fill (s : Sub) (body v : Expr) :
    run s (run (plug [v]) body) = run (plug [run s v]) (run (up s) body) := by
  rw [runPlug,runSub,runPlug]
  rfl

-- Type preservation alone allows two linear inputs to point to one.
theorem aliasTyped (d : Env) (name : String) :
    let b : Binder := ⟨lin,.fam name []⟩
    Maps d (plug [.var 0,.var 0]) [b,b] [b] := by
  intro b i v e
  match i with
  | 0 | 1 =>
    simp [b] at e
    subst v
    simpa [b,plug,run,lift,mapVars] using (Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig d) (g := [b]) (i := 0) (b := b) rfl)
  | _+2 => simp at e

#print axioms fill
#print axioms aliasTyped
#print axioms assoc
#print axioms staged
end Yuta.Decision.Wiring
