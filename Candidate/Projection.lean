import Candidate.Rules

namespace Yuta.Pilot.Conversion
open Expr

-- Project from the original expression. Use only in conjunction with Has.
def position : Ctx → Nat → Option Nat
  | [], _ => none
  | (b,_)::_, 0 => if b.phase == .exist then some 0 else none
  | (b,_)::g, i+1 => (position g i).map (fun j => if b.phase == .exist then j+1 else j)

def Hidden (g : Ctx) (d : Bag) :=
  ∀ i ∈ d, ∃ b a, g[i]? = some (b,a) ∧ b.phase = .erase

inductive Emit : Ctx → Expr → Expr → Prop where
  | var : position g i = some j → Emit g (.var i) (.var j)
  | lam {b : Binder} : b.phase = .exist → Emit ((b,a)::g) e t →
      Emit g (.lam b a e) (.lam ⟨.exist,.unrestricted,{}⟩ (.const "Nat") t)
  | ghost {b : Binder} : b.phase = .erase → Emit ((b,a)::g) e t → Emit g (.lam b a e) t
  | app : Has g f (.pi k b a t) d → b.phase = .exist →
      Emit g f u → Emit g x v → Emit g (.app f x) (.app u v)
  | skip : Has g f (.pi k b a t) d → b.phase = .erase → Has g x a r → Hidden g r →
      Emit g f u → Emit g (.app f x) u

abbrev Output (g : Ctx) (e : Expr) := Option {r // Emit g e r}

variable {g : Ctx} {e t a x f : Expr} {b : Binder} {d r : Bag}

def variableOut (g : Ctx) (i : Nat) : Output g (.var i) :=
  match h : position g i with
  | some j => some ⟨.var j,.var h⟩
  | none => none

def lambdaOut (v : Output ((b,a)::g) e) : Output g (.lam b a e) := do
  let p ← v
  match h : b.phase with
  | .exist => return ⟨_,.lam h p.property⟩
  | .erase => return ⟨_,.ghost h p.property⟩

def hidden (g : Ctx) : (d : Bag) → Option (PLift (Hidden g d))
  | [] => some ⟨by intro i h; cases h⟩
  | i::ds => do
    match h : g[i]? with
    | none => none
    | some (b,a) =>
      if w : b.phase = .erase then
        let tail ← hidden g ds
        return ⟨by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | m
          · exact ⟨_,_,h,w⟩
          · exact tail.down j m⟩
      else none

def applyOut (b : Binder) (r : Bag) (fn : Has g f (.pi k b a t) d)
    (arg : Has g x a r) (u : Output g f) (v : Output g x) : Output g (.app f x) := do
  let p ← u
  match h : b.phase with
  | .exist =>
    let q ← v
    return ⟨_,.app fn h p.property q.property⟩
  | .erase =>
    let w ← hidden g r
    return ⟨_,.skip fn h arg w.down p.property⟩

end Yuta.Pilot.Conversion
