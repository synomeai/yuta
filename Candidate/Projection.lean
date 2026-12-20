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

-- A pair takes a continuation, passing just the retained fields in order.
def wrap (e : Expr) := lam ⟨.exist,.unrestricted,{}⟩ (.const "Nat") e
def zeroFields := wrap (.var 0)
def oneField (x : Expr) := wrap (.app (.var 0) (rename Nat.succ x))
def twoFields (x y : Expr) :=
  wrap (.app (.app (.var 0) (rename Nat.succ x)) (rename Nat.succ y))

-- One head step passes exactly the retained fields to the consumer.
theorem passZero (k : Expr) : Head (.app zeroFields k) k := .beta
theorem passOne (k x : Expr) : Head (.app (oneField x) k) (.app k x) := by
  have h := Head.beta (b := ⟨.exist,.unrestricted,{}⟩) (a := .const "Nat") (x := k)
    (e := .app (.var 0) (rename Nat.succ x))
  change Head _ (.app k (instantiate (rename Nat.succ x) k)) at h
  rw [instantiate_shift] at h
  exact h
theorem passBoth (k x y : Expr) :
    Head (.app (twoFields x y) k) (.app (.app k x) y) := by
  have h := Head.beta (b := ⟨.exist,.unrestricted,{}⟩) (a := .const "Nat") (x := k)
    (e := .app (.app (.var 0) (rename Nat.succ x)) (rename Nat.succ y))
  change Head _ (.app (.app k (instantiate (rename Nat.succ x) k))
    (instantiate (rename Nat.succ y) k)) at h
  rw [instantiate_shift,instantiate_shift] at h
  exact h

inductive Emit : Ctx → Expr → Expr → Prop where
  | var : position g i = some j → Emit g (.var i) (.var j)
  | lam {b : Binder} : b.phase = .exist → Emit ((b,a)::g) e t →
      Emit g (.lam b a e) (.lam ⟨.exist,.unrestricted,{}⟩ (.const "Nat") t)
  | ghost {b : Binder} : b.phase = .erase → Emit ((b,a)::g) e t → Emit g (.lam b a e) t
  | app : Has g f (.pi k b a t) d → b.phase = .exist →
      Emit g f u → Emit g x v → Emit g (.app f x) (.app u v)
  | skip : Has g f (.pi k b a t) d → b.phase = .erase → Has g x a r → Hidden g r →
      Emit g f u → Emit g (.app f x) u

  | both {b s : Binder} : b.phase = .exist → s.phase = .exist →
      Emit g x u → Emit g y v → Emit g (.pair (.sigma b s a t) x y) (twoFields u v)
  | first {b s : Binder} : b.phase = .exist → s.phase = .erase →
      Emit g x u → Has g y (instantiate t x) r → Hidden g r →
      Emit g (.pair (.sigma b s a t) x y) (oneField u)
  | second {b s : Binder} : b.phase = .erase → s.phase = .exist →
      Has g x a d → Hidden g d → Emit g y v →
      Emit g (.pair (.sigma b s a t) x y) (oneField v)
  | neither {b s : Binder} : b.phase = .erase → s.phase = .erase →
      Has g x a d → Hidden g d → Has g y (instantiate t x) r → Hidden g r →
      Emit g (.pair (.sigma b s a t) x y) zeroFields
  | unpack : Has g x (.sigma b s a t) d → Emit g x u →
      Emit g (.lam b a (.lam s t e)) v → Emit g (.unpack x e) (.app u v)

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

def pairOut (b s : Binder) (a t : Expr) (d r : Bag)
    (l : Has g x a d) (h : Has g y (instantiate t x) r)
    (u : Output g x) (v : Output g y) : Output g (.pair (.sigma b s a t) x y) := do
  match hb : b.phase, hs : s.phase with
  | .exist, .exist =>
    let i ← u
    let j ← v
    return ⟨_,.both hb hs i.property j.property⟩
  | .exist, .erase =>
    let i ← u
    let j ← hidden g r
    return ⟨_,.first hb hs i.property h j.down⟩
  | .erase, .exist =>
    let i ← hidden g d
    let j ← v
    return ⟨_,.second hb hs l i.down j.property⟩
  | .erase, .erase =>
    let i ← hidden g d
    let j ← hidden g r
    return ⟨_,.neither hb hs l i.down h j.down⟩

def unpackOut (p : Has g x (.sigma b s a t) d) (u : Output g x)
    (v : Output ((s,t)::(b,a)::g) e) : Output g (.unpack x e) := do
  let i ← u
  let j ← lambdaOut (lambdaOut v)
  return ⟨_,.unpack p i.property j.property⟩

end Yuta.Pilot.Conversion
