import Candidate.Projection
import Candidate.Regularity
import Candidate.Evidence

namespace Yuta.Pilot.Checker
open Expr Conversion

/-- Core input for the Pi fragment. Only the lambda contract is new. -/
inductive Code where
  | sort (u : Universe)
  | nat
  | var (i : Nat)
  | pi (k : Usage) (b : Binder) (a t : Code)
  | lam (k : Usage) (b : Binder) (a e : Code)
  | app (f x : Code)
  deriving Repr

def raw : Code → Expr
  | .sort u => .sort u
  | .nat => .const "Nat"
  | .var i => .var i
  | .pi k b a t => .pi k b (raw a) (raw t)
  | .lam _ b a e => .lam b (raw a) (raw e)
  | .app f x => .app (raw f) (raw x)

structure Checked (g : Ctx) (e : Expr) where
  ty : Expr
  uses : Bag
  sound : Has g e ty uses
  output : Output g e

variable {g : Ctx} {e a f x : Expr}

def asSort (r : Checked g e) : Result {u // Has g e (.sort u) []} := do
  let .sort u := r.ty | throw .expectedSort
  if h : r.ty = .sort u ∧ r.uses = [] then
    return ⟨u,by rw [← h.1,← h.2]; exact r.sound⟩
  else throw .usage

instance (k : Usage) (d : Bag) : Decidable (safe k d) := by
  unfold safe
  infer_instance

def invoke (fuel : Nat) (fn : Checked g f) (arg : Checked g x) :
    Result (Checked g (.app f x)) := do
  match h : fn.ty with
  | .pi k b a t =>
    if eq : arg.ty = a then
      if s : safe b.usage arg.uses then
        let sup ← supply fuel g b x
        have hf : Has g f (.pi k b a t) fn.uses := h ▸ fn.sound
        have hx : Has g x a arg.uses := eq ▸ arg.sound
        return ⟨instantiate t x,fn.uses ++ arg.uses,Has.app hf hx s sup.down,
          applyOut b arg.uses hf hx fn.output arg.output⟩
      else throw .capture
    else throw .mismatch
  | _ => throw .expectedPi

def close (wf : Well g) (k : Usage) (b : Binder) (form : Has g a (.sort u) [])
    (ok : Allowed g b a u) (body : Checked ((b,a)::g) e) :
    Result (Checked g (.lam b a e)) := do
  let d := (body.uses.filter (· != 0)).map Nat.pred
  if count : body.uses.Perm (inside b d) then
    if cap : safe k d then
      return ⟨.pi k b a body.ty,d,by
        obtain ⟨_,ret⟩ := regular body.sound (.bind wf form ok)
        exact .lam form ok ret (body.sound.perm count) cap,lambdaOut body.output⟩
    else throw .capture
  else throw .usage

-- The input tree bounds recursion. Fuel limits only the search for facts.
def infer (fuel : Nat) (g : Ctx) (wf : Well g) : (e : Code) → Result (Checked g (raw e))
  | .sort u => .ok ⟨.sort (next u),[],.sort,none⟩
  | .nat => .ok ⟨.sort (.type 0),[],.nat,none⟩
  | .var i => do
    let p ← entry g i
    return ⟨p.val.2,charge p.val.1 i,.var p.property,variableOut g i⟩
  | .pi _k b a t => do
    let u ← asSort (← infer fuel g wf a)
    let ok ← allowed fuel g b (raw a) u.val
    let v ← asSort (← infer fuel ((b,raw a)::g) (.bind wf u.property ok.down) t)
    return ⟨.sort (product u.val v.val),[],.pi u.property ok.down v.property,none⟩
  | .lam k b a e => do
    let u ← asSort (← infer fuel g wf a)
    let ok ← allowed fuel g b (raw a) u.val
    let body ← infer fuel ((b,raw a)::g) (.bind wf u.property ok.down) e
    close wf k b u.property ok.down body
  | .app f x => do
    let fn ← infer fuel g wf f
    let arg ← infer fuel g wf x
    invoke fuel fn arg

def check (fuel : Nat) (e : Code) : Result Expr :=
  match infer fuel [] .nil e with
  | .error err => .error err
  | .ok r => if r.uses = [] then .ok r.ty else .error .usage

theorem check_sound (h : check fuel code = .ok a) : Accept [] (raw code) a := by
  unfold check at h
  split at h
  · contradiction
  · rename_i r _
    split at h
    · rename_i z
      cases h
      exact ⟨.nil,r.uses,r.sound,List.Perm.of_eq z⟩
    · contradiction

-- Logical acceptance is independent of the availability of a projection.
-- A projection alone is not a statement about evaluation or a runtime ABI.
def project (fuel : Nat) (e : Code) : Result (Expr × Option Expr) :=
  match infer fuel [] .nil e with
  | .error err => .error err
  | .ok r => if r.uses = [] then .ok (r.ty,r.output.map Subtype.val) else .error .usage

theorem project_sound (h : project fuel code = .ok (a,some x)) :
    Accept [] (raw code) a ∧ Emit [] (raw code) x := by
  unfold project at h
  split at h
  · contradiction
  · rename_i r _
    split at h
    · rename_i z
      cases w : r.output with
      | none => simp [w] at h
      | some v =>
        simp [w] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨⟨.nil,r.uses,r.sound,List.Perm.of_eq z⟩,v.property⟩
    · contradiction

end Yuta.Pilot.Checker
