import Candidate.Projection
import Candidate.Regularity
import Candidate.Evidence

namespace Yuta.Pilot.Checker
open Expr Conversion

/-- Unpack states its result type in the outer context. -/
inductive Code where
  | sort (u : Universe)
  | nat
  | var (i : Nat)
  | pi (k : Usage) (b : Binder) (a t : Code)
  | lam (k : Usage) (b : Binder) (a e : Code)
  | app (f x : Code)
  | sigma (first second : Binder) (domain family : Code)
  | pair (annotation x y : Code)
  | unpack (pkg result body : Code)
  deriving Repr

def raw : Code → Expr
  | .sort u => .sort u
  | .nat => .const "Nat"
  | .var i => .var i
  | .pi k b a t => .pi k b (raw a) (raw t)
  | .lam _ b a e => .lam b (raw a) (raw e)
  | .app f x => .app (raw f) (raw x)
  | .sigma b s a t => .sigma b s (raw a) (raw t)
  | .pair ann x y => .pair (raw ann) (raw x) (raw y)
  | .unpack v _ body => .unpack (raw v) (raw body)

structure Checked (g : Ctx) (e : Expr) where
  ty : Expr
  uses : Bag
  sound : Has g e ty uses
  output : Output g e
  -- Reuse the reconstructed subtree. The equality prevents a cached
  -- expression from diverging from the term in the typing derivation.
  term : {v : Expr // v = e}

variable {g : Ctx} {e a f x : Expr}

def asSort (r : Checked g e) : Result {u // Has g e (.sort u) []} := do
  let .sort u := r.ty | throw .expectedSort
  if h : r.ty = .sort u ∧ r.uses = [] then
    return ⟨u,by rw [← h.1,← h.2]; exact r.sound⟩
  else throw .usage

instance (k : Usage) (d : Bag) : Decidable (safe k d) := by
  unfold safe
  infer_instance

def transfer (fuel : Nat) (b : Binder) (a : Expr) (v : Checked g x) :
    Except Error (Cert (Has g x a v.uses ∧ safe b.usage v.uses ∧ Supply g b x)) := do
  if eq : v.ty = a then
    if h : safe b.usage v.uses then
      let cap ← supply fuel g b v.term.val
      return ⟨eq ▸ v.sound,h,by simpa only [v.term.property] using cap.down⟩
    else throw .capture
  else throw .mismatch

def invoke (fuel : Nat) (fn : Checked g f) (arg : Checked g x) :
    Result (Checked g (.app f x)) := do
  match h : fn.ty with
  | .pi k b a t =>
    let checked ← transfer fuel b a arg
    have hf : Has g f (.pi k b a t) fn.uses := h ▸ fn.sound
    have hx := checked.down.1
    return ⟨instantiate t arg.term.val,fn.uses ++ arg.uses,
      by rw [arg.term.property]; exact Has.app hf hx checked.down.2.1 checked.down.2.2,
      applyOut b arg.uses hf hx fn.output arg.output,
      ⟨.app fn.term.val arg.term.val,by rw [fn.term.property,arg.term.property]⟩⟩
  | _ => throw .expectedPi

def close (wf : Well g) (k : Usage) (b : Binder) (form : Has g a (.sort u) [])
    (ok : Allowed g b a u) (body : Checked ((b,a)::g) e) :
    Result (Checked g (.lam b a e)) := do
  let d := (body.uses.filter (· != 0)).map Nat.pred
  if count : body.uses.Perm (inside b d) then
    if cap : safe k d then
      return ⟨.pi k b a body.ty,d,by
        obtain ⟨_,ret⟩ := regular body.sound (.bind wf form ok)
        exact .lam form ok ret (body.sound.perm count) cap,lambdaOut body.output,
        ⟨.lam b a body.term.val,by rw [body.term.property]⟩⟩
    else throw .capture
  else throw .usage

def buildPair (fuel : Nat) (ann : Expr) (form : Has g ann (.sort u) [])
    (l : Checked g x) (r : Checked g y) : Result (Checked g (.pair ann x y)) := by
  cases ann
  case sigma b s a t => exact do
    let i ← transfer fuel b a l
    let j ← transfer fuel s (instantiate t x) r
    return ⟨_,l.uses ++ r.uses,
      .pair form i.down.1 i.down.2.1 i.down.2.2 j.down.1 j.down.2.1 j.down.2.2,
      pairOut b s a t l.uses r.uses i.down.1 j.down.1 l.output r.output,
      ⟨.pair (.sigma b s a t) l.term.val r.term.val,by rw [l.term.property,r.term.property]⟩⟩
  all_goals exact .error .expectedSigma

def finishSplit {b s : Binder} {a t body : Expr} (pkg : Checked g x)
    (src : Has g x (.sigma b s a t) pkg.uses) (ret : Has g z (.sort u) [])
    (v : Checked ((s,t)::(b,a)::g) body) : Result (Checked g (.unpack x body)) := do
    if eq : v.ty = liftTwo z then
      let d := (v.uses.filter (· >= 2)).map (· - 2)
      if valid : v.uses.Perm (inside s (inside b d)) then
        have out : Has ((s,t)::(b,a)::g) body (liftTwo z) v.uses := eq ▸ v.sound
        return ⟨z,pkg.uses ++ d,.unpack src ret (out.perm valid),
          unpackOut src pkg.output v.output,
          ⟨.unpack pkg.term.val v.term.val,by rw [pkg.term.property,v.term.property]⟩⟩
      else throw .usage
    else throw .mismatch

def splitPair (wf : Well g) (pkg : Checked g x) (ret : Has g z (.sort u) [])
    (body : Code) (visit : (ctx : Ctx) → Well ctx → Result (Checked ctx (raw body))) :
    Result (Checked g (.unpack x (raw body))) := do
  match h : pkg.ty with
  | .sigma b s a t =>
    have src : Has g x (.sigma b s a t) pkg.uses := h ▸ pkg.sound
    let v ← visit _ (extendSigma wf src)
    finishSplit pkg src ret v
  | _ => throw .expectedSigma

-- The input tree bounds recursion. Fuel limits only the search for facts.
def infer (fuel : Nat) (g : Ctx) (wf : Well g) : (e : Code) → Result (Checked g (raw e))
  | .sort u => .ok ⟨.sort (next u),[],.sort,none,⟨.sort u,rfl⟩⟩
  | .nat => .ok ⟨.sort (.type 0),[],.nat,none,⟨.const "Nat",rfl⟩⟩
  | .var i => do
    let p ← entry g i
    return ⟨p.val.2,charge p.val.1 i,.var p.property,variableOut g i,⟨.var i,rfl⟩⟩
  | .pi _k b a t => do
    let u ← asSort (← infer fuel g wf a)
    let ok ← allowed fuel g b (raw a) u.val
    let cod ← infer fuel ((b,raw a)::g) (.bind wf u.property ok.down) t
    let v ← asSort cod
    return ⟨.sort (product u.val v.val),[],.pi u.property ok.down v.property,none,
      ⟨.pi _k b (raw a) cod.term.val,by rw [cod.term.property]; rfl⟩⟩
  | .lam k b a e => do
    let u ← asSort (← infer fuel g wf a)
    let ok ← allowed fuel g b (raw a) u.val
    let body ← infer fuel ((b,raw a)::g) (.bind wf u.property ok.down) e
    close wf k b u.property ok.down body
  | .app f x => do
    let fn ← infer fuel g wf f
    let arg ← infer fuel g wf x
    invoke fuel fn arg

  | .sigma b s a t => do
    let u ← asSort (← infer fuel g wf a)
    let l ← allowed fuel g b (raw a) u.val
    let cod ← infer fuel ((b,raw a)::g) (.bind wf u.property l.down) t
    let v ← asSort cod
    let r ← allowed fuel ((b,raw a)::g) s (raw t) v.val
    return ⟨.sort (sumSort u.val v.val),[],.sigma u.property l.down v.property r.down,none,
      ⟨.sigma b s (raw a) cod.term.val,by rw [cod.term.property]; rfl⟩⟩
  | .pair ann x y => do
    let u ← asSort (← infer fuel g wf ann)
    let l ← infer fuel g wf x
    let r ← infer fuel g wf y
    buildPair fuel (raw ann) u.property l r
  | .unpack v z body => do
    let src ← infer fuel g wf v
    let u ← asSort (← infer fuel g wf z)
    splitPair wf src u.property body (fun ctx w => infer fuel ctx w body)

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
