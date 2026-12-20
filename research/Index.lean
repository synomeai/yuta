import Candidate.ConvertCheck
import research.Pi

/-! R4.6. Probe one typed Nat index. No new rule of R4.Deriv. -/
namespace Yuta.Pilot.Index
open Expr Examples R4 Checker
open Gate (Meet Spine stable piRigid)
open Simulation (EvalStep Runs Steps)

def familyTy := Expr.pi .unrestricted idx n Examples.U

-- No linear demand on either side. This is a fragment of the pure calculus.
structure EqualIndex (g : Ctx) (x y : Expr) : Prop where
  left : Deriv g x n []
  right : Deriv g y n []
  meet : Meet x y

section
variable {g h : Ctx} {x y : Expr} {σ : Sub} {m : Nat → Bag}

theorem EqualIndex.sub (p : EqualIndex g x y) (s : Images g h σ m) :
    EqualIndex h (subst σ x) (subst σ y) :=
  ⟨p.left.sub s, p.right.sub s, stable p.meet σ⟩

theorem runsOfSpine (s : Spine x y) : Runs x y := by
  have step {a b} (w : Head a b) : EvalStep a b := by
    induction w with
    | beta => exact .beta
    | left _ ih => exact .fn ih
  induction s with
  | refl => exact .done
  | step w _ ih => exact .more (step w) ih

-- Both projected indices can reach one common projection, when both exist.
theorem EqualIndex.outputs (p : EqualIndex g x y) (l : Projected g x u)
    (r : Projected g y v) : ∃ w, Steps u w ∧ Steps v w := by
  obtain ⟨_,sx,sy⟩ := p.meet
  obtain ⟨_,a,ha,pa⟩ := forward (runsOfSpine sx) p.left l
  obtain ⟨_,b,hb,pb⟩ := forward (runsOfSpine sy) p.right r
  cases R4.unique pa pb
  exact ⟨_,ha,hb⟩

def checkNat (fuel : Nat) (wf : WF g) (a : Code) :
    Except Error (Cert (Deriv g (raw a) n [])) := do
  let t ← Check.infer fuel g wf a
  if h : t.ty = n ∧ t.uses = [] then
    return ⟨by rw [← h.1, ← h.2]; exact t.sound⟩
  else throw .mismatch

def compare (fuel : Nat) (wf : WF g) (a b : Code) :
    Except Error (Cert (EqualIndex g (raw a) (raw b))) := do
  let l ← checkNat fuel wf a
  let r ← checkNat fuel wf b
  let w ← Check.compareTypes fuel (raw a) (raw b)
  return ⟨l.down,r.down,w.down⟩

end

-- The narrow rule matches an identical opaque head. Never unify providers.
inductive Local : Ctx → Expr → Expr → Prop where
  | base : Meet a b → Local g a b
  | arg : Deriv g (.var i) familyTy [] → EqualIndex g x y →
      Local g (.app (.var i) x) (.app (.var i) y)

-- A restricted substitution class: family parameters stay variables.
-- This says nothing about arbitrary specialization by a lambda.
theorem Local.subOpaque {g h : Ctx} {a b : Expr} {σ : Sub} {m : Nat → Bag}
    (q : Local g a b) (s : Images g h σ m)
    (opaqueHeads : ∀ i, Deriv g (.var i) familyTy [] → ∃ j, σ i = .var j) :
    Local h (subst σ a) (subst σ b) := by
  cases q with
  | base eq => exact .base (stable eq σ)
  | @arg _ i x y v eq =>
    obtain ⟨j,hj⟩ := opaqueHeads i v
    have u : Deriv h (σ i) familyTy [] := v.sub s
    rw [hj] at u
    simp only [subst,hj]
    exact .arg u (eq.sub s)

def probe {g : Ctx} (fuel : Nat) (wf : WF g) (a b : Code) :
    Except Error (Cert (Local g (raw a) (raw b))) := do
  match ha : a, hb : b with
  | .app (.var i) x, .app (.var j) y =>
    if h : i = j then
      let t ← Check.infer fuel g wf (.var i)
      if ok : t.ty = familyTy ∧ t.uses = [] then
        let p ← compare fuel wf x y
        have v : Deriv g (.var i) familyTy [] := by
          rw [← ok.1, ← ok.2]; exact t.sound
        return ⟨by rw [ha,hb]; subst j; exact .arg v p.down⟩
      else throw .mismatch
    else throw .mismatch
  | _,_ => throw .mismatch

-- G : Nat → Type, n : Nat, F : Nat → Type (newest first).
def outer : Ctx := [(live,n),(dataArg,familyTy)]
def inner : Ctx := (dataArg,familyTy)::outer
theorem idxOK : Allowed g idx n (.type 0) :=
  ⟨.inl rfl,fun _ => .nat,by intro h; contradiction⟩
theorem famForm : Deriv g familyTy (.sort (.type 1)) [] :=
  .pi .nat idxOK .sort
theorem famOK : Allowed g dataArg familyTy (.type 1) :=
  ⟨.inr ⟨rfl,.fn .type⟩,fun _ => .fn,by intro h; contradiction⟩
theorem outerWF : WF outer := .bind (.bind .nil famForm famOK) .nat liveOK
theorem innerWF : WF inner := .bind outerWF famForm famOK

-- Instantiate G with λ k. Π (x : F k). Nat.
def make : Expr := .lam idx n (.pi .unrestricted lin (.app (.var 2) (.var 0)) n)
def field : Expr := .app (.var 2) (.var 0)
theorem fieldTy : Deriv ((idx,n)::outer) field Examples.U [] := by
  have fd : Deriv ((idx,n)::outer) (.var 2) familyTy [] :=
    .var (.there (.there .here))
  have kd : Deriv ((idx,n)::outer) (.var 0) n [] := .var .here
  exact Deriv.app fd kd (fun _ => rfl) (empty rfl)

theorem fieldOK : Allowed ((idx,n)::outer) lin field (.type 0) :=
  ⟨.inl rfl,by intro h; contradiction,fun _ =>
    ⟨by decide,.atIndex (.param (.there (.there .here)) rfl)⟩⟩

theorem makeTy : Deriv outer make familyTy [] := by
  exact .lam .nat idxOK .sort
    (.pi fieldTy fieldOK .nat) (fun _ => rfl)

theorem provide : Images inner outer (single make) (replace []) := by
  refine R4.plug makeTy (fun _ => rfl) ?_
  intro c ask
  cases c with
  | value => exact .family (.result .nat)
  | share => contradiction

def left := Expr.app (.var 0) (.app ident (.var 1))
def right := Expr.app (.var 0) (.var 1)
theorem before : Local inner left right := by
  have d : Deriv inner (.var 1) n [] := .var (.there .here)
  have i : Deriv inner ident many [] := .lam .nat liveOK .nat (.var .here) (fun _ => rfl)
  exact .arg (.var .here) ⟨Deriv.app i d (fun _ => rfl) (empty rfl),d,
    ⟨_,.step .beta .refl,.refl⟩⟩

def arrow (x : Expr) := Expr.pi .unrestricted lin (.app (.var 1) x) n
theorem betaL : Head (subst (single make) left) (arrow (.app ident (.var 0))) := .beta
theorem betaR : Head (subst (single make) right) (arrow (.var 0)) := .beta

theorem after : ¬ Local outer (subst (single make) left) (subst (single make) right) := by
  intro h
  cases h with
  | base p =>
    have q := R4.trans (R4.sym (show Meet _ _ from ⟨_,.step betaL .refl,.refl⟩))
      (R4.trans p ⟨_,.step betaR .refl,.refl⟩)
    have bad := (piRigid q).2.2.1
    contradiction

-- No transitive extension with typed substitution and head computation
-- can keep Pi domains syntactically rigid, even on these well-typed types.
structure Extension (rel : Ctx → Expr → Expr → Prop) : Prop where
  includeLocal : ∀ {g a b}, WF g → Deriv g a Examples.U [] → Deriv g b Examples.U [] →
    Local g a b → rel g a b
  sub : ∀ {g h a b σ m}, WF h → Images g h σ m → rel g a b →
    rel h (subst σ a) (subst σ b)
  compose : ∀ {g a b c}, rel g a b → rel g b c → rel g a c

variable {rel : Ctx → Expr → Expr → Prop}
theorem forced (e : Extension rel) {f a b : Expr}
    (s : Images inner outer (single f) (replace []))
    (lstep : Head (subst (single f) left) a) (rstep : Head (subst (single f) right) b) :
    rel outer a b := by
  have d : Deriv inner (.var 1) n [] := .var (.there .here)
  have i : Deriv inner ident many [] := .lam .nat liveOK .nat (.var .here) (fun _ => rfl)
  have v : Deriv inner (.var 0) familyTy [] := .var .here
  have l : Deriv inner left Examples.U [] :=
    Deriv.app v (Deriv.app i d (fun _ => rfl) (empty rfl)) (fun _ => rfl) (empty rfl)
  have r : Deriv inner right Examples.U [] := Deriv.app v d (fun _ => rfl) (empty rfl)
  have middle := e.sub outerWF s (e.includeLocal innerWF l r before)
  have p := l.sub s
  have q := r.sub s
  exact e.compose (e.includeLocal outerWF (R4.head lstep p) p (.base ⟨_,.refl,.step lstep .refl⟩))
    (e.compose middle (e.includeLocal outerWF q (R4.head rstep q) (.base ⟨_,.step rstep .refl,.refl⟩)))

theorem forcedDomain (e : Extension rel) :
    rel outer (arrow (.app ident (.var 0))) (arrow (.var 0)) :=
  forced e provide betaL betaR

def makePair : Expr := .lam idx n (.sigma lin live field n)
def pairType (x : Expr) := Expr.sigma lin live (.app (.var 1) x) n
theorem providePair : Images inner outer (single makePair) (replace []) := by
  have t : Deriv outer makePair familyTy [] :=
    .lam .nat idxOK .sort (.sigma fieldTy fieldOK .nat liveOK) (fun _ => rfl)
  have supply : Supply outer dataArg makePair := by
    intro c ask
    cases c with
    | value => exact .family .sigmaV
    | share => contradiction
  intro i b a slot
  exact R4.plug t (fun _ => rfl) supply slot

theorem forcedField (e : Extension rel) :
    rel outer (pairType (.app ident (.var 0))) (pairType (.var 0)) :=
  forced e providePair .beta .beta

-- For a retained length, require projection of the original and chosen
-- representative. A missing projection may never be repaired by reduction.
structure LiveIndex (g : Ctx) (x y : Expr) : Prop extends EqualIndex g x y where
  visible : ∃ u v w, Projected g x u ∧ Projected g y v ∧ Steps u w ∧ Steps v w

def liveNat {g : Ctx} (fuel : Nat) (wf : WF g) (a : Code) :
    Except Error (Cert (Deriv g (raw a) n [] ∧ ∃ u, Projected g (raw a) u)) := do
  let t ← Check.infer fuel g wf a
  if h : t.ty = n ∧ t.uses = [] then
    let some u := t.output | throw .phase
    return ⟨by exact ⟨by rw [← h.1, ← h.2]; exact t.sound, _,u.property⟩⟩
  else throw .mismatch

def choose {g : Ctx} (fuel : Nat) (wf : WF g) (a b : Code) :
    Except Error (Cert (LiveIndex g (raw a) (raw b))) := do
  let l ← liveNat fuel wf a
  let r ← liveNat fuel wf b
  let w ← Check.compareTypes fuel (raw a) (raw b)
  return ⟨by
    obtain ⟨p,u,pu⟩ := l.down
    obtain ⟨q,v,pv⟩ := r.down
    have eq : EqualIndex g (raw a) (raw b) := ⟨p,q,w.down⟩
    obtain ⟨z,hu,hv⟩ := eq.outputs pu pv
    exact ⟨eq,u,v,z,pu,pv,hu,hv⟩⟩

end Yuta.Pilot.Index
