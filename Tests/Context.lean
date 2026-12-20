import research.Context
import Tests.Index

namespace Tests.Context
open Yuta Yuta.Expr Yuta.Pilot Yuta.Pilot.R4 Yuta.Pilot.R4.Context
open Yuta.Pilot.Examples Yuta.Pilot.Checker
open Tests.ConvertPi (aliasNat aliasMeet aliasForm)
open Gate (A Meet)

-- Change a retained length underneath a dependent payload.
def len : Ctx := [(live,A),(dataArg,Index.familyTy)]
def dep := Expr.app (.var 1) (.var 0)
theorem lengths : Same Index.outer len :=
  (Same.refl (.bind .nil Index.famForm Index.famOK)).bind .nat liveOK aliasNat
    (R4.sym (aliasMeet n))

theorem depType : Deriv Index.outer dep Examples.U [] := by
  have f : Deriv Index.outer (.var 1) Index.familyTy [] := .var (.there .here)
  have x : Deriv Index.outer (.var 0) n [] := .var .here
  exact Deriv.app f x (fun _ => rfl) (empty rfl)
theorem depOK : Allowed Index.outer lin dep (.type 0) :=
  ⟨.inl rfl,by intro h; contradiction,fun _ =>
    ⟨by decide,.atIndex (.param (.there .here) rfl)⟩⟩

theorem buffers : Same ((lin,dep)::Index.outer) ((lin,dep)::len) :=
  lengths.keep depType depOK
example : Valid ((lin,dep)::len) (.var 0) (rename Nat.succ dep) :=
  buffers.valid ⟨buffers.left,_,.var .here,.refl _⟩
example : Projected ((lin,dep)::len) (.var 0) (.var 0) :=
  buffers.project (.var rfl)
example : Allowed len lin dep (.type 0) := lengths.allowed depOK
example : Fact len .value dep := lengths.fact (depOK.repr rfl).2

-- Pi and Sigma may be re-formed with a changed domain even though the
-- resulting compound types are not related by the current conversion.
example : Deriv [(dataArg,Index.familyTy)] (.pi .unrestricted live A dep) Examples.U [] :=
  piChange (.refl (.bind .nil Index.famForm Index.famOK)) .nat liveOK aliasNat
    (R4.sym (aliasMeet n)) depType
example : Deriv [(dataArg,Index.familyTy)] (.sigma live lin A dep) Examples.U [] :=
  (sigmaChange (.refl (.bind .nil Index.famForm Index.famOK)) .nat liveOK aliasNat
    (R4.sym (aliasMeet n)) depType depOK).1

-- Change both a live and an erased linear binder, keeping the same
-- source pair, its two demands and the one-field residual program.
open Tests.ConvertSigma (fields make makeOut packed handle)
def changed : Ctx := [(ghost,A),(lin,A)]
theorem aliases : Same fields changed :=
  ((Same.refl .nil).bind .nat linOK aliasNat (R4.sym (aliasMeet n))).bind
    .nat (Tests.ConvertSigma.hiddenOK) aliasNat (R4.sym (aliasMeet n))
example : Deriv changed packed handle [1,0] := aliases.deriv make
example : Projected changed packed (Conversion.oneField (.var 0)) := aliases.project makeOut
example : Inst changed fields var var one :=
  aliases.instantiation (Same.refl aliases.left) (Same.refl aliases.left).inst

-- R4.6: even with identical contracts and two admissible payloads, the
-- payload itself cannot be retagged through a neutral family.
def computed := Expr.app (.var 1) (.app ident (.var 0))
theorem computedType : Deriv Index.outer computed Examples.U [] := by
  have f : Deriv Index.outer (.var 1) Index.familyTy [] := .var (.there .here)
  have x : Deriv Index.outer (.var 0) n [] := .var .here
  have idTy : Deriv Index.outer ident many [] :=
    .lam .nat liveOK .nat (.var .here) (fun _ => rfl)
  exact Deriv.app f (Deriv.app idTy x (fun _ => rfl) (empty rfl)) (fun _ => rfl) (empty rfl)
theorem computedOK : Allowed Index.outer lin computed (.type 0) :=
  ⟨.inl rfl,by intro h; contradiction,fun _ =>
    ⟨by decide,.atIndex (.param (.there .here) rfl)⟩⟩
example : WF ((lin,computed)::Index.outer) := .bind Index.outerWF computedType computedOK
example : ¬ Deriv ((lin,computed)::Index.outer) (.var 0) (rename Nat.succ dep) [0] := by
  intro v
  exact Tests.Expressiveness.stuckFamily 1 (.var 0) (.app ident (.var 0))
    (by intro h; cases h) (necessary v)

-- Context conversion is a theorem about derivations. Synthesis may still
-- choose different result annotations underneath a lambda.
def body (wrap : Bool) : Code :=
  let target := if wrap then Tests.Elaborate.aliasOf Tests.Candidate.fn else Tests.Candidate.fn
  .app (.lam .unrestricted lin target (.var 0)) (.lam .unrestricted live .nat (.var 1))
def checkBody {g : Ctx} (wf : WF g) (wrap : Bool) (fuel := 32) :=
  Check.infer fuel g wf (body wrap)
#guard (checkBody lengths.left true).isOk
#guard (checkBody lengths.right false).isOk
#guard (match checkBody lengths.right true with
  | .error .conversionRequired => true
  | _ => false)

-- Extract a successful open derivation and residual program, then
-- transport both to the context where the search above failed.
def succeeds {g : Ctx} (wf : WF g) (c : Code) :
    Except Error (Cert (∃ t d u, Deriv g (raw c) t d ∧ Projected g (raw c) u)) := do
  let q ← Check.infer 32 g wf c
  let some o := q.output | throw .phase
  return ⟨by exact ⟨_,_,_,q.sound,o.property⟩⟩

theorem missed : ∃ t d u, Deriv len (raw (body true)) t d ∧ Projected len (raw (body true)) u := by
  have ok : (succeeds lengths.left (body true)).isOk = true := rfl
  cases h : succeeds lengths.left (body true) with
  | error => rw [h] at ok; contradiction
  | ok cert =>
    obtain ⟨_,_,_,v,out⟩ := cert.down
    exact ⟨_,_,_,lengths.deriv v,lengths.project out⟩

def callback := Code.lam .unrestricted live .nat (.var 1)
def callbackTy := Expr.pi .unrestricted live n A
def target := raw (Tests.Elaborate.aliasOf Tests.Candidate.fn)
#guard (match Check.infer 32 len lengths.right callback with
  | .ok q => q.ty == callbackTy
  | _ => false)
#guard !(Check.fit 32 (raw callback) callbackTy target).isOk
#guard (fitExposed 32 (raw callback) callbackTy target).isOk
#guard !(fitExposed 0 (raw callback) callbackTy target).isOk
#guard !(fitExposed 32 (.var 0) callbackTy target).isOk
#guard !(fitExposed 32 (raw callback) (.pi .linear live n A) target).isOk
#guard !(fitExposed 32 (raw callback) (.pi .unrestricted lin n A) target).isOk
#guard !(fitExposed 32 (raw callback) (.pi .unrestricted idx n A) target).isOk

-- Different binding metadata can affect independent observations.
example : budget [(lin,n)] ≠ budget [(live,n)] := by decide
example : Conversion.position [(lin,n)] 0 ≠ Conversion.position [(ghost,n)] 0 := by decide
example : ¬ Same [(dataArg,Examples.U)] [(idx,Examples.U)] := by
  intro p
  have bad := p.rel.lookup 0
  contradiction

end Tests.Context
