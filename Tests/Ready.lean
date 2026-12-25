import YutaRun.Ready

namespace Tests.Ready
open YutaCore YutaUsage YutaRun YutaRun.Meaning YutaRun.Binding YutaRun.Readiness ModuleBoundary

def lin := Mode.pass .linear
def one : Ctx 1 := .bind .nil lin (.univ 1)
def client : Plan 1 := .var 0

-- A genuinely checked, closed provider and an accepted consuming client.
-- The universe is logical data without a runtime projection.
example : Accepted .nil (.univ 0) (.univ 1) .missing :=
  YutaCheck.sound (fuel := 32) (by rfl)
example : Accepted one (.var 0) (.univ 1) client :=
  YutaCheck.sound (fuel := 32) (by rfl)

def noProjection : Bool := Id.run do
  let .ok ctx := YutaCheck.context 32 one | return false
  let dst : Interface := ⟨1,one,ctx.down.1,ctx.down.2⟩
  let .ok f := ModuleBoundary.certify 32 empty dst (fun _ => .univ 0) | return false
  return (emit (f.plan 0)).isNone
#guard noProjection

example (g : List Value) : ¬ Ready g [] client (fun _ => (.missing : Plan 0)) := by
  intro h
  obtain ⟨_,_,e,_⟩ := h 0 rfl
  contradiction

-- Both slots are live and carry the right kind of value, but the destination
-- is not the result of this identity substitution.
def x := Value.atom .left 1
def y := Value.atom .left 2
example : ¬ Ready [x] [y] client Plan.var := by
  intro h
  obtain ⟨_,c,e,r⟩ := h 0 rfl
  cases e
  have eq := unique r (show Runs [y] (.slot 0) y from .slot rfl rfl)
  contradiction

def ctx : Ctx 3 := .bind (.bind (Family.params 1) lin (.var 0)) lin
  (.pi .once lin (.var 1) (.var 2))
def call : Plan 3 := .app lin (.var 0) (.var 1)
def op := Code.app (.slot 0) (.slot 1)

example : Accepted ctx (.app (.var 0) (.var 1)) (.var 2) call :=
  YutaCheck.sound (fuel := 32) (by rfl)
example : emit call = some op := rfl

-- The opaque function has the correct calling convention but diverges
-- on an ordinary argument. Only its private environment contains self-application.
def body := Code.app (.slot 0) (.slot 0)
def self := Value.closure true body []
def bad := Value.closure true (.app (.slot 1) (.slot 1)) [self]
def externalInput := [bad,x,Value.absent]
example : ∀ i : Fin 3, live (read externalInput i.val) = (modes ctx i).live := by decide

theorem cycle (n : Nat) : eval n [self] body = .error "execution budget exhausted" := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih

theorem stuck : ¬ ∃ v, Runs externalInput op v := by
  rintro ⟨_,r⟩
  obtain ⟨n,h⟩ := r.eventually
  have wrong : eval (n+4) externalInput op = .error "execution budget exhausted" :=
    cycle (n+2)
  rw [h _ (by omega)] at wrong
  contradiction

example (g : List Value) : ¬ Ready g externalInput client (fun _ => call) := by
  intro h
  obtain ⟨_,_,e,r⟩ := h 0 rfl
  cases e
  exact stuck ⟨_,r⟩

def scope := cons (.fn .data .data) (cons .data (fun _ => .off))
theorem checks : Checks scope op .data :=
  .app (a := .data) (Checks.var (s := scope) (i := 0) rfl)
    (Checks.var (s := scope) (i := 1) rfl)

example : ¬ FitsEnv scope externalInput := fun h =>
  let ⟨_,r,_⟩ := fundamental checks h
  stuck ⟨_,r⟩

def good := Value.closure true (.slot 0) []
theorem fits : FitsEnv scope [good,x,.absent] := by
  intro i
  match i with
  | 0 => exact ⟨_,_,rfl,fun v hv => ⟨v,.slot rfl hv,hv⟩⟩
  | 1 => exact rfl
  | 2 => exact rfl
  | _+3 => rfl

example : Produces [good,x,.absent] call := by
  obtain ⟨v,r,m⟩ := fundamental checks fits
  exact ⟨op,v,rfl,r,m⟩

-- Use the real component checker to wire f(x) into the second interface.
private def takeOk {α ε} (r : Except ε α) (ok : r.isOk = true) : α :=
  match r with
  | .ok a => a
  | .error _ => by contradiction

abbrev src : Interface :=
  let h := takeOk (YutaCheck.context 32 ctx) rfl
  ⟨3,ctx,h.down.1,h.down.2⟩
abbrev dst : Interface :=
  let c := Ctx.bind (Family.params 1) lin (.var 0)
  let h := takeOk (YutaCheck.context 32 c) rfl
  ⟨2,c,h.down.1,h.down.2⟩
def link : Component src dst :=
  takeOk (ModuleBoundary.certify 32 src dst
    (Fin.cases (.app (.var 0) (.var 1)) (fun _ => .var 2))) rfl

def left : Profile src := ⟨scope,by decide,by
  intro i hi
  change 3 ≤ i at hi
  match i with
  | 0 | 1 | 2 => omega
  | _+3 => rfl⟩
def right : Profile dst := ⟨cons .data (fun _ => .off),by decide,by
  intro i hi
  change 2 ≤ i at hi
  cases i with
  | zero => omega
  | succ => rfl⟩

theorem localCheck : Projects link left right := by
  intro i on
  change Fin 2 at i
  cases i using Fin.cases with
  | zero => exact ⟨op,rfl,checks⟩
  | succ i => cases i using Fin.cases with
    | zero => contradiction
    | succ i => exact Fin.elim0 i

example : ∃ d, Realizes right d ∧ Ready d [good,x,.absent] (.var 0) link.plan := by
  obtain ⟨d,r,h⟩ := derived localCheck (g := [good,x,.absent]) ⟨rfl,fits⟩
  have a : Accepted dst.ctx (.var 0) (.var 1) (.var 0) := YutaCheck.sound (fuel := 32) (by rfl)
  exact ⟨d,r,h a⟩

-- Preparing a function itself does not call it.
example : Produces [self] (.lam lin (.app lin (.var 1) (.var 1)) : Plan 1) :=
  ⟨.lam true (.app (.slot 1) (.slot 1)),bad,rfl,.lam,rfl⟩

end Tests.Ready
