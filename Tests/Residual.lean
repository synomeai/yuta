import Tests.Realization
import YutaRun.Residual

namespace Tests.Residual
open YutaCore YutaUsage ModuleBoundary YutaRun YutaRun.Derive Readiness YutaRun.Residual
open Tests.Ready (lin)
open Tests.Derive (fn pair dep choose alias)
open Tests.Realization (funTy pairTy shared uses client output scheme)

private def takeOk {α ε} (r : Except ε α) (ok : r.isOk = true) : α :=
  match r with
  | .ok a => a
  | .error _ => by contradiction

-- The same opaque type has two checked providers, with different representations.
example : project 32 dep = .ok .data := rfl
example : resolve 1 (Residual.bind (choose pair) (build dep)) = .ok pairTy := rfl
example : resolve 1 (Residual.bind (choose fn) (build dep)) = .ok funTy := rfl

-- Freezing the neutral form to data loses precision. The new redex
-- needs one beta contraction, even though the open expression needed none.
example : resolve 0 (Residual.bind (choose fn) (build dep)) =
    .error (.normalization .unknown) := rfl
theorem cannotFreeze (t : Ty) :
    ¬ (project 32 (sub (choose fn) dep) = .ok t ∧
       project 32 (sub (choose pair) dep) = .ok t) := by
  rintro ⟨a,b⟩
  change Except.ok (ε := Issue) funTy = .ok t at a
  change Except.ok (ε := Issue) pairTy = .ok t at b
  cases a
  cases b

-- A skipped type expression can exhaust the direct normalization budget.
def silent : Term 1 := .sigma (.pass .erased) lin (alias pair) (.var 1)
#guard (YutaCheck.formation 32 (Family.params 1) silent).isOk
example : project 0 silent = .error (.normalization .unknown) := rfl
example : resolve 0 (build silent) = .ok (.pair .off .data) := rfl
example : project 1 silent = resolve 0 (build silent) := rfl

-- Dropping the erased domain must not drop the binder in the codomain.
def underTwo : Term 2 := .sigma .index lin (.univ 0)
  (.pi .once lin (.var 1) (.var 2))
example : resolve 0 (applyArg (build underTwo) pair) =
    .ok (.pair .off (.fn pairTy pairTy)) := rfl
example : resolve 0 (applyArg (build underTwo) fn) =
    .ok (.pair .off (.fn funTy funTy)) := rfl

-- Same runtime layout does not authorize conversion of linearity or calls.
def many : Term 1 := .pi .many lin (.var 0) (.var 1)
example : project 0 fn = project 0 many := rfl
example : ¬ YutaCore.Join fn many := by
  intro h
  have e := h.piParts.1
  cases e

-- Two presentations of the body of the same public polymorphic type.
def body : Term 2 := .pi .once lin (.var 0) (.var 1)
def wrapped : Term 2 := .app (.lam .once .index (.univ 0) (.var 0)) body
def arg : Bool → Term 1 | false => fn | true => pair

#guard (YutaCheck.formation 32 (Family.params 2) underTwo).isOk
#guard (YutaCheck.formation 32 (Family.params 2) body).isOk
#guard (YutaCheck.formation 32 (Family.params 2) wrapped).isOk
#guard !(request 0 wrapped (arg false)).isOk

def direct (b : Bool) := takeOk (request 0 body (arg b)) (by cases b <;> rfl)
def indirect (b : Bool) := takeOk (request 2 wrapped (arg b)) (by cases b <;> rfl)

def visible := demand (I := shared) 0 (body := body) (args := arg) direct
def viaAlias := demand (I := shared) 0 (body := wrapped) (args := arg) indirect

theorem same : visible = viaAlias := by
  apply demand_congr
  intro b
  exact (Path.join (show Path (inst wrapped (arg b)) (inst body (arg b)) from .beta)).flip

theorem inferred : visible = uses := by
  funext i t
  apply propext
  constructor
  · rintro ⟨b,rfl,rfl⟩
    cases b
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨rfl,.inr rfl⟩
  · rintro ⟨hi,h⟩
    have e : i = 0 := Fin.ext hi
    subst i
    rcases h with rfl|rfl
    · exact ⟨false,rfl,rfl⟩
    · exact ⟨true,rfl,rfl⟩

theorem reusable {f : Component Tests.Derive.param shared}
    (h : Realization.Carries f Tests.Realization.input scheme) :
    Realization.Carries (chain f client) Tests.Realization.input output := by
  apply Realization.link (B' := viaAlias) h
  · rw [← same,inferred]; exact Tests.Realization.independent
  · rw [← same,inferred]; exact Tests.Realization.offers

example : Realization.Carries (chain Tests.Realization.provider client)
    Tests.Realization.input output := reusable Tests.Realization.original
example : Realization.Carries (chain Tests.Realization.other client)
    Tests.Realization.input output := reusable Tests.Realization.replacement

end Tests.Residual
