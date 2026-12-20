import Tests.Expressiveness
import research.Index

namespace Tests.Index
open Yuta Yuta.Expr Yuta.Pilot Yuta.Pilot.Checker Yuta.Pilot.Examples
open Yuta.Pilot.Index Yuta.Pilot.R4
open Tests.Candidate (idN)
open Tests.Expressiveness (packLength computedLength sameLength)

def atLen (i : Nat) (x : Code) := Code.app (.var i) x
def wrapNat (x : Code) := Code.app idN x
def test (a b : Code) := (probe 32 innerWF a b).isOk
#guard test (atLen 0 (wrapNat (.var 1))) (atLen 0 (.var 1))
#guard test (atLen 2 (.var 1)) (atLen 2 (wrapNat (.var 1)))
#guard !(test (atLen 0 (wrapNat (.var 1))) (atLen 2 (.var 1)))
#guard !(test (atLen 0 .nat) (atLen 0 .nat))
#guard !(test (atLen 1 (.var 1)) (atLen 1 (.var 1)))
#guard !(test (atLen 0 (.var 3)) (atLen 0 (.var 3)))
#guard !(probe 0 innerWF (atLen 0 (wrapNat (.var 1))) (atLen 0 (.var 1))).isOk

-- Match the environment inside the R4d package, newest binder first.
def ctx : Ctx := (lin,.app (.var 2) (.var 1))::(live,n)::outer
theorem wf : WF ctx := by
  have f : Deriv ((live,n)::outer) (.var 2) Yuta.Pilot.Index.familyTy [] := .var (.there (.there .here))
  have k : Deriv ((live,n)::outer) (.var 1) n [] := .var (.there .here)
  exact .bind (.bind outerWF .nat liveOK)
    (Deriv.app f k (fun _ => rfl) (empty rfl))
    ⟨.inl rfl,by intro h; contradiction,fun _ =>
      ⟨by decide,.atIndex (.param (.there (.there .here)) rfl)⟩⟩

-- The linear payload is passed through unchanged. Only the retained
-- length is elaborated against the index of its declared type.
def pack (len : Code) : Result (Expr × Option Expr) := do
  let _ ← choose 32 wf len (.var 2)
  Check.project 32 (packLength (.var 2))

#guard (probe 32 wf (atLen 3 (wrapNat (.var 2))) (atLen 3 (.var 2))).isOk
#guard !(probe 32 wf (atLen 3 (.var 1)) (atLen 3 (.var 2))).isOk
#guard !(Check.project 32 computedLength).isOk
#guard (match pack (wrapNat (.var 2)), Check.project 32 sameLength with
  | .ok (t,some a), .ok (s,some b) => t == s && a == b
  | _,_ => false)
#guard (pack (wrapNat (wrapNat (.var 2)))).isOk
#guard !(pack (.var 1)).isOk
#guard !(pack (.var 0)).isOk

-- An ill-typed redex may reduce to the expected length. Also reject a
-- well-typed but unprojectable argument before discarding it.
def ignore (x : Code) := Code.app (.lam .unrestricted live .nat (.var 3)) x
#guard (Check.compareTypes 32 (raw (ignore .nat)) (.var 2)).isOk
#guard !(pack (ignore .nat)).isOk
theorem erased : WF [(idx,n)] := .bind .nil .nat idxOK
#guard (Yuta.Pilot.Index.compare 32 erased (.var 0) (.var 0)).isOk
#guard !(choose 32 erased (.var 0) (.var 0)).isOk
theorem resource : WF [(lin,n)] := .bind .nil .nat linOK
#guard !(Yuta.Pilot.Index.compare 32 resource (.var 0) (.var 0)).isOk

-- h n is neutral until h is instantiated with the identity.
theorem withFn : WF ((live,many)::outer) := .bind outerWF (.pi .nat liveOK .nat) manyOK
#guard !(choose 32 withFn (.app (.var 0) (.var 1)) (.var 1)).isOk
#guard (choose 32 outerWF (wrapNat (.var 0)) (.var 0)).isOk
example : subst (single ident) (.app (.var 0) (.var 1)) = raw (wrapNat (.var 0)) := rfl

-- Erased Nat in a dropped live argument: typing alone cannot justify
-- replacing a source length that has no projection by one that does.
theorem hiddenWF : WF ((idx,n)::outer) := .bind outerWF .nat idxOK
def discard := Code.app (.lam .unrestricted live .nat (.var 2)) (.var 0)
#guard (Yuta.Pilot.Index.compare 32 hiddenWF discard (.var 1)).isOk
#guard !(choose 32 hiddenWF discard (.var 1)).isOk

-- A type index can appear only *after* instantiation. A source-only
-- annotation pass sees h n and cannot guess the future value of h.
def specialize := Code.app (.lam .unrestricted live Tests.Candidate.fn
  (.lam .unrestricted lin (atLen 3 (.app (.var 0) (.var 2))) (.var 0))) idN
def afterId := Code.app specialize (.var 0)
def appCtx : Ctx := (lin,.app (.var 1) (.var 0))::outer
theorem appWF : WF appCtx := by
  have f : Deriv outer (.var 1) Yuta.Pilot.Index.familyTy [] := .var (.there .here)
  have k : Deriv outer (.var 0) n [] := .var .here
  exact .bind outerWF (Deriv.app f k (fun _ => rfl) (empty rfl))
    ⟨.inl rfl,by intro h; contradiction,fun _ =>
      ⟨by decide,.atIndex (.param (.there .here) rfl)⟩⟩

#guard (match Check.infer 32 appCtx appWF specialize with
  | .ok t => t.ty == raw (.pi .unrestricted lin (atLen 2 (wrapNat (.var 1)))
      (atLen 3 (wrapNat (.var 2))))
  | _ => false)
#guard (match Check.infer 32 appCtx appWF afterId with
  | .error .conversionRequired => true
  | _ => false)
#guard (probe 32 appWF (atLen 2 (wrapNat (.var 1))) (atLen 2 (.var 1))).isOk

-- Both forced equalities are beyond the old head-only relation.
example : ¬ Gate.Meet (arrow (.app ident (.var 0))) (arrow (.var 0)) := by
  intro q
  have h := (Gate.piRigid q).2.2.1
  contradiction
example : ¬ Gate.Meet (pairType (.app ident (.var 0))) (pairType (.var 0)) := by
  intro q
  have h := (Gate.sigmaRigid q).2.2.1
  contradiction

end Tests.Index
