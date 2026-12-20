import Tests.Contracts
import Tests.Architecture

namespace Tests.Preservation
open Yuta Yuta.Expr Yuta.Check Tests.Sigma Tests.Contracts Tests.Axes Tests.Architecture

-- A reusable function taking a linear parameter. This closed value
-- consumes no outside resources, but its local binder is linear.
def fn := arr lin natTy natTy
def idLin := lam lin natTy (.var 0)
def familyOfFn := lam ghost fn natTy
def body := app (lam ghost smallU ident) (app familyOfFn (.var 0))
def source := app (lam live fn body) idLin
def target := instantiate body idLin
#guard ok (check .run idLin fn)
#guard result (check .index idLin fn) == some .linearAccess
#guard ok (check .run source many)
#guard result (check .run target many) == some .linearAccess

-- A proof-position closure can lose its only captured demand.
def ann := sigma token live (pi .linear ghost natTy many) many
def pack := pair ann (lam ghost natTy (.var 1)) ident
def captured := app (lam token many pack) ident
def opened := instantiate pack ident
#guard ok (check .run captured ann)
#guard result (check .run opened ann) == some .mismatch

-- Running a lambda body in a different position without guarding its
-- outer demand would allow a live linear operation to disappear.
def hiddenTy := sigma token live operation many
def hiddenOp := lam lin operation (pair hiddenTy
  (lam lin natTy (app (.var 1) (.var 0))) ident)
#guard result (check .run hiddenOp (arr lin operation hiddenTy)) == some .linearAccess
#guard result (check .proof idLin fn) == some .linearAccess
-- Control: a local unrestricted binder works at all three positions.
#guard [Position.index, .proof, .run].all fun pos => ok (check pos ident many)
#guard result (check .run (app (lam live fn (.var 0)) idLin) fn) == none

-- The local linear binders may also come from unpack inside a lambda
-- whose own parameter is unrestricted.
def composed := lam live natTy (unpack (pair (sigma lin live many natTy) ident (.var 0))
  (app (.var 1) (.var 0)))
def composedBody := app (lam ghost smallU ident) (app (lam ghost many natTy) (.var 0))
def composedSource := app (lam live many composedBody) composed
def composedTarget := instantiate composedBody composed
#guard ok (check .run composed many)
#guard ok (check .run composedSource many)
#guard result (check .run composedTarget many) == some .linearAccess

open Yuta.Typing

private theorem app_arg (h : HasType c p (app f x) a d) :
    ∃ q t u, HasType c q x t u ∧ (p = .index → q = .index) := by
  generalize he : app f x = e at h
  induction h <;> cases he
  case restrict ih => exact ih rfl
  case app pos _ _ arg _ _ => exact ⟨_,_,_,arg,pos.index⟩

private theorem nat_index (h : HasType c p natTy a d) : p = .index := by
  generalize he : natTy = e at h
  induction h <;> cases he
  case restrict ih => exact ih rfl
  case nat => rfl

private theorem only_index (h : HasType c p familyOfFn a d) : p = .index := by
  generalize he : familyOfFn = e at h
  induction h <;> cases he
  case restrict ih => exact ih rfl
  case lam term => exact nat_index term

private theorem index_app (h : HasType c p (app familyOfFn idLin) a d) : p = .index := by
  generalize he : app familyOfFn idLin = e at h
  induction h <;> cases he
  case restrict ih => exact ih rfl
  case app _ fn _ _ _ _ => exact only_index fn

theorem no_target (h : HasType [] .run target a d) : False := by
  change HasType [] .run (app (lam ghost smallU ident) (app familyOfFn idLin)) a d at h
  obtain ⟨q,t,u,hq,_⟩ := app_arg h
  have hi := index_app hq
  obtain ⟨r,_,_,hr,eq⟩ := app_arg hq
  rw [eq hi] at hr
  cases hr with
  | lam _ _ term _ paid _ =>
    have h0 := congrFun (term.index_zero rfl) 0
    exact Nat.zero_ne_one (h0.symm.trans (paid rfl))

private theorem lost (h : HasType [] p (lam ghost natTy ident) (pi .linear ghost natTy many) d)
    (hp : p ≠ .run) : False := by
  cases h with
  | restrict => contradiction
  | lam _ _ term _ _ calls =>
    have he := calls.mpr (by
      funext i
      apply Classical.byContradiction
      intro hn
      obtain ⟨b,t,entry,_⟩ := term.support (i+1) hn
      simp at entry)
    contradiction

private theorem no_pair (h : HasType c p opened a d) (hc : c = []) : False := by
  generalize he : opened = e at h
  induction h <;> cases he
  case restrict ih => exact ih hc rfl
  case pair px _ _ _ _ xok _ _ _ _ =>
    subst_vars
    apply lost xok
    obtain ⟨_,_,arg,_⟩ := px
    simp [Argument, token] at arg
    grind

-- Both are closed root beta steps with a lambda as actual argument.
-- The result is not derivable at *any* type at run position.
theorem index_counterexample :
    Closed .run source many ∧ ¬ ∃ t, Closed .run target t := by
  refine ⟨check_sound (depth := 32) (by rfl), ?_⟩
  rintro ⟨_,_,_,_,h⟩
  exact no_target h

theorem capture_counterexample :
    Closed .run captured ann ∧ ¬ ∃ t, Closed .run opened t := by
  refine ⟨check_sound (depth := 32) (by rfl), ?_⟩
  rintro ⟨_,_,_,_,h⟩
  exact no_pair h rfl

end Tests.Preservation
