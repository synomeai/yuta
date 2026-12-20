import research.Congruence
import Tests.Index

namespace Tests.Congruence
open Yuta Yuta.Expr Yuta.Pilot Yuta.Pilot.Examples Yuta.Pilot.RawEq

variable {s : Bool} {a b t u x y : Expr}

theorem spine (p : Gate.Spine a b) : Conv s a b := by
  induction p with
  | refl => exact .refl _
  | step h _ ih => exact (fromHead h).trans ih

theorem meet (p : Gate.Meet a b) : Conv s a b := by
  obtain ⟨_,l,r⟩ := p
  exact (spine l).trans (spine r).symm

-- Instantiate the general necessary-condition theorem from R4.6.
theorem extension (s : Bool) : Index.Extension (fun _ => Conv s) where
  includeLocal := by
    intro _ _ _ _ _ _ p
    cases p with
    | base m => exact meet m
    | arg _ eq => exact .app (.refl _) (meet eq.meet)
  sub := by
    intro _ _ _ _ σ _ _ _ p
    exact Conv.sub p σ
  compose := fun p q => Conv.trans p q

example : Conv s (Index.arrow (.app ident (.var 0))) (Index.arrow (.var 0)) :=
  Index.forcedDomain (extension s)
example : Conv s (Index.pairType (.app ident (.var 0))) (Index.pairType (.var 0)) :=
  Index.forcedField (extension s)
example : Conv s (instantiate Index.left Index.make) (instantiate Index.right Index.make) :=
  (Conv.app (.refl _) (Conv.beta (t := .var 0))).sub _

-- Distinct lengths, providers, universe levels and entire contracts survive.
example : ¬ Conv s (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0)) := by
  intro p
  have h := p.atVar.2.vars
  contradiction
example : ¬ Conv s (.app (.var 2) x) (.app (.var 3) y) := by
  intro p
  have h := p.atVar.1
  contradiction
example : ¬ Conv s (.app (.app (.const "F") x) y) (.app (.app (.const "G") a) b) := by
  intro p
  have h := p.keys (K := .name "F" 2) (L := .name "G" 2) rfl rfl
  exact (by decide : "F" ≠ "G") (Key.name.inj h).1
example : ¬ Conv s (.sort .prop) (.sort (.type i)) := by
  intro p
  have h := p.sorts
  contradiction
example : ¬ Conv s (.pi .linear lin a t) (.pi .unrestricted lin b u) := by
  intro p
  have h := p.piInv.1
  contradiction
example : ¬ Conv s (.pi k idx a t) (.pi k dataArg b u) := by
  intro p
  have h := p.piInv.2.1
  contradiction
example : ¬ Conv s (.sigma lin ghost a t) (.sigma lin lin b u) := by
  intro p
  have h := p.sigmaInv.2.1
  contradiction
example : ¬ Conv s (.sigma lin ghost a t) (.sigma live ghost b u) := by
  intro p
  have h := p.sigmaInv.1
  contradiction

-- Pair elimination substitutes the second field at 0 and the first at 1.
example : Conv true (.unpack (.pair a x y) (.var 0)) y := by
  have h := Conv.split (a := a) (x := x) (y := y) (t := .var 0)
  rw [pairSub] at h
  exact h
example : Conv true (.unpack (.pair a x y) (.var 1)) x := by
  have h := Conv.split (a := a) (x := x) (y := y) (t := .var 1)
  rw [pairSub] at h
  exact h
theorem unpackBlocked (h : key z = some K) : ¬ Conv false (.unpack e t) z := by
  rintro ⟨_,l,r⟩
  have stays {e t z} (p : Path false (.unpack e t) z) : key z = none := by
    generalize eq : Expr.unpack e t = w at p
    induction p generalizing e t with
    | refl => subst_vars; rfl
    | step h _ ih =>
      subst_vars
      cases h with
      | unpack => exact ih rfl
      | split h => contradiction
  have bad := r.keyStable h
  rw [stays l] at bad
  contradiction

example : ¬ Conv false (.unpack (.pair a x y) (.var 0)) (.var 0) :=
  unpackBlocked (K := .param 0 0) rfl

-- Raw equality cannot authorize a substitution that violates Supply.
def shareArg : Binder := {idx with requires := ⟨false,true⟩}
def once := Expr.pi .linear lin n n
def fake := Expr.app (.lam shareArg U (.var 0)) once
theorem unsafeRaw : Conv s fake once ∧ Fact [] .share fake ∧ ¬ Fact [] .share once := by
  exact ⟨Conv.beta (t := .var 0),.atIndex (.family (.param .here rfl)),by intro h; cases h⟩
theorem blocked : ¬ R4.Deriv [] fake t d := by
  intro h
  obtain ⟨_,_,_,supply⟩ := R4.argument h
  exact (unsafeRaw (s := false)).2.2 (supply .share rfl)

-- Both sides are closed, well-formed types of the same universe.
-- The present Fact rules recognize application heads but not unpack.
def fields := Expr.sigma live live many many
def pkg := Expr.pair fields ident ident
def hiddenNat := Expr.unpack pkg n

theorem pkgTy : R4.Deriv [] pkg fields [] := by
  have f : R4.Deriv [] ident many [] := .lam .nat liveOK .nat (.var .here) (fun _ => rfl)
  have ann : R4.Deriv [] fields U [] :=
    .sigma (.pi .nat liveOK .nat) manyOK (.pi .nat liveOK .nat) manyOK
  exact R4.Deriv.pair ann f (fun _ => rfl) (empty rfl) f (fun _ => rfl) (empty rfl)

theorem hiddenTy : R4.Deriv [] hiddenNat U [] :=
  R4.Deriv.unpack (r := []) pkgTy .sort .nat

theorem betaBoundary : ¬ Conv false hiddenNat n :=
  unpackBlocked (K := .name "Nat" 0) rfl

theorem splitBoundary :
    R4.Deriv [] hiddenNat U [] ∧ R4.Deriv [] n U [] ∧ Conv true hiddenNat n ∧
    (∀ c, Fact [] c n ∧ ¬ Fact [] c hiddenNat) ∧
    Allowed [] live n (.type 0) ∧ ¬ Allowed [] live hiddenNat (.type 0) := by
  refine ⟨hiddenTy,.nat,Conv.split (t := n),fun _ => ⟨.nat,by intro h; cases h⟩,liveOK,?_⟩
  intro ok
  have bad := ok.copy rfl
  cases bad

-- Check the same boundary through the existing executable candidate.
open Checker
def natViaPair : Code :=
  .unpack (.pair (.sigma live live Tests.Candidate.fn Tests.Candidate.fn)
    Tests.Candidate.idN Tests.Candidate.idN) (.sort (.type 0)) .nat
example : raw natViaPair = hiddenNat := rfl
#guard (R4.Check.verify 32 natViaPair (.sort (.type 0))).isOk
#guard (R4.Check.verify 32 .nat (.sort (.type 0))).isOk
#guard (R4.Check.check 32 (.lam .unrestricted live .nat (.var 0))).isOk
#guard (match R4.Check.check 32 (.lam .unrestricted live natViaPair (.var 0)) with
  | .error .missingFact => true
  | _ => false)

end Tests.Congruence
