import research.Sharing
import Tests.Congruence

namespace Tests.Sharing
open Yuta Yuta.Expr Yuta.Pilot Yuta.Pilot.Examples Yuta.Pilot.Sharing
open RawEq Checker
open Tests.Candidate (idN)
abbrev fnTy := Tests.Candidate.fn
open Tests.Congruence (hiddenNat hiddenTy fake shareArg)

-- The closed, well-formed counterexample of R4.6c now has a witness.
theorem pairRepair : CheckedShare [] hiddenNat :=
  ⟨.nil,⟨_,hiddenTy⟩,(invariant Tests.Congruence.splitBoundary.2.2.1).mpr
    ⟨_,.refl,.name "Nat" 0,rfl,rfl⟩⟩
#guard observe 0 [] hiddenNat == none
#guard observe 1 [] hiddenNat == some true
#guard observe 0 [] n == some true
#guard observe 1 [] fake == some false
#guard observe 0 [] (.sigma live ghost n n) == some false
#guard observe 0 [] (.sigma live idx n n) == some true

-- Transport of arbitrary old facts admits a bad witness. The new
-- structural criterion rejects that same witness, including its aliases.
theorem oldClosure : ∃ a, Conv true Tests.Congruence.once a ∧ Fact [] .share a :=
  ⟨fake,(Tests.Congruence.unsafeRaw (s := true)).1.symm,(Tests.Congruence.unsafeRaw (s := true)).2.1⟩
example : ¬ Share [] fake :=
  fun h => oneShot (h.move (Tests.Congruence.unsafeRaw (s := true)).1)

-- A type family can be called repeatedly and still yield one-shot types.
def atN := Expr.app (.var 0) (.var 1)
def family (a : Expr) := Expr.lam idx n a
def publicCtx : Ctx := [(shareArg,Index.familyTy),(live,n)]
def privateCtx : Ctx := [(idx,Index.familyTy),(live,n)]
#guard observe 0 publicCtx atN == some true
#guard observe 0 privateCtx atN == some false
#guard observe 1 [(live,n)] (instantiate atN (family n)) == some true
#guard observe 1 [(live,n)] (instantiate atN (family Tests.Congruence.once)) == some false
theorem publicWell : R4.WF publicCtx :=
  .bind (.bind .nil .nat liveOK) Index.famForm
    ⟨.inr ⟨rfl,.fn .type⟩,fun _ => .fn,by intro h; contradiction⟩
theorem publicResult : CheckedShare publicCtx atN := by
  have f : R4.Deriv publicCtx (.var 0) Index.familyTy [] := .var .here
  have x : R4.Deriv publicCtx (.var 1) n [] := .var (.there .here)
  exact ⟨publicWell,⟨_,R4.Deriv.app f x (fun _ => rfl) (empty rfl)⟩,
    ⟨_,.refl,.param 0 1,rfl,rfl⟩⟩

theorem familyTy (g : Ctx) : R4.Deriv g (family Tests.Congruence.once) Index.familyTy [] :=
  .lam .nat Index.idxOK .sort (.pi .nat linOK .nat) (fun _ => rfl)
theorem cannotSupply : ¬ Supply [(live,n)] shareArg (family Tests.Congruence.once) := by
  intro q
  have h := q .share rfl
  cases h with
  | family w => cases w

-- A3: copying a construction with empty demand is weaker than granting
-- arbitrary inhabitants of its type an unrestricted binder.
def recipe (g : Ctx) (a : Expr) := ∃ e, R4.Deriv g e a []
theorem closedRecipe : recipe [] Tests.Congruence.once ∧ ¬ Share [] Tests.Congruence.once := by
  refine ⟨⟨.lam lin n (.var 0),?_⟩,oneShot⟩
  exact .lam .nat linOK .nat (.var .here) (by intro h; contradiction)
theorem capturing : R4.Deriv [(lin,Tests.Congruence.once)] (.lam lin n (.app (.var 1) (.var 0))) Tests.Congruence.once [0] := by
  have f : R4.Deriv [(lin,n),(lin,Tests.Congruence.once)] (.var 1) Tests.Congruence.once [1] := .var (.there .here)
  have x : R4.Deriv [(lin,n),(lin,Tests.Congruence.once)] (.var 0) n [0] := .var .here
  exact .lam .nat linOK .nat
    ((R4.Deriv.app f x (by intro h; contradiction) (empty rfl)).perm (List.Perm.swap 0 1 []))
    (by intro h; contradiction)

-- The pure construction can be used twice in the syntax. Keeping one
-- already constructed linear value and charging it twice is rejected.
def twiceBuilt := Code.pair
  (.sigma lin lin (.pi .linear lin .nat .nat) (.pi .linear lin .nat .nat))
  (.lam .linear lin .nat (.var 0)) (.lam .linear lin .nat (.var 0))
#guard (R4.Check.check 32 twiceBuilt).isOk
def captures := Code.lam .unrestricted lin (.pi .linear lin .nat .nat)
  (.lam .unrestricted lin .nat (.app (.var 1) (.var 0)))
#guard (match R4.Check.check 32 captures with | .error .capture => true | _ => false)

-- A4: return the input in the first field and a fresh constant in the
-- second. Discard uses its argument once to produce a Church unit token.
def token := Code.pi .unrestricted dataArg (.sort (.type 0))
  (.pi .unrestricted lin (.var 0) (.var 1))
def unitVal := Code.lam .unrestricted dataArg (.sort (.type 0))
  (.lam .unrestricted lin (.var 0) (.var 0))
def resource := Code.pi .linear live fnTy token
def double := Code.sigma lin lin resource resource
def fresh := Code.lam .linear live fnTy unitVal
def copy := Code.lam .unrestricted lin resource (.pair double (.var 0) fresh)
def discard := Code.lam .unrestricted lin resource (.app (.var 0) idN)

#guard (R4.Check.verify 32 copy (.pi .unrestricted lin resource double)).isOk
#guard (R4.Check.verify 32 discard (.pi .unrestricted lin resource token)).isOk
#guard (R4.Check.verify 32 fresh resource).isOk
example : ¬ Share [] (raw resource) := oneShot

-- Raw congruence only: the second component is definitionally distinct
-- from the input. The diagonal on the right is not a linear program.
def applied := Expr.app (raw copy) (.var 0)
theorem copyResult : Conv true applied (.pair (raw double) (.var 0) (raw fresh)) :=
  Conv.beta (param := lin) (a := raw resource)
    (t := .pair (raw double) (.var 0) (raw fresh)) (x := .var 0)
theorem notDiagonal : ¬ Conv true applied (.pair (raw double) (.var 0) (.var 0)) := by
  intro q
  have h := (copyResult.symm.trans q).unpack (.refl (.var 0))
  have second (x : Expr) : Conv true (.unpack (.pair (raw double) (.var 0) x) (.var 0)) x := by
    have w := Conv.split (a := raw double) (x := .var 0) (y := x) (t := .var 0)
    rw [pairSub] at w
    exact w
  have p := (second _).symm.trans (h.trans (second _))
  have bad := p.keys (K := .lam live) (L := .param 0 0) rfl rfl
  contradiction

def diagonal := Code.lam .unrestricted lin resource (.pair double (.var 0) (.var 0))
#guard (match R4.Check.check 32 diagonal with | .error .usage => true | _ => false)

-- Erased evidence with a linear binder still blocks sharing.
theorem noErasedDup : ¬ Share g (.sigma live ghost a b) := by
  intro p
  have eq := (Sharing.sigma.mp p).2
  contradiction

end Tests.Sharing
