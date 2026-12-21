import K93.Contract
import K93.Launch

namespace Yuta.K93.Boundary
open K92 K92.Examples K93.Examples Contract

-- K9.3b. No constructor is visible for the external resource.
def token := T.fam 0 [] []
def resources : K92.Env := [{ctors := []}]
def pairTy := T.sigma .linear .linear token token
def consume := T.lam .many .linear token (.v 0)
def pairUse (a b : T) := T.pack pairTy (.app consume a) (.app consume b)
def bindOne (t : T) := T.lam .once .linear token t
def bindTwo (t : T) := bindOne (bindOne t)
def joined := pairUse (.v 1) (.v 0)
def aliased := plug resources [.v 0,.v 0] joined
-- A reusable closure cannot stash an acquired token, even if applied once.
def stash := bindOne (.app (.lam .many .linear token (pairUse (.v 1) (.v 0))) (.v 0))

-- Two closed operations with different keys may still need the same lease.
def two : Client := {
  imports := [pin 22], ports := [⟨.linear,token⟩,⟨.linear,token⟩],
  body := .pack pairTy (.v 1) (.v 0), result := pairTy }
def twins : Assembly := [(22,{tokens with exports := tokens.exports ++ [⟨B,bit true⟩]})]
def keys : List Key := [⟨22,0⟩,⟨22,2⟩]
def world : World := ⟨9,fun _ => some 1,[]⟩
def same : Lease := ⟨9,7,1⟩

-- K9.3c. World names are ordinary index terms. Handle has no public
-- constructor. The first two arguments are erased and cannot be inspected.
def indexed : K92.Env := [flag,{indices := [B],ctors := []}]
def handleAt (w : T) := T.fam 1 [] [w]
def transfer (a b : T) :=
  T.lam .once .linear (handleAt a)
    (.app (.lam .once .linear (handleAt (liftT indexed 1 b)) (.v 0)) (.v 0))
def worlds (body : T) := T.lam .once .ghostReuse B (.lam .once .ghostReuse B body)
-- Issuance is a separate assumption: issued identities are below the counter.
def issue (next : Nat) := (next,next+1)
theorem fresh (next i : Nat) (old : i < next) :
    (issue next).1 ≠ i ∧ (issue next).1 < (issue next).2 := by
  unfold issue
  simp only
  omega

-- K9.3e. A downstream component flips a certified true to a certified false.
-- Its equality proof uses Id elimination, with the original proof used once
-- under the erased field. It never sees the storage representation.
def invertResult := T.split (.v 0) (output false)
  (.pack (output false) (.app neg (.v 1))
    (.elim 1 false (.v 0)
      (Contract.eq (.app neg (.v 3)) (.app neg (.v 1)))
      [.mk 1 0 [B,.app neg (.v 1)] []]))
def stage := T.lam .once .linear (output true) invertResult
def combined := plug pub [useSpec true] invertResult
def pipeline : Client := {clientOf true with body := combined, result := output false}

-- K9.3f. The semantic interface permits independent proofs without access
-- to a provider's representation. This theorem is separate from K92 typing.
structure Codec (A : Type) where
  Rep : Type
  write : A → Rep
  read : Rep → A
  law : ∀ a, read (write a) = a

variable {A : Type}
def Codec.thenStore (s : Codec A) (t : Codec s.Rep) : Codec A where
  Rep := t.Rep
  write a := t.write (s.write a)
  read x := s.read (t.read x)
  law a := (congrArg s.read (t.law (s.write a))).trans (s.law a)

theorem observe (s : Codec A) (t : Codec s.Rep) (u : Codec A) (v : Codec u.Rep)
    {C : Type} (f : A → C) (a : A) :
    f (s.read (t.read (t.write (s.write a)))) =
    f (u.read (v.read (v.write (u.write a)))) :=
  congrArg f (((s.thenStore t).law a).trans ((u.thenStore v).law a).symm)

end Yuta.K93.Boundary

namespace Yuta.K93.Boundary
-- Same declarations and bindings, two possible deployments. Even an
-- arbitrary classifier of the static input cannot decide both correctly.
def separate : Grants := fun k => some [{same with location := k.slot}]
def overlap : Grants := fun _ => some [same]
def admitted (g : Grants) : Bool := match admit world g keys with
  | .ok _ => true
  | .error _ => false
theorem grantsMatter : admitted separate = true ∧ admitted overlap = false := by
  decide
theorem noStaticDecision (predict : Assembly → Client → List Key → Bool) :
    ¬ ∀ g : Grants, predict twins two keys = admitted g := by
  intro h
  have eq := (h separate).symm.trans (h overlap)
  rw [grantsMatter.1,grantsMatter.2] at eq
  contradiction
end Yuta.K93.Boundary
