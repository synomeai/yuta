import Tests.Boundaries

/-! Distinguishing contexts for the design review. No new kernel rules. -/
namespace Tests.Axes
open Yuta Yuta.Check Yuta.Expr Tests.Sigma Tests.Boundaries

def ok {α : Type} (r : Except Yuta.Check.Error α) := result r == none

-- A single domain and four binder modes. Test access and disposal separately.
def readAtRuntime (b : Binder) := ok (check .run (lam b natTy (.var 0))
  (arr b natTy natTy))
def discard (b : Binder) := ok (check .run (lam b natTy (lam live natTy (.var 0)))
  (arr b natTy (arr live natTy natTy)))
def observation (b : Binder) := (readAtRuntime b, discard b)

#guard [live,lin,ghost,token].all fun b => ok (formation (arr b natTy natTy))
#guard observation live == (true,true)
#guard observation lin == (true,false)
#guard observation ghost == (false,true)
#guard observation token == (false,false)
#guard result (check .run (lam token natTy (lam live natTy (.var 0)))
  (arr token natTy (arr live natTy natTy))) == some .usage

-- Exhaustive: these two observations distinguish the four modes on ordinary values.
theorem distinct_modes (x y : Binder) (hx : x.requires = {}) (hy : y.requires = {})
    (h : observation x = observation y) : x = y := by
  obtain ⟨p,u,r⟩ := x
  obtain ⟨q,v,s⟩ := y
  change r = _ at hx
  change s = _ at hy
  subst r s
  cases p <;> cases q <;> cases u <;> cases v <;> first | rfl | contradiction

-- Same sort, same mode, same parameter type and result. Different closure capability.
def fnTy (calls : Usage) := pi calls live natTy natTy
#guard [Usage.linear, .unrestricted].all fun k =>
  (formation (fnTy k)).toOption == some (.type 0) &&
  ok (formation (arr lin (fnTy k) natTy))
#guard ok (formation (arr live (fnTy .unrestricted) natTy))
#guard result (formation (arr live (fnTy .linear) natTy)) == some .reuse

-- Same outer sort and binder, different capabilities hidden in a field.
def bundle (s : Binder) := sigma live s natTy natTy
#guard [ghost,token].all fun s =>
  (formation (bundle s)).toOption == some (.type 0) &&
  ok (formation (arr lin (bundle s) natTy))
#guard ok (formation (arr live (bundle ghost) natTy))
#guard result (formation (arr live (bundle token) natTy)) == some .reuse

-- Quantifying P is different from holding h : P.
def theoremWith (b : Binder) := arr ghost (.sort .prop) (arr b (.var 0) natTy)
#guard result (formation (theoremWith live)) == some .phase
#guard result (formation (theoremWith lin)) == some .phase
#guard result (formation (theoremWith ghost)) == some .reuse
#guard ok (formation (theoremWith token))
#guard (formation propId).toOption == some .prop
#guard ok (formation (arr ghost propId natTy))

-- Sort has an effect even when the quantified argument disappears.
-- The only difference inside the two quantifications is the result.
#guard (formation (arr ghost (.sort (.type 0)) propId)).toOption == some .prop
#guard (formation (arr ghost (.sort (.type 0)) natTy)).toOption == some (.type 1)

-- A sort-as-data binder and a term binder are not classified by sort alone.
-- Prop itself and Nat both have sort Type₀, only Nat can be runtime data here.
#guard (formation (.sort .prop)).toOption == (formation natTy).toOption
#guard result (formation (arr live (.sort .prop) natTy)) == some .phase
#guard ok (formation (arr live natTy natTy))

-- An erased linear capability carries a pre-erasure obligation. Is it
-- dispensable if moved into a package with a single linear outer binder?
-- No: the fields can be unpacked and their individual obligations matter.
def dropSecond (s : Binder) := lam lin (bundle s) (unpack (.var 0) (.var 1))
#guard ok (check .run (dropSecond ghost) (arr lin (bundle ghost) natTy))
#guard result (check .run (dropSecond token) (arr lin (bundle token) natTy)) == some .usage
-- Position also matters. Nat is immutable, but changing the binder to linear
-- currently makes it unavailable to F in index position.
def dependent (b : Binder) := wrapTy (arr b natTy (atN 1 0))
#guard ok (formation (dependent live))
#guard ok (formation (dependent ghost))
#guard result (formation (dependent lin)) == some .linearAccess
#guard result (formation (dependent token)) == some .linearAccess

-- A proof bound linearly and a proof that can be used more than once
-- have the same erased representation but distinct permissions.
def dropProof (b : Binder) := lam b propId (lam live natTy (.var 0))
def dropProofTy (b : Binder) := arr b propId (arr live natTy natTy)
#guard ok (check .run (dropProof ghost) (dropProofTy ghost))
#guard result (check .run (dropProof token) (dropProofTy token)) == some .usage
end Tests.Axes
