import Tests.Candidate

namespace Tests.Elaborate
open Yuta Yuta.Pilot Yuta.Pilot.Checker Yuta.Pilot.Examples Tests.Candidate

def same (c expected : Code) : Bool :=
  match Elab.check 32 c, project 32 expected with
  | .ok v, .ok (a,out) =>
    v.term == raw expected && v.ty == a && v.output.map Subtype.val == out
  | _,_ => false

def rejects (c : Code) (why : Error) (fuel := 32) : Bool :=
  match Elab.check fuel c with
  | .error e => e == why
  | _ => false

def aliasOf (a : Code) := Code.app (.lam .unrestricted idx small (.var 0)) a
def through (a : Code) := Code.lam .unrestricted lin a (.app id1 (.var 0))
#guard fails needConversion .mismatch
#guard same needConversion (through .nat)
#guard same (through (aliasOf wrapped)) (through .nat)
#guard same (.lam .unrestricted lin .nat
  (.app (.lam .unrestricted lin wrapped (.var 0)) (.var 0))) (through .nat)
#guard same specializeNat (.app (abstractId dataArg) .nat)
#guard rejects (.app specializeNat idN) .mismatch

-- A type parameter instantiated to a functional type, then used by a value.
def polymorphic (a : Code) := Code.app (.app (abstractId dataArg) a) idN
#guard same (polymorphic (aliasOf fn)) (polymorphic fn)

def consumeFn (a : Code) := Code.lam .unrestricted lin a
  (.app (.lam .unrestricted lin fn (.var 0)) (.var 0))
#guard same (consumeFn (.pi .unrestricted live wrapped wrapped)) (consumeFn fn)
#guard rejects (consumeFn (.pi .linear live .nat wrapped)) .mismatch
#guard rejects (consumeFn (.pi .unrestricted lin .nat wrapped)) .mismatch
#guard rejects (consumeFn (.pi .unrestricted idx .nat wrapped)) .mismatch
#guard rejects (consumeFn (.pi .unrestricted live .nat fn)) .mismatch
#guard rejects (through (.sort .prop)) .missingFact

-- Reduction must not hide malformed or ill-used arguments.
def ignore (x : Code) := Code.app (.lam .unrestricted idx small .nat) x
#guard rejects (through (ignore idN)) .mismatch
#guard rejects (through (ignore (.var 0))) .unbound
#guard rejects (through (.app (.lam .unrestricted ghost small .nat) .nat)) .usage
#guard rejects (.lam .unrestricted live (aliasOf (.pi .linear live .nat .nat)) (.var 0)) .missingFact
#guard rejects (through (ignore (.app id1 idN))) .mismatch
#guard rejects (through (ignore .nat)) .exhausted 0

-- A linear type variable in a type argument is a real demand.
def linearType := Code.lam .unrestricted ghost small
  (.app (.lam .unrestricted ghost small (.var 0)) (.var 0))
#guard same linearType linearType
#guard rejects (.lam .unrestricted ghost small (ignore (.var 0))) .capture

def packTy (a : Code) := Code.pair (.sigma dataArg lin small (.var 0)) a idN
#guard same (packTy (aliasOf fn)) (packTy fn)
def openIt (a : Code) := Code.unpack (.pair (.sigma live live a a) idN idN) a (.var 1)
#guard same (openIt (aliasOf fn)) (openIt fn)
#guard rejects (.pair (.sigma dataArg lin small (.var 0)) (aliasOf fn) id1) .mismatch
#guard same (send ghost) (send ghost)
#guard same (send lin) (send lin)
#guard rejects twice .usage
#guard rejects (nestedIn .unrestricted) .capture


-- The redex in the inferred Pi domain appears only after substitution.
def family := Code.pi .unrestricted dataArg small small
def specializeFamily := Code.app
  (.lam .unrestricted dataArg family
    (.lam .unrestricted lin (.app (.var 0) .nat) (.var 0)))
  (.lam .unrestricted dataArg small (.var 0))
def latent := Code.lam .unrestricted lin .nat (.app specializeFamily (.var 0))
#guard same specializeFamily specializeFamily
#guard rejects latent .conversionRequired

def joins (l r : Code) (fuel := 32) : Bool :=
  (Elab.compareTypes fuel (raw l) (raw r)).isOk
#guard joins wrapped .nat
#guard joins .nat wrapped
#guard joins (aliasOf wrapped) wrapped
#guard joins (.pi .unrestricted lin .nat wrapped) fn1
#guard !joins (.pi .linear lin .nat wrapped) fn1
#guard !joins (.pi .unrestricted ghost .nat wrapped) fn1
#guard !joins (.pi .unrestricted live .nat wrapped) fn1
#guard !joins (.pi .unrestricted dataArg small .nat) (.pi .unrestricted both small .nat)
#guard joins wrapped wrapped 0
#guard !joins wrapped .nat 0

open Conversion
theorem appParts (v : Has g (.app f x) a d) :
    ∃ k b dom t p q, Has g f (.pi k b dom t) p ∧ Has g x dom q := by
  generalize eq : Expr.app f x = z at v
  induction v <;> cases eq
  case app => exact ⟨_,_,_,_,_,_,by assumption,by assumption⟩
  case perm _ _ ih => exact ih rfl

-- A different inference strategy alone cannot produce an exact derivation.
theorem latentImpossible : ¬ Has [] (raw latent) a d := by
  intro h
  change Has [] (.lam lin n (.app (raw specializeFamily) (.var 0))) a d at h
  obtain ⟨_,_,_,body,_⟩ := last h
  obtain ⟨_,_,_,_,_,_,fnTy,argTy⟩ := appParts body
  have arg := last argTy
  simp [Last,Gates.lookup,n,Expr.rename] at arg
  obtain ⟨_,_,_,_,_,f,eq⟩ := last fnTy
  obtain ⟨_,_,_,_,inner,_⟩ := invertLam f
  obtain ⟨_,_,_,_,ret⟩ := last inner
  rw [ret] at eq
  simp [raw,Expr.instantiate,Expr.subst,Expr.single] at eq
  grind

end Tests.Elaborate
