import research.Capabilities
import Tests.Sharing

namespace Yuta.Pilot.R4H2.Tests
open Expr Examples RawEq Sharing
abbrev oneCall := Tests.Congruence.once
open Tests.Sharing (family atN)

def both : Binder := { idx with requires := ⟨true,true⟩ }
def client (p : Binder) : Ctx := [(p,Index.familyTy),(live,n)]
def target : Ctx := [(live,n)]
def impl := family n

theorem typed (g : Ctx) : R4.Deriv g impl Index.familyTy [] :=
  .lam .nat Index.idxOK .sort .nat (fun _ => rfl)

theorem useAt (p : Binder) : Use (client p) 0 atN :=
  .family (p := p) .here (.var (.there .here))

theorem natFamily (g : Ctx) (r : Requirement) : Family g r impl := by
  intro ext x _
  have e : EqTy (.app (family n) x) n := Conv.beta (t := n)
  exact Result.move (A := n) ⟨fun _ => .concrete .nat,
    fun _ => ⟨_,.refl,.name "Nat" 0,rfl,rfl⟩⟩ e.symm

-- The R4 bridge is used only to transport typed Nat arguments.
theorem link (p : Binder) (w : Pilot.Supply target p impl) :
    Supply (client p) target (single impl) := by
  constructor
  · exact mapIndices (R4.plug (typed target) (fun _ => rfl) w)
  · intro i b s
    generalize e : U = a at s
    cases s with
    | here => contradiction
    | there s =>
      cases s with
      | here => contradiction
      | there s => cases s
  · intro i b s
    generalize e : Index.familyTy = a at s
    cases s with
    | here => exact natFamily _ _
    | there s =>
      cases s with
      | here => contradiction
      | there s => cases s

theorem natSupply (p : Binder) : Supply (client p) target (single impl) :=
  link p (fun _ _ => .family .nat)

theorem clientAllowed : Allowed (client both) live atN (.type 0) :=
  ⟨.inl rfl,fun _ => (publishedShare (useAt both)).mpr rfl,
   fun _ => ⟨by decide,.abstractAt (useAt both) rfl⟩⟩

example : Allowed target live (instantiate atN impl) (.type 0) :=
  clientAllowed.sub (.use (useAt both)) (natSupply both)

-- Sealing matters: a legal implementation can have strictly more capabilities.
theorem strict : Supply (client idx) target (single impl) ∧
    ¬ Share (client idx) atN ∧ Share target (instantiate atN impl) := by
  refine ⟨natSupply idx,?_,(clientAllowed.sub (.use (useAt both)) (natSupply both)).copy rfl⟩
  rw [publishedShare (useAt idx)]
  decide

-- A fresh argument tests even a family supplied in an empty context.
theorem badFamily : ¬ Family [] both.requires (family oneCall) := by
  intro ok
  have p : Share target (.app (family oneCall) (.var 0)) :=
    (ok target (.var 0) (.var .here)).copy rfl
  exact oneShot (p.move (Conv.beta (t := oneCall)))

example : R4.Deriv [] (family oneCall) Index.familyTy [] := Tests.Sharing.familyTy _

-- Erasure of a linear field does not make the pair shareable.
example : ¬ Allowed g live (.sigma ghost live n n) (.type 0) := by
  intro h
  have e := (Sharing.sigma.mp (h.copy rfl)).1
  contradiction

example : ¬ Allowed g lin n .prop := fun h => (h.repr rfl).1 rfl

-- Repeated use of an erased, shareable type does not entail representation.
example : ¬ Allowed g both (.sort .prop) (.type 0) := by
  intro h
  rcases h.basic with e | ⟨_,p⟩
  · contradiction
  · exact p.noProp (.refl _)

example : ¬ Allowed g live oneCall (.type 0) := fun q => oneShot (q.copy rfl)

example : Allowed g lin oneCall (.type 0) :=
  ⟨.inl rfl,by intro h; contradiction,fun _ => ⟨by decide,.concrete (.fn .nat)⟩⟩

-- Pair conversion and beta aliases cannot recover missing Share.
example : ¬ Allowed (client idx) live (.app (.lam idx U (.var 0)) atN) (.type 0) :=
  fun q => strict.2.1 ((q.move (Conv.beta (t := .var 0))).copy rfl)

example : Allowed g live Tests.Congruence.hiddenNat (.type 0) := by
  have ok : Allowed g live n (.type 0) :=
    ⟨.inl rfl,fun _ => ⟨_,.refl,.name "Nat" 0,rfl,rfl⟩,
      fun _ => ⟨by decide,.concrete .nat⟩⟩
  exact ok.move (Conv.split (t := n)).symm

-- Share-only permits erased reuse, but not a live binding.
def onlyShare : Binder := {idx with requires := ⟨false,true⟩}
example : Allowed (client onlyShare) idx atN (.type 0) :=
  ⟨.inl rfl,fun _ => (publishedShare (useAt onlyShare)).mpr rfl,by intro h; contradiction⟩
example : ¬ Allowed (client onlyShare) live atN (.type 0) := by
  intro q
  have bad : false = true := valueAtFamily (q.repr rfl).2 (i := 0) (X := .var 1) (.refl _)
  contradiction

-- Passing the signature check alone is insufficient.
example : Provider true Index.familyTy := .fn .type
example : Family [] ({value := true} : Requirement) (family oneCall) := by
  intro ext x _
  have e : EqTy (.app (family oneCall) x) oneCall := Conv.beta (t := oneCall)
  exact Result.move (A := oneCall) ⟨fun _ => .concrete (.fn .nat),by intro h; contradiction⟩ e.symm

end Yuta.Pilot.R4H2.Tests
