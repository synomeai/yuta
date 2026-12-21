import research.CoreContracts
import K10.Zero.Opaque
import K11.Linker

namespace Yuta.CoreReview
open K10 K10.Z K10.Z.Conv K10.UseTree K1

-- Type-level dependencies can contribute no demand and still require contracts.
def lin : Mode := .pass .linear
def shared : Mode := .pass .reuse
def ctx := Ctx.bind .nil .index (.univ 1)
def source : Term 1 := .pi .many lin (.var 0) (.var 1)
def onceTy : Term 0 := .pi .once lin (.univ 0) (.univ 0)
def bad : Term 0 := .pi .many shared onceTy (.univ 0)
def fill : Sub 1 0 := fun _ => bad
def matrix0 : Mat D 0 1 := fun i => Fin.elim0 i

theorem typedFill : Maps ctx .nil fill := by
  intro i
  have e : i = 0 := by omega
  subst i
  exact ⟨.univ 1, sound (view := norm) (fun t => reduces 64 t)
    (show inferWith norm .nil bad = some (.univ 1) by decide), Path.refl.join⟩

theorem zeroColumn :
    contracts source = true ∧ inferWith norm ctx source = some (.univ 1) ∧
    scan ctx source = some (.nil,.missing) ∧ Maps ctx .nil fill ∧
    Transport.safe (modes ctx) (modes .nil) matrix0 ∧
    Rescan.Columns .nil fill matrix0 .nil ∧
    inferWith norm .nil (sub fill source) = some (.univ 1) ∧
    scan .nil (sub fill source) = some (.nil,.missing) ∧
    contracts (sub fill source) = false ∧ check (sub fill source) = none := by
  refine ⟨by decide,by decide,rfl,typedFill,?_,?_,by decide,rfl,by decide,by decide⟩
  · exact fun _ _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · intro i h
    exact False.elim (h rfl)

theorem invalidImage : ¬ Valid bad := by
  intro h
  obtain ⟨z,p,k⟩ := h.1 rfl
  have e := K11.rigid p (by decide)
  subst z
  contradiction

example : Valid source := checkedValid (by decide)

-- Erasure is a separate gate even for beta-equivalent, closed, reusable values.
def identityFn : Term n := .lam .many .index (.univ 0) (.lam .once lin (.var 0) (.var 0))
def signature : Term 0 := .pi .many .index (.univ 0) (.pi .once lin (.var 0) (.var 1))
def blocked : Term 0 := .app (.lam .once shared (.univ 1) identityFn) (.univ 0)

theorem equalButBlocked :
    Path blocked identityFn ∧
    Opaque.certify .value signature blocked = true ∧
    Opaque.certify .value signature identityFn = true ∧
    executable blocked = none ∧ (executable identityFn).isSome = true := by
  exact ⟨.beta,by decide,by decide,by decide,by decide⟩

-- Changing a single binder to index removes the demand for a runtime type.
example : Opaque.certify .value signature
    (.app (.lam .once .index (.univ 1) identityFn) (.univ 0)) = true := by decide

example : executable (.app (.lam .once .index (.univ 1) identityFn) (.univ 0)) =
    executable identityFn := by rfl

-- K11 exports must be shareable, so use a many-call wrapper for this probe.
def exported (mode : String) : Except String Unit :=
  let decl := "Impl { fn dummy : pi many " ++ mode ++ " T:U1. pi many index A:U0. pi once linear x:A. A = lam many " ++ mode ++ " T:U1. lam many index A:U0. lam once linear x:A. x; }"
  let src := "Impl { fn out : pi many index A:U0. pi once linear x:A. A = dummy(U0); }"
  K11.Linker.fragment (include_str "../Examples/Link/Identity.yuta") [decl,src]

#guard (exported "index").toOption.isSome
#guard match exported "reuse" with
  | .error msg => msg == "out: no projection"
  | _ => false

-- Forgetting either coordinate changes a binder decision.
example : accepts lin 1 ≠ accepts lin (pair 1 0 (by decide)) ∧
    accepts .index 0 ≠ accepts .index (pair 1 0 (by decide)) ∧
    accepts (.pass .erased) 0 ≠ accepts (.pass .erased) (pair 1 0 (by decide)) := by decide

end Yuta.CoreReview
