import Yuta.Kernel_Dependencies
import Yuta.Surface_Kernel

namespace Surface.Kernel
open Yuta.Term Yuta.Admission

/-- Direct names are indices among all entries before placement. Open
positions refer to the smaller context of holes after placement. -/
structure Projection where
  direct : Nat
  positions : List Nat
  context : Ctx
  term : Expr
  annotation : Expr

/-- A successful check supplies the derivation. Reuse it to extract the
least closed set of open positions for the placed term and its annotation. -/
def project? (d : Kernel) (t a : Expr) : Option Projection :=
  d.withChecked t a fun body ty j =>
    let (ids,g,x,A) := j.projectCtx
    ⟨Yuta.Metatheory.footprint body ||| Yuta.Metatheory.footprint ty,ids,g,x,A⟩

theorem project_iff (d : Kernel) (t a : Expr) :
    (d.project? t a).isSome = true ↔ d.accepts t a = true := by
  simp [project?,Option.isSome_iff_exists,withChecked_iff,accepts_iff]
  intro _ _
  exact ⟨fun ⟨_,j,_⟩ => j,fun j => ⟨_,j,rfl⟩⟩

theorem project_ok {d : Kernel} {t a mask ids g x A}
    (hit : d.project? t a = some ⟨mask,ids,g,x,A⟩) :
    mask = (Yuta.Metatheory.footprint (d.entry t) ||| Yuta.Metatheory.footprint (d.entry a)) ∧
    ids.length = g.length ∧ Yuta.Typing.Formed d.fams.sig g ∧ Yuta.Typing.Types d.fams.sig g x A ∧
    Yuta.Typing.TypeOf d.fams.sig g A ∧
    ∀ i, i ∈ ids ↔ ∀ p, Yuta.Typing.Covers d.module.scope.ctx
      (d.module.scope.roots (d.entry t) (d.entry a)) p → p i := by
  obtain ⟨_,j,hit⟩ := (d.withChecked_iff t a _).mp hit
  obtain ⟨l,f,h,w⟩ := j.projectCtx_ok d.log.tabled.table.2.ready d.module.known
  cases hit
  exact ⟨rfl,l,f,h,w,j.required_iff⟩

/-- The direct mask cuts down visible names while retaining the full
budgeted check. The underlying context is still interpreted by this scope. -/
theorem project_selected {d : Kernel} {t a z} (hit : d.project? t a = some z) :
    let (s,r) := d.module.scope.select z.direct
    CheckedTerm d.fams s (Yuta.Metatheory.run r.sub (d.entry t)) (Yuta.Metatheory.run r.sub (d.entry a)) := by
  obtain ⟨_,j,hit⟩ := (d.withChecked_iff t a _).mp hit
  cases hit
  exact j.select

/-- Keep the original term and its budget under any sequence of partial
fillings. The same projection can be instantiated on either branch. -/
theorem project_filling {d : Kernel} {t a z ys} (hit : d.project? t a = some z)
    (f : Filling d.fams d.module.items ys) :
    Built d.fams ys ∧ CheckedTerm d.fams (scope ys) (d.entry t) (d.entry a) := by
  apply f.checked d.log.tabled.table.2 d.module.built
  rw [← d.module.eq]
  exact ((d.accepts_iff t a).mp ((d.project_iff t a).mp (by rw [hit]; rfl))).2

theorem project_exchange {d : Kernel} {t a z xs ys zs} (hit : d.project? t a = some z)
    (common : Filling d.fams d.module.items xs)
    (left : Filling d.fams xs ys) (right : Filling d.fams xs zs) :
    CheckedTerm d.fams (scope ys) (d.entry t) (d.entry a) ∧
    CheckedTerm d.fams (scope zs) (d.entry t) (d.entry a) := by
  obtain ⟨built,j⟩ := project_filling hit common
  exact Filling.exchangeChecked d.log.tabled.table.2 built left right j

end Surface.Kernel

namespace Surface
open Yuta.Term

/-- Kernel names before placement, and remaining open positions afterwards.
Indices belong to the snapshot immediately preceding this declaration. -/
structure Inputs where
  direct : List String
  positions : List Nat
  deriving Repr

/-- An Env.log snapshot already checked the declaration. Do not run termR
again. Keep both roots even for a body erased by placement. -/
@[inline] def Kernel.inputs (d : Kernel) (t a : Expr) : Inputs :=
  let x := d.entry t
  let A := d.entry a
  let mask := Yuta.Metatheory.footprint x ||| Yuta.Metatheory.footprint A
  let s := d.module.scope
  let names := d.level.toList.filterMap fun (name,l) =>
    if l < d.module.items.length && mask.testBit (d.module.items.length-1-l)
    then some name else none
  ⟨names,Yuta.Typing.dependencies s.ctx (s.roots x A)⟩

theorem Kernel.inputs_direct (d : Kernel) (t a : Expr) (name : String) :
    name ∈ (d.inputs t a).direct ↔ ∃ l, (name,l) ∈ d.level.toList ∧
      l < d.module.items.length ∧
      (Yuta.Metatheory.footprint (d.entry t) ||| Yuta.Metatheory.footprint (d.entry a)).testBit
        (d.module.items.length-1-l) = true := by
  simp [inputs,List.mem_filterMap,Prod.exists]
  constructor
  · rintro ⟨_,l,h,e,rfl⟩
    exact ⟨l,h,e⟩
  · rintro ⟨l,h,e⟩
    exact ⟨name,l,h,e,rfl⟩

theorem Kernel.inputs_positions (d : Kernel) (t a : Expr) (i : Nat) :
    i ∈ (d.inputs t a).positions ↔ ∀ p, Yuta.Typing.Covers d.module.scope.ctx
      (d.module.scope.roots (d.entry t) (d.entry a)) p → p i :=
  Yuta.Typing.dependencies_iff ..

/-- Project just the requested part of the trace. In particular a direct
reference query does not need to expand the bodies of definitions. -/
@[inline] def Env.readInputs? {α : Type} (env : Env) (key : String) (get : Inputs → α) : Option α :=
  env.log.findSome? fun
    | (.const k b body,_,d) =>
      if key == k then some (get (d.inputs (body.getD (.univ 0)) b.ty)) else none
    | _ => none

def Env.inputs? (env : Env) (key : String) : Option Inputs := env.readInputs? key id

end Surface
