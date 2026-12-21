import K92
namespace Yuta.K93
open K92

-- Authority identifies an immutable instance allocated by the host, NOT a
-- string asserted by an importing module. A new generation gets a new key.
inductive Kind | family | operation
structure NameOf (kind : Kind) where
  origin : Nat
  slot : Nat
  deriving DecidableEq, BEq, Repr

abbrev TypeKey := NameOf .family
abbrev Key := NameOf .operation

inductive Access where
  | transparent | opaqueType | localOnly
  deriving DecidableEq, BEq, Repr

structure Family where
  access : Access
  decl : Decl
  deriving BEq

structure Pin where
  key : TypeKey
  expected : Family

structure Export where
  ty : T
  term : T

structure Package where
  imports : List Pin := []
  families : List Family := []
  exports : List Export := []

inductive Problem where
  | unknown (k : Key)
  | unknownType (k : TypeKey)
  | duplicate (origin : Nat)
  | privateRef
  | changed (k : TypeKey)
  | unresolved (i : Nat)
  | kernel (e : Error)
  | arity
  | law (i : Nat)
  | conflict (k : Key)
  deriving BEq, Repr
abbrev Check := Except Problem
def kernel (x : Result α) : Check α := x.mapError Problem.kernel

-- The ONLY conversion from a local declaration number to a linked one.
-- Bound variables, constructor ordinals and binder order stay local.
abbrev Map := List (Option Nat)
def resolve (m : Map) (i : Nat) : Check Nat :=
  match m[i]? with
  | some (some j) => pure j
  | some none => throw .privateRef
  | none => throw (.unresolved i)

def relocate (m : Map) (t : T) : Check T := do
  match t with
  | .u _ | .v _ => return t
  | .pi k b a x => return .pi k b (← relocate m a) (← relocate m x)
  | .lam k b a x => return .lam k b (← relocate m a) (← relocate m x)
  | .sigma b c a x => return .sigma b c (← relocate m a) (← relocate m x)
  | .app f x => return .app (← relocate m f) (← relocate m x)
  | .pack a x y => return .pack (← relocate m a) (← relocate m x) (← relocate m y)
  | .split x p b => return .split (← relocate m x) (← relocate m p) (← relocate m b)
  | .fam d ps is =>
    return .fam (← resolve m d)
      (← ps.attach.mapM fun x => relocate m x.val) (← is.attach.mapM fun x => relocate m x.val)
  | .mk d c ps xs =>
    return .mk (← resolve m d) c
      (← ps.attach.mapM fun x => relocate m x.val) (← xs.attach.mapM fun x => relocate m x.val)
  | .elim d f x p bs =>
    return .elim (← resolve m d) f (← relocate m x)
      (← relocate m p) (← bs.attach.mapM fun y => relocate m y.val)
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem x.property; omega) | (have := List.sizeOf_lt_of_mem y.property; omega)

def moveDecl (m : Map) (d : Decl) : Check Decl := do
  let cs ← d.ctors.mapM fun c => do
    let fields ← c.fields.mapM fun (b,t) => do pure (b,← relocate m t)
    let kids ← c.kids.mapM fun is => is.mapM (relocate m)
    pure (Ctor.mk fields kids (← c.result.mapM (relocate m)))
  return ⟨← d.params.mapM (relocate m),← d.indices.mapM (relocate m),cs⟩

-- A sealed family reveals its parameter and index telescopes only.
def surface (a : Family) : Family :=
  if a.access == .opaqueType then {a with decl := {a.decl with ctors := []}} else a

structure Registry where
  origins : List Nat := []
  types : List (TypeKey × Family) := []
  exports : List (Key × Export) := []

def Registry.full (r : Registry) : Env := r.types.map fun a => a.2.decl
def Registry.publicEnv (r : Registry) : Env := r.types.map fun a => (surface a.2).decl

abbrev Catalog := List (TypeKey × Family)

def locate (k : TypeKey) : Catalog → Option (Nat × Family)
  | [] => none
  | (a,x)::xs => if a = k then some (0,x)
      else (locate k xs).map (fun p => (p.1+1,p.2))

theorem locateAt (k : TypeKey) (xs : Catalog) (h : locate k xs = some (i,x)) :
    xs[i]? = some (k,x) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨key,d⟩ := a
    simp only [locate] at h
    split at h
    · cases h; subst key; rfl
    · obtain ⟨⟨n,f⟩,eq,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact ih eq

theorem distinctOrigins {a b : TypeKey} (xs : Catalog)
    (p : locate a xs = some (i,x)) (q : locate b xs = some (j,y))
    (ne : a ≠ b) : i ≠ j := by
  rintro rfl
  have h := Option.some.inj ((locateAt a xs p).symm.trans (locateAt b xs q))
  exact ne (congrArg Prod.fst h)

theorem stable (k : TypeKey) (xs ys : Catalog) (h : locate k xs = some (i,x)) :
    locate k (xs ++ ys) = some (i,x) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨key,d⟩ := a
    simp only [List.cons_append,locate] at h ⊢
    split at h
    · rename_i eq
      rwa [ite_eq_left eq]
    · rename_i ne
      obtain ⟨⟨n,f⟩,eq,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      rw [ite_eq_right ne,ih eq]; rfl

-- Pins are checked in their own prefix. An importer may reorder independent
-- declarations, but cannot smuggle a reference to a later or unlisted slot.
def imports (r : Registry) (pins : List Pin) : Check Map := do
  let mut m := []
  for pin in pins do
    let some (j,item) := locate pin.key r.types
      | throw (.unknownType pin.key)
    if item.access == .localOnly then throw .privateRef
    let expected ← moveDecl m pin.expected.decl
    if surface item != {pin.expected with decl := expected} then throw (.changed pin.key)
    m := m ++ [some j]
  return m
end Yuta.K93

namespace Yuta.K93
open K92

def wellFormed (e : Env) (n : Nat) (a : T) : Check Unit := do
  let _ ← kernel (sortOf e n (← kernel (judge e n [] a)))
  pure ()

-- The authority is supplied by the assembly, not by a local import.
-- The builder is append-only. Local concrete types may be used by the
-- implementation, never by another package through an unlisted dependency.
def publish (r : Registry) (origin : Nat) (p : Package) (n : Nat) : Check Registry := do
  if r.origins.contains origin then throw (.duplicate origin)
  let mut localMap ← imports r p.imports
  let mut visible := localMap
  let mut bodyEnv := r.publicEnv
  let mut api := r.publicEnv
  let mut full := r.full
  let mut types := r.types
  for (item,k) in p.families.zipIdx do
    let j := types.length
    let d ← moveDecl localMap item.decl
    bodyEnv ← kernel (extendEnv bodyEnv n d)
    full ← kernel (extendEnv full n d)
    if item.access != .localOnly then
      let exposed ← moveDecl visible (surface item).decl
      api ← kernel (extendEnv api n exposed)
    else
      api := api ++ [d]
    types := types ++ [(⟨origin,k⟩,{item with decl := d})]
    localMap := localMap ++ [some j]
    visible := visible ++ [if item.access == .localOnly then none else some j]
  let mut exports := r.exports
  for (x,k) in p.exports.zipIdx do
    let a ← relocate visible x.ty
    wellFormed api n a
    let t ← relocate localMap x.term
    for env in [bodyEnv,full] do
      let y ← kernel (judge env n [] t)
      kernel (equal env n y.ty a)
    exports := exports ++ [(⟨origin,k⟩,⟨a,t⟩)]
  return ⟨origin::r.origins,types,exports⟩

abbrev Assembly := List (Nat × Package)
def build (ps : Assembly) (n := 160) : Check Registry :=
  ps.foldlM (fun r (id,p) => publish r id p n) {}
end Yuta.K93
