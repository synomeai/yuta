import Yuta.Kernel_TypeUniqueness
import Yuta.Kernel_DeclarationTyping
import Yuta.Kernel_Conversion

/-! UK-H65. These are reconstruction tests. None of the observations below
is taken as an independent definition of the relations used to prove it. -/
namespace Yuta.Primitive
open Yuta.Term Yuta.Metatheory Yuta.Decision.Total
open Yuta.Typing (Types Maps)
variable {d : Yuta.Typing.Sig} {g h : Ctx} {t A B : Expr}

theorem cancel (k : Nat) (a b : Expr) :
    Join (lift k a) (lift k b) ↔ Join a b := by
  let xs := List.replicate k (Expr.var 0)
  have drop (t : Expr) : Yuta.Term.subst xs (lift k t) = t := by
    simpa [xs] using dropPrefix xs [] t
  exact ⟨fun h => by simpa only [drop] using h.plugBoth xs,
    fun h => h.map (lift k) (fun p => p.shifted k)⟩

theorem query {i : Nat} {b : Binder} (atI : g[i]? = some b) :
    Types d g (.var i) (lift (i+1) A) ↔ Join b.ty A := by
  rw [← cancel (i+1)]
  exact ⟨Yuta.Typing.typeUnique (.var atI),fun j => .conv (.var atI) j⟩

/-- Probing a fresh variable recovers conversion, including on open raw terms
if arbitrary contexts are allowed. -/
theorem conversion (d : Yuta.Typing.Sig) (g : Ctx) (a b : Expr) :
    Join a b ↔ Types d (.index a :: g) (.var 0) (lift 1 b) :=
  (query (b := .index a) rfl).symm

def Profile (d : Yuta.Typing.Sig) (g : Ctx) (i : Nat) (a : Expr) :=
  Types d g (.var i) (lift (i+1) a)

def Includes (g h : Ctx) :=
  ∀ (i : Nat) (b : Binder), g[i]? = some b → ∃ c : Binder, h[i]? = some c ∧ Join c.ty b.ty

theorem profile_iff :
    (∀ i a, Profile d g i a → Profile d h i a) ↔ Includes g h := by
  have lookup {c : Ctx} {i a} (j : Profile d c i a) :
      ∃ b : Binder, c[i]? = some b ∧ Join b.ty a := by
    obtain ⟨_,o,e⟩ := Yuta.Typing.Types.origin j
    cases o
    exact ⟨_,by assumption,(cancel _ _ _).mp e⟩
  constructor
  · exact fun tests i b e => lookup (tests i b.ty (.var e))
  · intro inc i a j
    obtain ⟨b,e,q⟩ := lookup j
    obtain ⟨_,f,k⟩ := inc i b e
    exact (query f).mpr (k.trans q)

/-- Variable tests at arbitrary types give exactly the same inclusion as
the lifted profile queries. No well-formedness assumption is needed. -/
theorem variables_iff :
    (∀ i A, Types d g (.var i) A → Types d h (.var i) A) ↔ Includes g h := by
  constructor
  · exact fun vars => (profile_iff (d := d)).mp fun i a => vars i _
  · intro inc i A j
    obtain ⟨_,o,eq⟩ := j.origin
    cases o; rename_i b hb
    exact .conv ((profile_iff (d := d)).mpr inc i b.ty (.var hb)) eq

theorem all_iff (ok : Yuta.Typing.Tidy d) :
    (∀ t A, Types d g t A → Types d h t A) ↔ Includes g h := by
  constructor
  · exact fun all => (variables_iff (d := d)).mp fun i => all (.var i)
  · intro inc x a j
    have m : Maps d Expr.var g h := by
      intro i b e
      rw [idRun]
      exact (profile_iff (d := d)).mpr inc i b.ty (.var e)
    simpa only [idRun,id_eq] using Yuta.Typing.substitution ok j m

def Settled (g : Ctx) := ∀ (i : Nat) (b : Binder), g[i]? = some b → Irreducible b.ty

theorem exactCtx (ng : Settled g) (nh : Settled h)
    (m : g.map Binder.mode = h.map Binder.mode)
    (p : ∀ i a, Profile d g i a → Profile d h i a) : g = h := by
  apply List.ext_getElem
  · simpa using congrArg List.length m
  intro i gi hi
  have e := List.getElem?_eq_getElem gi
  have f := List.getElem?_eq_getElem hi
  obtain ⟨c,hc,z,l,r⟩ := profile_iff.mp p i _ e
  cases f.symm.trans hc
  have ty := (irreducibleFixed (ng i _ e) r).trans (irreducibleFixed (nh i _ f) l).symm
  have mode := congrArg (fun xs : List YutaUsage.Grant => xs[i]?) m
  simp only [List.getElem?_map,e,f,Option.map_some,Option.some.injEq] at mode
  exact (show ∀ a b : Binder, a.mode = b.mode → a.ty = b.ty → a = b from by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ mode ty
end Yuta.Primitive
