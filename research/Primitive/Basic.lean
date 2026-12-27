import Yuta.Kernel.Parameters.Unique
import Yuta.Kernel.Parameters.Rules
import Yuta.Kernel.M1.Conversion

/-! UK-H65. These are reconstruction tests. None of the observations below
is taken as an independent definition of the relations used to prove it. -/
namespace Yuta.Primitive
open UK2 UK3 M1.Total
open Param (Types Maps)
variable {d : Param.Sig} {g h : Ctx} {t A B : Expr}

theorem cancel (k : Nat) (a b : Expr) :
    Join (lift k a) (lift k b) ↔ Join a b := by
  constructor
  · intro j
    let lower : Sub := fun i => .var (i-k)
    have back (x : Expr) : run lower (lift k x) = x := by
      rw [← runShift,runRun]
      have e : (run lower ∘ fun i => Expr.var (i+k)) = Expr.var := by
        funext i
        simp [lower]
      rw [e,idRun]
      rfl
    simpa only [back] using j.runBoth lower
  · intro j
    rw [← runShift]
    exact j.runBoth _

theorem query {i : Nat} {b : Binder} (atI : g[i]? = some b) :
    Types d g (.var i) (lift (i+1) A) ↔ Join b.ty A := by
  rw [← cancel (i+1)]
  constructor
  · intro p
    obtain ⟨_,q,j⟩ := p.origin
    rw [Param.Origin] at q
    obtain ⟨c,e,rfl⟩ := q
    cases atI.symm.trans e
    exact j
  · exact fun j => .conv (.var atI) j

/-- Probing a fresh variable recovers conversion, including on open raw terms
if arbitrary contexts are allowed. -/
theorem conversion (d : Param.Sig) (g : Ctx) (a b : Expr) :
    Join a b ↔ Types d (.index a :: g) (.var 0) (lift 1 b) :=
  (query (b := .index a) rfl).symm

def Profile (d : Param.Sig) (g : Ctx) (i : Nat) (a : Expr) :=
  Types d g (.var i) (lift (i+1) a)

def Includes (g h : Ctx) :=
  ∀ (i : Nat) (b : Binder), g[i]? = some b → ∃ c : Binder, h[i]? = some c ∧ Join c.ty b.ty

theorem profile_iff :
    (∀ i a, Profile d g i a → Profile d h i a) ↔ Includes g h := by
  constructor
  · intro tests i b e
    have v := tests i b.ty (.var e)
    obtain ⟨_,o,_⟩ := Param.Types.origin v
    rw [Param.Origin] at o
    obtain ⟨c,f,_⟩ := o
    exact ⟨c,f,(query f).mp v⟩
  · intro inc i a j
    obtain ⟨_,o,_⟩ := Param.Types.origin j
    rw [Param.Origin] at o
    obtain ⟨b,e,_⟩ := o
    obtain ⟨c,f,k⟩ := inc i b e
    exact (query f).mpr (k.trans ((query e).mp j))

theorem all_iff (ok : Param.Tidy d) :
    (∀ t A, Types d g t A → Types d h t A) ↔ Includes g h := by
  constructor
  · intro all
    exact (profile_iff (d := d)).mp fun _ _ => all _ _
  · intro inc x a j
    have m : Maps d Expr.var g h := by
      intro i b e
      rw [idRun]
      exact (profile_iff (d := d)).mpr inc i b.ty (.var e)
    simpa only [idRun,id_eq] using Param.substitution ok j m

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
  have mode := congrArg (fun xs : List YutaUsage.Mode => xs[i]?) m
  simp only [List.getElem?_map,e,f,Option.map_some,Option.some.injEq] at mode
  exact (show ∀ a b : Binder, a.mode = b.mode → a.ty = b.ty → a = b from by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ mode ty
end Yuta.Primitive
