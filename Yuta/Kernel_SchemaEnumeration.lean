import Yuta.Kernel_EnvironmentInference

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

-- A family without indices or fields. Any number of constructors and families.
def Flat (d : Env) := ∀ k f, family d k = .ok f →
    f.indices = [] ∧ ∀ r ∈ f.rows, r = Row.mk [] []

theorem flatSchema {d : Env} (flat : Flat d)
    (gl : ∀ g, ∀ e ∈ d.globals, TypeOf d g e.binding.ty) :
    Schema d := by
  refine ⟨gl,?_,?_,?_,?_,?_,?_⟩
  · intro g k f h; rw [(flat k f h).1]; trivial
  · intro g k f h r mem; rw [(flat k f h).2 r mem]; trivial
  · intro g k f h r mem xs _
    rw [(flat k f h).2 r mem]
    refine ⟨0,.fam (Yuta.Typing.Ordered.found h) ?_⟩
    simp only [Yuta.Typing.Ordered.decl,(flat k f h).1]; exact .nil
  · intro g k f h l
    have a := (flat k f h).1
    simp [motiveTy,a]
    refine ⟨_,.pi (.fam (Yuta.Typing.Ordered.found h) ?_) .univ⟩
    simp only [Yuta.Typing.Ordered.decl,a]; exact .nil
  · intro g _ k f h m l j r i atRow bits s eq
    have idx := (flat k f h).1
    have row := (flat k f h).2 r (List.mem_of_getElem? atRow)
    subst r
    cases bits with
    | cons => contradiction
    | nil =>
      have e : s = {} := (Except.ok.inj (show Except.ok ({} : Branch) = .ok s from eq)).symm
      subst s
      simp [Branch.expected,Branch.goal,apps,lift_zero]
      simp [motiveTy,idx] at j
      refine ⟨l,?_⟩
      have a : TypesWith Listed (asSig d) g (.intro k i []) (.fam k []) := .intro (Yuta.Typing.Ordered.found h) atRow .nil
      have b := Yuta.Typing.Derivation.app (conversion := true) j (.refl _) (x := .intro k i []) (.cons (by simpa using a) .nil)
      simpa [Yuta.Term.subst,mapVars] using b
  · intro g k f h m l j x ix formed z
    have idx := (flat k f h).1
    obtain ⟨_,typed⟩ := formed
    obtain ⟨_,hf,args,_⟩ := typed.shape
    cases h.symm.trans hf
    rw [idx] at args
    cases args
    simp [motiveTy,idx] at j
    have b := Yuta.Typing.Derivation.app (conversion := true) j (.refl _) (x := x) (.cons (by simpa using z) .nil)
    exact ⟨l,by simpa [apps,Yuta.Term.subst,mapVars] using b⟩
end Yuta.Decision.Total
