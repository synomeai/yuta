import Yuta.Kernel_IndependentEntries
import Yuta.Kernel_AdmissionRealization

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

/-- Evidence needed to check the next declaration. No audit result is assumed. -/
structure Foundation (d : Env) : Prop where
  scopeOK : d.scoped = true
  reg : Registered d.families
  names : UniqueNames d.globals
  globals : ∀ e ∈ d.globals, TypeOf d [] e.binding.ty
  closed : Delta.Closed (definitions d)
  images : Delta.Images d (definitions d)

variable {d : Env}

theorem Foundation.erased (v : Foundation d) : Env.scoped {d with globals := []} = true :=
  scopedWithoutGlobals v.scopeOK

theorem Foundation.translate (v : Foundation d) {g t a} (j : TypesWith Listed (asSig d) g t a) :
    TypesWith Listed (asSig {d with globals := []}) (g.map (Delta.onBinding (definitions d))) (expanded d t) (expanded d a) := by
  apply Delta.translate v.closed v.images (signature v.erased) _ j
  exact fun _ _ h => Delta.cleanOfRegistered v.reg h _

theorem Foundation.expandedSN (v : Foundation d) {g t a}
    (w : Formed d g) (j : TypesWith Listed (asSig d) g t a) : SN (expanded d t) := by
  have ctx : Formed {d with globals := []} (g.map (Delta.onBinding (definitions d))) :=
    w.map fun p => by simpa only [expanded,expand] using! v.translate p
  exact Yuta.Typing.Ordered.strongRegistered (d := {d with globals := []}) rfl v.reg
    (Bool.and_eq_true _ _ |>.mp v.scopeOK).2 ctx (v.translate j)

theorem Foundation.ready (v : Foundation d) : Ready d := by
  refine ⟨⟨v.scopeOK,v.names,?_⟩,schemaOf v.scopeOK v.reg v.globals⟩
  intro g t a w j
  exact SN.reflect (expand (definitions d)) (Red.expand v.closed) (v.expandedSN w j)

theorem ofRegistry (no : d.globals = []) (reg : Registered d.families)
    (sc : d.scoped = true) : Foundation d :=
  ⟨sc,reg,by simp [UniqueNames,no],by simp [no],
    by simp [Delta.Closed,definitions,no],by simp [Delta.Images,no]⟩

theorem start : Foundation {} := ofRegistry rfl trivial rfl

theorem globalStep (v : Foundation d) {e : Entry} {t} (src : e.source = .definition t)
    (fresh : Delta.Fresh d.globals e.name) (fix : fixedAt 0 e.binding.ty = true)
    (ty : TypeOf d [] e.binding.ty) (j : TypesWith Listed (asSig d) [] t e.binding.ty) :
    Foundation (Incremental.push d e) := by
  have inc : Includes d (Incremental.push d e) := ⟨fun _ _ h => h,fun _ h => List.mem_cons_of_mem _ h⟩
  have eq : definitions (Incremental.push d e) = (e.name,expanded d t)::definitions d := by
    simp [Incremental.push,definitions,List.foldl_append,src,expanded]
  refine ⟨?_,v.reg,?_,?_,?_,?_⟩
  · simpa [Env.scoped,Incremental.push,fix] using v.scopeOK
  · exact v.names.cons fresh
  · intro a ha
    have u : TypeOf d [] a.binding.ty := (List.mem_cons.mp ha).elim (by rintro rfl; exact ty) (v.globals a)
    exact ⟨_,inc.judge u.choose_spec⟩
  · rw [eq]
    intro key a l s
    rw [List.lookup_cons] at l
    split at l
    · cases l; exact Delta.bound (v.translate j) s
    · exact v.closed _ _ l s
  · rw [eq]
    exact Delta.Images.cons v.images fresh ⟨_,ty.choose_spec⟩
      (fun a ha => Delta.unaffected (v.globals a ha).choose_spec fresh _ _) (v.translate j)

#print axioms Foundation.ready
#print axioms globalStep
end Yuta.Decision.Total
