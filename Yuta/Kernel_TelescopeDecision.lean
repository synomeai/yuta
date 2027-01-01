import Yuta.Kernel_TelescopeSchema
import Yuta.Kernel_Realization
import Yuta.Kernel_ValidEnvironment
import Yuta.Kernel_DeclarationInclusion

open Yuta.Typing (TypesWith Listed SmallTele)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
variable {d : Env} {g : Ctx}

open Yuta.Typing (InstsWith shiftMap)

theorem motiveForm {k f l} (u : family d k = .ok f) (sc : d.scoped = true)
    (idx : IndexTyped d [] f.indices) : TypeOf d g (motiveTy k f l) := by
  apply closedType (signature sc)
  have fix := familyLocal sc u
  simp only [familyScoped,Bool.and_eq_true] at fix
  rw [familyMotiveTele]
  apply Yuta.Typing.closeTele _ (SmallTele.sorts idx)
  refine ⟨_,.pi (.fam (Yuta.Typing.Ordered.found u) ?_) .univ⟩
  simpa only [Yuta.Typing.Ordered.decl,List.length_map] using
    Yuta.Typing.variables (R := Yuta.Typing.Listed) (d := asSig d) (g := []) (seen := []) fix.1 (by simp)

theorem movedMotive {k f m l} (sig : Signature d) (h : family d k = .ok f)
    (j : TypesWith Listed (asSig d) g m (motiveTy k f l)) (ex : Ctx) :
    TypesWith Listed (asSig d) (ex ++ g) (lift ex.length m) (motiveTy k f l) := by
  have v := substitution sig j (shiftMap _ ex)
  rw [sig.motive _ _ h,runShift] at v
  exact v

theorem growTyped {k f m l s} {fs : List Field} {bits out ps}
    (sig : Signature d) (h : family d k = .ok f) (j : TypesWith Listed (asSig d) g m (motiveTy k f l))
    (form : Formed d (Branch.ctx s ++ g))
    (p : Inst d (s.ctx ++ g) [] ps s.originals.reverse)
    (fix : scopedTel 0 (ps ++ fs.map (Field.binding k)) = true)
    (t : SmallTele (TypesWith Listed (asSig d)) ps.reverse (fs.map (Field.binding k)))
    (v : grow k m s fs bits = .ok out) :
    Formed d (out.ctx ++ g) ∧
    Inst d (out.ctx ++ g) [] (ps ++ fs.map (Field.binding k)) out.originals.reverse := by
  induction fs generalizing s ps bits with
  | nil =>
    cases bits with
    | cons => contradiction
    | nil => cases v; simpa using And.intro form p
  | cons a fs ih =>
    cases bits with
    | nil => contradiction
    | cons b bits =>
      let arg := a.binding k
      have u := substitution sig t.1 (InstsWith.reverseMap p)
      rw [runUniv,runPlug] at u
      obtain ⟨pre,fix'⟩ := scopedTel_append.mp fix
      simp only [Nat.zero_add,List.map_cons,scopedTel,Bool.and_eq_true] at fix'
      have next : ∀ ex modes, Formed d (ex ++ (s.ctx ++ g)) →
          (∃ mode, ex[ex.length-1]? = some (⟨mode,(s.arg arg).ty⟩ : Binder)) →
          grow k m (s.push ex modes) fs bits = .ok out →
          Formed d (out.ctx ++ g) ∧ Inst d (out.ctx ++ g) []
            (ps ++ (a::fs).map (Field.binding k)) out.originals.reverse := by
        intro ex modes w z q
        have z' := Yuta.Typing.moved pre p arg fix'.1 modes ex z
          (fun t => substitution sig t (shiftMap _ ex))
        have target := ih (s := s.push ex modes) (ps := ps ++ [arg]) (bits := bits)
          (by simpa [Branch.push] using w) z' (by simpa [arg] using fix)
          (by simpa [arg] using t.2) q
        simpa [arg] using target
      cases b with
      | false =>
        exact next [s.arg arg] [] (.cons form u) ⟨_,rfl⟩ v
      | true =>
        cases a with
        | stored => contradiction
        | child mode ix =>
          let x := s.arg ⟨mode,.fam k ix⟩
          have ux : TypesWith Listed (asSig d) (s.ctx ++ g) x.ty (.univ 0) := u
          have eq : x.ty = .fam k (ix.map (Yuta.Term.subst s.originals)) := by
            simp [x,Branch.arg,← runPlug]
          have y := weaken sig ux ⟨keep x.mode,x.ty⟩
          rw [eq,← runShift,runFam,runUniv,runShift] at y
          obtain ⟨_,hf,args,_⟩ := y.shape
          cases h.symm.trans hf
          have mm := movedMotive sig h j (⟨keep x.mode,x.ty⟩::s.ctx)
          have vx := Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig d) (g := ⟨keep x.mode,x.ty⟩::(s.ctx ++ g))
            (i := 0) (b := ⟨keep x.mode,x.ty⟩) rfl
          rw [show (Binder.mk (keep x.mode) x.ty).ty = x.ty from rfl,eq,← runShift,runFam,runShift] at vx
          rw [eq] at mm
          have why := useMotive mm args vx
          have hyp : TypesWith Listed (asSig d) (⟨keep x.mode,x.ty⟩::(s.ctx ++ g)) (s.ih m ix) (.univ l) := by
            simpa [Branch.ih,eq,List.map_map,Function.comp_def] using why
          exact next (x.descend (s.ih m ix)) [mode] (.cons (.cons form ux) hyp) ⟨_,rfl⟩ v

theorem schemaOf (sc : d.scoped = true) (reg : Registered d.families)
    (globals : ∀ a ∈ d.globals, TypeOf d [] a.binding.ty) : Schema d := by
  have sig := signature sc
  refine ⟨fun _ a mem => closedType sig (globals a mem),?_,?_,?_,?_,?_,?_⟩
  · intro g k f h
    obtain ⟨_,w,i,_⟩ := older reg h
    exact typedTel sig (typedIndices w i) ContextMap.empty
  · intro g k f h r mem
    obtain ⟨_,w,_,rows⟩ := older reg h
    exact typedTel sig (typedFields w h (rows r mem)).1 ContextMap.empty
  · intro g k f h r mem xs a
    obtain ⟨_,w,_,rows⟩ := older reg h
    have p := (typedFields w h (rows r mem)).2
    have m := InstsWith.maps (g := []) ContextMap.empty a
    exact ⟨0,.fam (Yuta.Typing.Ordered.found h) (by simpa [runPlug,Yuta.Typing.Ordered.decl] using atIndices sig h m p)⟩
  · intro g k f h l
    obtain ⟨_,w,i,_⟩ := older reg h
    exact motiveForm h sc (typedIndices w i)
  · intro g form k f h m l j r i atRow bits s scope
    have mem := List.mem_of_getElem? atRow
    obtain ⟨_,w,_,rows⟩ := older reg h
    obtain ⟨t,v⟩ := typedFields w h (rows r mem)
    rw [List.append_nil] at v
    have fix := familyLocal sc h
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at fix
    obtain ⟨ctx,p⟩ := growTyped (s := {}) (ps := []) (fs := r.fields) (bits := bits)
      sig h j form .nil (fix.2 r mem).2 t (built scope).1
    have a := atIndices sig h (InstsWith.reverseMap p) v
    rw [runPlug] at a
    have z := Yuta.Typing.Derivation.intro (conversion := true) (Yuta.Typing.Ordered.found h) atRow p
    rw [List.reverse_reverse] at z
    exact Yuta.Typing.FormedFor.close ctx (fun l r => .pi l r) ⟨_,useMotive (movedMotive sig h j s.ctx) a z⟩
  · intro g k f h m l j x ix a z
    obtain ⟨_,y⟩ := a
    obtain ⟨_,l,args,_⟩ := y.shape
    cases h.symm.trans l
    exact ⟨_,useMotive j args z⟩

structure Ready (d : Env) : Prop extends Basis d where
  schema : Schema d

theorem validSchema (ok : ValidEnv d) : Schema d :=
  schemaOf (scope_iff.mpr ok.scope) ok.families (globalTypes ok)

#print axioms validSchema

theorem auditedSchema (ok : d.audit true = .ok ()) : Schema d :=
  validSchema (auditSound ok)

theorem Ready.legacy (ok : d.audit true = .ok ()) : Ready d :=
  ⟨Basis.legacy ok,auditedSchema ok⟩

def decideType (ok : d.audit true = .ok ()) := verify (Basis.legacy ok) (auditedSchema ok)

theorem decideType_iff (ok : d.audit true = .ok ()) (g : Ctx) (t a : Expr) :
    decideType ok g t a = true ↔ Yuta.Typing.Formed (asSig d) g ∧ Yuta.Typing.TypeOf (asSig d) g a ∧
      Yuta.Typing.Types (asSig d) g t a :=
  verifyComplete (Basis.legacy ok) (auditedSchema ok) g t a

#print axioms auditedSchema
#print axioms decideType_iff
end Yuta.Decision.Total
