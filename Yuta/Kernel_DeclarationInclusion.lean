import Yuta.Kernel_EnvironmentInference

open Yuta.Typing (TypesWith Listed TelescopeFor SmallTele TeleFor)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
variable {d e : Env} {g : Ctx}

structure Includes (d e : Env) : Prop where
  fam : ∀ k f, family d k = .ok f → family e k = .ok f
  glob : ∀ a ∈ d.globals, a ∈ e.globals

theorem Includes.judge (w : Includes d e) {t a} (j : TypesWith Listed (asSig d) g t a) : TypesWith Listed (asSig e) g t a := by
  refine Yuta.Typing.Ordered.resolveWith ?_ ?_ j
  · intro k f h
    obtain ⟨_,z,rfl⟩ := Yuta.Typing.Ordered.sourceFamily h
    exact Yuta.Typing.Ordered.found (w.fam _ _ z)
  · rintro g k c ⟨m,n⟩
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    exact Yuta.Typing.Derivation.global (c := Yuta.Typing.Ordered.asConst x)
      ⟨List.mem_map.mpr ⟨x,w.glob x h,rfl⟩,n⟩

theorem Includes.args (w : Includes d e) {s bs xs} (a : Inst d g s bs xs) :
    Inst e g s bs xs := by
  induction bs generalizing s xs with
  | nil => cases a; exact .nil
  | cons _ _ ih => cases a with | cons j r => exact .cons (w.judge j) (ih r)

theorem closedType (sig : Signature d) {a} (h : TypeOf d [] a) : TypeOf d g a := by
  obtain ⟨l,j⟩ := h
  have z : Maps d Expr.var [] g := ContextMap.empty
  exact ⟨l,by simpa [idRun,id_eq] using substitution sig j z⟩

theorem globalTypes (valid : ValidEnv d) : ∀ a ∈ d.globals, TypeOf d [] a.binding.ty := by
  suffices aux : ∀ es, Definitions {d with globals := []} es → es ⊆ d.globals →
      ∀ a ∈ es, TypeOf d [] a.binding.ty from aux _ valid.globals (fun _ p => p)
  intro es defs
  induction defs with
  | empty => simp
  | @define es e body _ _ _ ty _ _ _ ih =>
    intro sub a mem
    have tail : es ⊆ d.globals := fun _ h => sub (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp mem with rfl | m
    · have inc : Includes {d with globals := es} d := ⟨fun _ _ h => h,fun _ h => tail h⟩
      obtain ⟨l,j⟩ := ty
      exact ⟨l,inc.judge j⟩
    · exact ih tail a m

theorem older {k f} (reg : Registered d.families) (h : family d k = .ok f) :
    ∃ e, Includes e d ∧ IndexTyped e [] f.indices ∧
      ∀ r ∈ f.rows, RowTyped e k f r.result [] r.fields := by
  obtain ⟨b,l⟩ := Yuta.Typing.Ordered.family_iff.mp h
  suffices ∃ fs, (∀ j z, List.lookup j fs = some z → d.families.lookup j = some z) ∧
      IndexTyped {families := fs} [] f.indices ∧
      ∀ r ∈ f.rows, RowTyped {families := fs} k f r.result [] r.fields by
    obtain ⟨fs,keep,i,rows⟩ := this
    refine ⟨{families := fs},⟨?_,by simp⟩,i,rows⟩
    intro j u w
    obtain ⟨t,v⟩ := Yuta.Typing.Ordered.family_iff.mp w
    exact Yuta.Typing.Ordered.family_iff.mpr ⟨t,keep _ _ v⟩
  clear h
  generalize d.families = xs at *
  induction xs with
  | nil => contradiction
  | cons z fs ih =>
    obtain ⟨key,c,t⟩ := z
    obtain ⟨prev,free,idx,rows⟩ := reg
    have keep : ∀ j v, fs.lookup j = some v → ((key,c,t)::fs).lookup j = some v := by
      intro j v eq
      have ne : j ≠ key := by rintro rfl; rw [free] at eq; contradiction
      simp [List.lookup_cons,show (j == key) = false by simp [ne],eq]
    rw [List.lookup_cons] at l
    split at l
    · rename_i e
      cases eq_of_beq e
      cases l
      exact ⟨fs,keep,idx,rows⟩
    · obtain ⟨ys,w,i,j⟩ := ih prev l
      exact ⟨ys,fun _ _ p => keep _ _ (w _ _ p),i,j⟩

theorem atIndices (sig : Signature d) {k f s h xs} (u : family d k = .ok f)
    (w : Maps d s g h) (j : Inst d g [] (f.indices.map Binder.index) xs) :
    Inst d h [] (f.indices.map Binder.index) (xs.map (run s)) := by
  have l := Yuta.Typing.InstsWith.along (s := s) (fun t => substitution sig t w) j
  simp only [List.length_nil,raises,sig.indices _ _ u] at l
  exact l

theorem typedIndices (w : Includes e d) {as} (i : IndexTyped e g as) :
    IndexTyped d g as :=
  Yuta.Typing.TeleFor.mono i fun j => w.judge j

theorem typedFields (w : Includes e d) {k f fs xs} (u : family d k = .ok f)
    (i : RowTyped e k f xs g fs) :
    SmallTele (TypesWith Listed (asSig d)) g (fs.map (Field.binding k)) ∧
      Inst d ((fs.map (Field.binding k)).reverse ++ g) [] (f.indices.map Binder.index) xs := by
  induction fs generalizing g with
  | nil => exact ⟨trivial,w.args i⟩
  | cons a fs ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,SmallTele,TeleFor]
    cases a with
    | stored b => exact ⟨⟨w.judge i.1,(ih i.2).1⟩,(ih i.2).2⟩
    | child b ix => exact ⟨⟨.fam (Yuta.Typing.Ordered.found u) (w.args i.1),(ih i.2).1⟩,(ih i.2).2⟩

theorem typedTel (sig : Signature d) {h ys bs} (i : SmallTele (TypesWith Listed (asSig d)) g bs) (w : Maps d (plug ys) g h) :
    TelescopeFor (TypesWith Listed (asSig d) h) ys bs :=
  (SmallTele.sorts i).scope (Sends.unit sig).links sig.tidy w

theorem useMotive {k f m l ix x} (j : TypesWith Listed (asSig d) g m (motiveTy k f l))
    (i : Inst d g [] (f.indices.map Binder.index) ix) (z : TypesWith Listed (asSig d) g x (.fam k ix)) :
    TypesWith Listed (asSig d) g (apps m (ix ++ [x])) (.univ l) := by
  rw [familyMotiveTele] at j
  have p := useTele (k := .many) (a := .pi .many .index
    (.fam k ((List.range f.indices.length).reverse.map Expr.var)) (.univ l)) (t := m) i
    (by rw [runEmpty]; exact j)
  rw [List.append_nil,← runPlug,runPi,runFam,runUniv,runPlug,
    indexVars ix _ (by simpa using Yuta.Typing.instLength i)] at p
  have t := Yuta.Typing.Derivation.app (conversion := true) p (.refl _) (x := x) (.cons (by simpa using z) .nil)
  simpa [apps,← runPlug] using t

end Yuta.Decision.Total
