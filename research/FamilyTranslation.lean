import research.GlobalSubstitution
import research.TypedReduction

namespace Yuta.Metatheory.Delta
open Yuta.Term

variable {ds : Table} {key : String}

def cleanRow (ds : Table) (key : String) (row : Row) :=
  (∀ field ∈ row.fields, expand ds (field.binding key).ty = (field.binding key).ty) ∧
  row.result.map (expand ds) = row.result

def cleanFamily (ds : Table) (key : String) (f : Family) :=
  f.indices.map (expand ds) = f.indices ∧ ∀ row ∈ f.rows, cleanRow ds key row

theorem noGlobals {d g t a} (j : Judges d g t a) (h : d.globals = [])
    (ds : List (String × Expr)) : expand ds t = t := by
  induction j using Judges.rec
    (motive_2 := fun _ _ _ xs _ => xs.map (expand ds) = xs)
    (motive_3 := fun _ _ _ cs _ => (cs.map (fun x => x.2.2)).map (expand ds) =
      cs.map (fun x => x.2.2)) with
  | global e _ => simp [h] at e
  | elim _ routes arms _ _ _ _ l r w =>
    rw [caseBodies routes arms] at w
    rw [expand,l,r,w]
  | _ => simp_all only [expand,List.map_cons,List.map_nil,List.cons.injEq]

private theorem cleanArgs {d : Env} {g bs xs seen} (no : d.globals = []) (ds : Delta.Table)
    (a : Inst d g seen bs xs) : xs.map (expand ds) = xs := by
  induction bs generalizing seen xs with
  | nil => cases a; rfl
  | cons _ _ ih =>
    cases a with
    | cons j r => rw [List.map_cons,Delta.noGlobals j no,ih r]

private theorem cleanMember {fs} (reg : Registered fs) {k b f}
    (mem : (k,b,f) ∈ fs) (ds : Delta.Table) : Delta.cleanFamily ds k f := by
  induction fs with
  | nil => contradiction
  | cons z fs ih =>
    obtain ⟨key,q,F⟩ := z
    obtain ⟨old,_,e,_,no,i,rows⟩ := reg
    rcases List.mem_cons.mp mem with eq|m
    · cases eq
      constructor
      · suffices ∀ {g as}, IndexTyped e g as → as.map (expand ds) = as from this i
        intro g as h
        induction as generalizing g with
        | nil => rfl
        | cons a as rec => rw [List.map_cons,Delta.noGlobals h.1 no,rec h.2]
      · intro r member
        suffices ∀ {g fields}, RowTyped e k f r.result g fields →
            Delta.cleanRow ds k ⟨fields,r.result⟩ from this (rows r member)
        intro g fields h
        induction fields generalizing g with
        | nil => exact ⟨by simp,cleanArgs no ds h⟩
        | cons a as rec =>
          cases a with
          | stored b =>
            have t := rec h.2
            exact ⟨List.forall_mem_cons.mpr ⟨Delta.noGlobals h.1 no ds,t.1⟩,t.2⟩
          | child m ix =>
            have t := rec h.2
            refine ⟨List.forall_mem_cons.mpr ⟨?_,t.1⟩,t.2⟩
            simp [Field.binding,expand,cleanArgs no ds h.1]
    · exact ih old m

theorem cleanOfRegistered {d : Env} (reg : Registered d.families) {k f}
    (h : family d k = .ok f) (ds : Table) : cleanFamily ds k f := by
  unfold family at h
  split at h
  · rename_i b _ pair
    cases h
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp pair
    apply cleanMember reg (b := b)
    rw [eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
  · contradiction

theorem familyClean {d : Env} (ok : d.audit true = .ok ()) {key f}
    (found : family d key = .ok f) (ds : Table) : cleanFamily ds key f :=
  cleanOfRegistered (auditRegistered ok) found ds

#print axioms familyClean

def onBinding (ds : Table) (b : Binder) : Binder := ⟨b.mode,expand ds b.ty⟩

theorem translate {d : Env} (cl : Closed ds) (im : Images d ds)
    (sig : Signature {d with globals := []})
    (data : ∀ key f, family d key = .ok f → cleanFamily ds key f)
    {g t a} (j : Judges d g t a) :
    Judges {d with globals := []} (g.map (onBinding ds)) (expand ds t) (expand ds a) := by
  have fix : ∀ {key f}, cleanFamily ds key f → f.rows.map (SigMap.table ds).row = f.rows := by
    intro key f c
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro r mem
    obtain ⟨fields,res⟩ := c.2 r mem
    have flds : r.fields.map (SigMap.table ds).field = r.fields := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro x hx
      have k := fields x hx
      cases x with
      | stored b =>
        obtain ⟨m,a⟩ := b
        change expand ds a = a at k
        simp only [SigMap.field,SigMap.binder,SigMap.actTable,k,id_eq]
      | child m ix =>
        simpa [SigMap.field,Field.binding,expand,SigMap.table_eq] using k
    simp only [SigMap.row,flds,SigMap.table_eq,res,id_eq]
  have w : Sends d {d with globals := []} (fun _ => false) (.table ds) := by
    refine ⟨closedTable cl,?_,fun key f h => ⟨f,h,?_,(fix (data key f h)).symm⟩⟩
    · intro a i mem s h
      have k := im a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
      have z := substitution sig k (s := s) (h := h) (by intro i b v; simp at v)
      rw [SigMap.actTable]
      rw [← SigMap.actTable ds (.global _),SigMap.act,closedTable cl] at z
      exact z
    · rw [SigMap.table_eq]; exact (data key f h).1.symm
  have k := w.typed sig j (avoidsNone t)
  have e : (SigMap.table ds).binder = onBinding ds := by
    funext b; simp only [SigMap.binder,onBinding,SigMap.actTable]
  rwa [SigMap.actTable,SigMap.actTable,e] at k
#print axioms translate
end Yuta.Metatheory.Delta
