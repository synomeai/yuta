import Yuta.Kernel.UK3.GlobalProof
import Yuta.Kernel.UK3.Expansion
import Yuta.Kernel.UK3.Unique

namespace UK3.Delta
open UK2

variable {ds : Table} {key : String}

def cleanRow (ds : Table) (key : String) (row : Row) :=
  (∀ field ∈ row.fields, expand ds (field.binding key).ty = (field.binding key).ty) ∧
  row.result.map (expand ds) = row.result

def cleanFamily (ds : Table) (key : String) (f : Family) :=
  f.indices.map (expand ds) = f.indices ∧ ∀ row ∈ f.rows, cleanRow ds key row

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
end UK3.Delta
