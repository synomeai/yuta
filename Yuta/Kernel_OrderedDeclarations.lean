import Yuta.Kernel_RegistryAudit
import Yuta.Kernel_Registered
import Yuta.Kernel_CanonicalHeads
import Yuta.Kernel_ComputeEnds
import Yuta.Kernel_Principal
import Yuta.Kernel_SchemaPreservation

/-! Translate the ordered signature after global definitions have been expanded. -/
namespace Yuta.Typing.Ordered
open Yuta.Term Yuta.Metatheory Expr

variable {fs : Entries} {k : String} {f : Family} {d : Env} {g : Ctx}

theorem _root_.Yuta.Typing.InstsWith.resolve {D : Sig} {R S : Resolution}
    {seen bs xs} (j : InstsWith R D g seen bs xs)
    (send : ∀ {t a}, TypesWith R D g t a → TypesWith S D g t a) :
    InstsWith S D g seen bs xs := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons _ _ ih => cases j with | cons x r => exact .cons (send x) (ih r)

/-- Only a recursive child's binder changes. Every earlier declaration and
each typed expression in a row is fixed by this change of name. -/
theorem row {D : Sig} {as res fields} (ok : Coherent D) (old : Declared D)
    (fresh : D.find k = none) (ix : IndexTypes D [] as)
    (h : RowTypesWith Listed D k as res [] fields) : RowTypes D as res [] fields := by
  let θ : SigMap := {fam := fun x => if x = k then self else x}
  have keep : Keeps D θ := by
    refine ⟨rfl,fun x g a => ?_⟩
    have ne : x ≠ k := by rintro rfl; rw [fresh] at a; contradiction
    exact ite_eq_right ne
  have send := old.known.sends (e := D) keep (fun _ _ a => a) (fun _ _ a => a)
  have fixed := ((indexTele ix).sent send old.tidy keep).2
  suffices ∀ {gs ctx}, RowTypesWith Listed D k as res ctx gs →
      RowTypes D as res (ctx.map θ.binder) gs from this h
  intro gs ctx j
  induction gs generalizing ctx with
  | nil =>
    have z := Insts.sent send old.tidy keep (j.resolve (selectedOfCoherent ok))
    rwa [fixed] at z
  | cons a gs ih =>
    cases a with
    | stored b =>
      have rest := ih j.2
      have p := selectedOfCoherent ok j.1
      have z := send.typed old.tidy p
      rw [p.kept keep,SigMap.act] at z
      rw [List.map_cons,TypeOf.bound keep (show TypeOf _ _ b.ty from ⟨_,p⟩)] at rest
      exact ⟨z,rest⟩
    | child m xs =>
      have rest := ih j.2
      have p := j.1.resolve (selectedOfCoherent ok)
      have z := Insts.sent send old.tidy keep p
      rw [fixed] at z
      have e : θ.binder ⟨m,.fam k xs⟩ = ⟨m,.fam self xs⟩ := by
        simp only [SigMap.binder,SigMap.act,Insts.kept keep p,show θ.fam k = self by simp [θ]]
      rw [List.map_cons,e] at rest
      exact ⟨z,rest⟩

theorem declared (reg : Registered fs) (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true)
    (fresh : fs.lookup self = none) : Declared (signature fs) := by
  induction fs with
  | nil => exact .nil
  | cons a fs ih =>
    obtain ⟨k,b,f⟩ := a
    obtain ⟨prev,new,ix,rows⟩ := reg
    have ne : self ≠ k := by rintro rfl; simp at fresh
    have old := ih prev (Bool.and_eq_true _ _ |>.mp sc).2 (by
      simpa [List.lookup_cons,show (self == k) = false by simpa using ne] using fresh)
    have ok : Coherent (signature fs) := by simp [Coherent,Listed,signature]
    have freshKey : (signature fs).find k = none := by
      change (table fs).find k = none
      rw [find,new]; rfl
    rw [resolution_eq_iff.mpr ok] at ix
    exact Declared.data (f := decl k f) old ⟨Ne.symm ne,freshKey,rfl⟩ (uniformZero f)
      (Bool.and_eq_true _ _ |>.mp sc).1 trivial ix (fun r mem => row ok old freshKey ix (rows r mem))

theorem auditDeclared {closed} (ok : d.audit closed = .ok ())
    (fresh : d.families.lookup self = none) : Declared (signature d.families) :=
  declared (auditRegistered ok) ((Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2) fresh

end Yuta.Typing.Ordered
