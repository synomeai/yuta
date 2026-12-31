import research.RegistryAudit
import Yuta.Kernel.Registered
import Yuta.Kernel.CanonicalHeads
import Yuta.Kernel.ComputeEnds
import Yuta.Kernel.Principal
import Yuta.Kernel.SchemaPreservation

/-! Translate the ordered signature after global definitions have been expanded. -/
namespace Yuta.Typing.Ordered
open Yuta.Term Yuta.Metatheory Expr

variable {fs : Entries} {k : String} {f : Family} {d : Env} {g : Ctx}

theorem insts (closed : d.globals = []) {seen bs xs} (j : Inst d g seen bs xs) :
    Insts (signature d.families) g seen bs xs := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons _ _ ih => cases j with | cons x r => exact .cons (types closed x) (ih r)

/-- Context formation uses only the term judgment over each suffix. -/
theorem formed_iff (ok : AgreeGlobals d) :
    Yuta.Metatheory.Formed d g ↔ Yuta.Typing.Formed (asSig d) g := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ j ih => exact .cons ih (typesOfAgreement ok j)
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ j ih => exact .cons ih (judges j)

theorem indices (closed : d.globals = []) {as} (h : IndexTyped d g as) :
    IndexTypes (signature d.families) g as := by
  induction as generalizing g with
  | nil => trivial
  | cons _ _ ih => exact ⟨types closed h.1,ih h.2⟩

/-- Only a recursive child's binder changes. Every earlier declaration and
each typed expression in a row is fixed by this change of name. -/
theorem row (closed : d.globals = []) (old : Declared (signature d.families))
    (fresh : d.families.lookup k = none) (ix : IndexTyped d [] f.indices)
    {res fields} (h : RowTyped d k f res [] fields) :
    RowTypes (signature d.families) f.indices res [] fields := by
  let θ : SigMap := {fam := fun x => if x = k then self else x}
  have keep : Keeps (signature d.families) θ := by
    refine ⟨rfl,fun x g a => ?_⟩
    have ne : x ≠ k := by
      rintro rfl
      change (table _).find _ = _ at a
      rw [find,fresh] at a
      cases a
    exact ite_eq_right ne
  have send := old.known.sends (e := signature d.families) keep (fun _ _ a => a) (fun _ _ a => a)
  have fixed := ((indexTele (indices closed ix)).sent send old.tidy keep).2
  suffices ∀ {gs ctx}, RowTyped d k f res ctx gs →
      RowTypes (signature d.families) f.indices res (ctx.map θ.binder) gs from this h
  intro gs ctx j
  induction gs generalizing ctx with
  | nil =>
    have z := Insts.sent send old.tidy keep (insts closed j)
    rwa [fixed] at z
  | cons a gs ih =>
    cases a with
    | stored b =>
      have rest := ih j.2
      have p := types closed j.1
      have z := send.typed old.tidy p
      rw [p.kept keep,SigMap.act] at z
      rw [List.map_cons,TypeOf.bound keep (show TypeOf _ _ b.ty from ⟨_,p⟩)] at rest
      exact ⟨z,rest⟩
    | child m xs =>
      have rest := ih j.2
      have p := insts closed j.1
      have z := Insts.sent send old.tidy keep p
      rw [fixed] at z
      have e : θ.binder ⟨m,.fam k xs⟩ = ⟨m,.fam self xs⟩ := by
        simp only [SigMap.binder,SigMap.act,p.kept keep,show θ.fam k = self by simp [θ]]
      rw [List.map_cons,e] at rest
      exact ⟨z,rest⟩

theorem uniformZero (f : Family) : uniform 0 f = true := by
  have fields (fs : List Field) (n : Nat) : uniformFields 0 n fs = true := by
    induction fs generalizing n with
    | nil => rfl
    | cons x _ ih => cases x <;> simp [uniformFields,paramVars,ih]
  simp [uniform,isParams,fields,paramVars]

theorem declared (reg : Registered fs) (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true)
    (fresh : fs.lookup self = none) : Declared (signature fs) := by
  induction fs with
  | nil => exact .nil
  | cons a fs ih =>
    obtain ⟨k,b,f⟩ := a
    obtain ⟨prev,new,d,rfl,closed,ix,rows⟩ := reg
    have ne : self ≠ k := by rintro rfl; simp at fresh
    have old := ih prev (Bool.and_eq_true _ _ |>.mp sc).2 (by
      simpa [List.lookup_cons,show (self == k) = false by simpa using ne] using fresh)
    refine Declared.data (f := decl k f) old ⟨Ne.symm ne,?_,rfl⟩ (uniformZero f)
      (Bool.and_eq_true _ _ |>.mp sc).1 trivial (indices closed ix) ?_
    · change (table _).find k = none
      rw [find,new]; rfl
    · exact fun r mem => row closed old new ix (rows r mem)

theorem auditDeclared {closed} (ok : d.audit closed = .ok ())
    (fresh : d.families.lookup self = none) : Declared (signature d.families) :=
  declared (auditRegistered ok) ((Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2) fresh

end Yuta.Typing.Ordered
