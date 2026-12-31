import Yuta.Kernel.DataRules
import Yuta.Kernel.TelescopeSchema
import Yuta.Kernel.Realization

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Typing
open Yuta.Term
open Yuta.Metatheory hiding avoids
open Yuta.Decision.Total (avoids earlier)

variable {D : Sig} {R : Resolution} {g : Ctx} {k : String} {f : Decl}

/-- Removing a declaration preserves typing when the term avoids its name
and resolution of globals is unchanged. No freshness assumption is needed. -/
theorem forgetData (globals : ∀ l c, R (D.data f) l c → R D l c) {t a}
    (j : TypesWith R (D.data f) g t a) (ok : avoids f.name t = true) : TypesWith R D g t a := by
  refine Ordered.resolveOn (fun _ l c h => .global (globals l c h)) j ?_
  intro l u h ne
  rcases Table.findCons h with ⟨rfl,_⟩ | ⟨_,same⟩
  · exact ok
  · exact (ne same).elim

theorem forgetDataArgs (globals : ∀ l c, R (D.data f) l c → R D l c) {seen bs xs}
    (a : InstsWith R (D.data f) g seen bs xs) (h : earlier f.name xs = true) :
    InstsWith R D g seen bs xs := by
  induction bs generalizing seen xs with
  | nil => cases a; exact .nil
  | cons _ _ ih =>
    cases a with
    | cons j r =>
      simp only [earlier,List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at h
      exact .cons (forgetData globals j h.1) (ih r h.2)

theorem noForward {t a} (fresh : D.find k = none) (j : TypesWith R D g t a) : avoids k t = true := by
  have ne : ∀ {l f}, D.find l = some f → (k != l) = true := by
    intro l f h; apply bne_iff_ne.mpr; rintro rfl; rw [fresh] at h; contradiction
  induction j using Types.induct
    (motive_2 := fun _ _ _ xs _ => earlier k xs = true)
    (motive_3 := fun _ _ _ _ _ _ cs _ => earlier k (cs.map fun z => z.2.2) = true) with
  | fam h _ r | intro h _ _ r => simpa [earlier,avoids,ne h] using r
  | elim h routes arms _ _ _ _ _ _ r l w =>
    rw [caseBodies routes arms] at w
    rw [avoids,ne h,l,r]
    simpa only [earlier,Bool.true_and,Bool.and_true] using w
  | _ => simp_all only [earlier,avoids,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true] <;> grind

end Yuta.Typing

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

def pushFamily (d : Env) (k : String) (b : Bool) (f : Family) : Env :=
  { d with families := (k,b,f)::d.families, data := if b then k::d.data else d.data }

/-- A temporary signature for the types of child variables only. -/
def header (d : Env) (k : String) (f : Family) := pushFamily d k false ⟨f.indices,[]⟩

variable {d : Env} {g : Ctx} {k : String} {f : Family}

theorem headerLookup (d k f) : family (header d k f) k = .ok ⟨f.indices,[]⟩ := by
  simp [family,header,pushFamily,Pure.pure,Except.pure]

open Yuta.Typing.Ordered (decl)

theorem forgetHeader {t a} (j : TypesWith Listed (asSig (header d k f)) g t a) :
    avoids k t = true → TypesWith Listed (asSig d) g t a :=
  Yuta.Typing.forgetData (D := asSig d) (R := Listed) (f := decl k ⟨f.indices,[]⟩) (fun _ _ => id) j

theorem forgetArgs {seen bs xs} (a : Inst (header d k f) g seen bs xs)
    (h : earlier k xs = true) : Inst d g seen bs xs :=
  Yuta.Typing.forgetDataArgs (D := asSig d) (R := Listed) (f := decl k ⟨f.indices,[]⟩) (fun _ _ => id) a h

#print axioms forgetHeader
theorem distinctKey (fresh : d.families.lookup k = none) {l a} (h : family d l = .ok a) :
    (k != l) = true := by
  apply bne_iff_ne.mpr
  rintro rfl
  simp [family,fresh,throw,throwThe] at h

-- Fresh names cannot occur in the syntax of an older derivation, even when
-- its context mentions the family through a direct child variable.
theorem noForward (fresh : d.families.lookup k = none) {t a}
    (j : TypesWith Listed (asSig d) g t a) : avoids k t = true := by
  apply Yuta.Typing.noForward _ j
  change (Yuta.Typing.Ordered.table d.families).find k = none
  rw [Yuta.Typing.Ordered.find,fresh]; rfl

theorem freshArgs (fresh : d.families.lookup k = none) {seen bs xs}
    (a : Inst d g seen bs xs) : earlier k xs = true := by
  rw [earlier,List.all_eq_true]
  intro flag h
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,j⟩ := Yuta.Typing.instHas a x mem
  exact noForward fresh j

#print axioms noForward

end Yuta.Decision.Total
