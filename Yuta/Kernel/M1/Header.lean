import Yuta.Kernel.M1.Foundation
namespace M1.Total
open UK2 UK3

def pushFamily (d : Env) (k : String) (b : Bool) (f : Family) : Env :=
  { d with families := (k,b,f)::d.families, data := if b then k::d.data else d.data }

/-- A temporary signature for the types of child variables only. -/
def header (d : Env) (k : String) (f : Family) := pushFamily d k false ⟨f.indices,[]⟩

variable {d : Env} {g : Ctx} {k : String} {f : Family}

theorem headerLookup (d k f) : family (header d k f) k = .ok ⟨f.indices,[]⟩ := by
  simp [family,header,pushFamily,Pure.pure,Except.pure]

theorem familyStep (v : Foundation d) (no : d.globals = [])
    (fresh : d.families.lookup k = none) (b : Bool)
    (sc : familyScoped k f = true) (i : IndexTyped d [] f.indices)
    (rs : ∀ r ∈ f.rows, RowTyped d k f r.result [] r.fields) :
    Foundation (pushFamily d k b f) := by
  apply ofRegistry (d := pushFamily d k b f) no
  · exact ⟨v.reg,fresh,d,rfl,no,i,rs⟩
  · simpa [Env.scoped,pushFamily,sc] using v.scopeOK

theorem headerSafe (v : Foundation d) (no : d.globals = [])
    (fresh : d.families.lookup k = none)
    (sc : familyScoped k f = true) (i : IndexTyped d [] f.indices) :
    Foundation (header d k f) := by
  apply familyStep (f := ⟨f.indices,[]⟩) v no fresh false _ i (by simp)
  simp only [familyScoped,Bool.and_eq_true] at sc ⊢
  exact ⟨sc.1,rfl⟩

-- An unfinished family cannot be named inside a stored type, index or method.
def avoids (k : String) : Expr → Bool
  | .univ _ | .var _ | .global _ => true
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => avoids k a && avoids k t
  | .pack a x y | .split a x y => avoids k a && avoids k x && avoids k y
  | .fam l xs | .intro l _ xs => k != l && (xs.map (avoids k)).all id
  | .elim l _ m bs x => k != l && avoids k m && (bs.map (avoids k)).all id && avoids k x

def earlier (k : String) (xs : List Expr) := (xs.map (avoids k)).all id

private theorem back {l a} (h : family (header d k f) l = .ok a) (ne : (k != l) = true) :
    family d l = .ok a := by
  have z : (l == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp ne))
  simpa [family,header,pushFamily,List.lookup_cons,z] using h

theorem forgetHeader {t a} (j : Judges (header d k f) g t a) :
    avoids k t = true → Judges d g t a := by
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => earlier k xs = true → Inst d g seen bs xs)
    (motive_3 := fun g l m cs _ =>
      (∀ z ∈ cs, avoids k z.2.2 = true) → Methods d g l m cs) with
  | var h => exact fun _ => .var h
  | global h eq => exact fun _ => .global h eq
  | univ => exact fun _ => .univ
  | pi _ _ l r | sigma _ _ l r | lam _ _ l r =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨u,v⟩
    first | exact .pi (l u) (r v) | exact .sigma (l u) (r v) | exact .lam (l u) (r v)
  | app _ v _ l r =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨a,b⟩
    exact .app (l a) v (r (by simp [earlier,b]))
  | pack _ v _ l r =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨⟨a,b⟩,c⟩
    exact .pack (l a) v (r (by simp [earlier,b,c]))
  | split _ v _ _ x m e =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨⟨a,b⟩,c⟩
    exact .split (x a) v (m b) (e c)
  | fam h _ r =>
    simp only [avoids,Bool.and_eq_true]
    exact fun z => .fam (back h z.1) (r z.2)
  | intro h i _ r =>
    simp only [avoids,Bool.and_eq_true]
    exact fun z => .intro (back h z.1) i (r z.2)
  | elim h l r _ _ v _ m x a =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨⟨⟨n,p⟩,q⟩,z⟩
    refine .elim (back h n) l r (m p) (x z) v (a ?_)
    intro y mem
    exact List.all_eq_true.mp q _ (List.mem_map_of_mem (List.of_mem_zip (List.of_mem_zip mem).2).2)
  | conv _ v r => exact fun h => .conv (r h) v
  | nil => exact .nil
  | cons _ _ l r h =>
    simp only [earlier,List.map_cons,List.all_cons,Bool.and_eq_true,id_eq] at *
    exact .cons (l h.1) (r h.2)
  | empty => exact .empty
  | branch h _ _ l r =>
    rename_i z
    exact .branch h (l (z _ (List.mem_cons_self ..))) (r fun _ m => z _ (List.mem_cons_of_mem _ m))

theorem forgetArgs {seen bs xs} (a : Inst (header d k f) g seen bs xs)
    (h : earlier k xs = true) : Inst d g seen bs xs := by
  induction bs generalizing seen xs with
  | nil => cases a; exact .nil
  | cons _ _ ih =>
    cases a with
    | cons j r =>
      simp only [earlier,List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at h
      exact .cons (forgetHeader j h.1) (ih r h.2)

#print axioms forgetHeader
end M1.Total

namespace M1.Total
open UK2 UK3
variable {d : Env} {g : Ctx} {k : String} {f : Family}

theorem distinctKey (fresh : d.families.lookup k = none) {l a} (h : family d l = .ok a) :
    (k != l) = true := by
  apply bne_iff_ne.mpr
  rintro rfl
  simp [family,fresh,throw,throwThe] at h

theorem headerIncludes (fresh : d.families.lookup k = none) : Includes d (header d k f) := by
  refine ⟨?_,fun _ h => h⟩
  intro l a h
  have ne := beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp (distinctKey fresh h)))
  simpa [family,header,pushFamily,List.lookup_cons,ne] using h

-- Fresh names cannot occur in the syntax of an older derivation, even when
-- its context mentions the family through a direct child variable.
theorem noForward (fresh : d.families.lookup k = none) {t a}
    (j : Judges d g t a) : avoids k t = true := by
  induction j using Judges.rec
    (motive_2 := fun _ _ _ xs _ => earlier k xs = true)
    (motive_3 := fun _ _ _ cs _ => earlier k (cs.map (fun x => x.2.2)) = true) with
  | fam h _ r | intro h _ _ r => simpa [earlier,avoids,distinctKey fresh h] using r
  | elim h routes arms _ _ _ _ l r w =>
    have cut : ∀ (rs : List (Row × Nat)) (p : Routes) (bs : List Expr),
        rs.length = bs.length → p.length = bs.length →
        ((rs.zip (p.zip bs)).map (fun x => x.2.2)) = bs := by
      intro rs
      induction rs with
      | nil => intros p bs h _; cases bs <;> simp_all
      | cons x xs ih =>
        intro p bs h z
        cases p <;> cases bs <;> simp_all
    rw [cut _ _ _ (by simpa using arms.symm) (routes.trans arms.symm)] at w
    rw [avoids,distinctKey fresh h,l,r]
    simpa only [earlier,Bool.true_and,Bool.and_true] using w
  | _ => simp_all only [earlier,avoids,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true] <;> grind

theorem freshArgs (fresh : d.families.lookup k = none) {seen bs xs}
    (a : Inst d g seen bs xs) : earlier k xs = true := by
  induction bs generalizing seen xs with
  | nil => cases a; rfl
  | cons _ _ ih =>
    cases a with
    | cons j r => simp only [earlier,List.map_cons,List.all_cons,id_eq,noForward fresh j,Bool.true_and]; exact ih r

#print axioms noForward
end M1.Total
