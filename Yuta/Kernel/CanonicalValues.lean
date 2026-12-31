import Yuta.Kernel.Unfold
import Yuta.Kernel.CanonicalHeads

/-! The normal form of a closed term. It is a value of its type, or it waits
for a constant without a body. Without such constants every closed term reaches
a value, and a family without constructors has no closed term. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Metatheory.Compute (settled headSettled)
open Yuta.Decision.Total (reaches)

/-- The term that decides the next step is the constant `k`. -/
inductive Waits (k : String) : Expr → Prop where
  | global : Waits k (.global k)
  | app : Waits k f → Waits k (.app f x)
  | split : Waits k x → Waits k (.split x m t)
  | elim : Waits k x → Waits k (.elim key p m bs x)

variable {d : Sig} {g : Ctx} {t a : Expr}

theorem Waits.notNormal {k} (w : Waits k t) : normal t ≠ true := by
  induction w <;> simp_all [normal]

variable {R : Resolution}

/-- `elim` always fires on a constructor of its own family. -/
theorem fires {key p m bs j xs n Ps ps} {rs : List Row} {row : Row} (routes : p.length = rs.length) (arms : bs.length = rs.length)
    (ms : ArmsWith R d g n Ps key ps m (rs.zipIdx.zip (p.zip bs))) (tag : rs[j]? = some row)
    (args : InstsWith R d g [] (row.fields.map (Field.binding key)) xs) : step (.elim key p m bs (.intro key j xs)) ≠ none := by
  have lt := (List.getElem?_eq_some_iff.mp tag).choose
  have arm := List.getElem?_eq_getElem (arms ▸ lt)
  have route := List.getElem?_eq_getElem (routes ▸ lt)
  have z : rs.zipIdx[j]? = some (row,j) := by simp [tag]
  obtain ⟨_,scope,_⟩ := selected ms (List.mem_of_getElem? (zipAt z (zipAt route arm)))
  rw [dispatch arm route ((scopeOK scope).2.1.trans (by simpa using (instLength args).symm))]
  exact Option.some_ne_none _

theorem valueOr (j : TypesWith R d g t a) (n : settled t = true) (e : g = []) :
    ValueWith R d a t ∨ ∃ k, Waits k t ∧ ∃ c, R d k c := by
  induction j using Types.induct (motive_2 := fun _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | var h => subst e; simp at h
  | global h => exact .inr ⟨_,.global,_,h⟩
  | univ => exact .inl (.univ (.refl _))
  | pi => exact .inl (.pi (.refl _))
  | sigma => exact .inl (.sigma (.refl _))
  | fam => exact .inl (.fam (.refl _))
  | lam _ h => subst e; exact .inl (.lam h (.refl _))
  | pack _ v i => subst e; exact .inl (.pack v i (.refl _))
  | intro f r i => subst e; exact .inl (.intro f r i (.refl _))
  | conv _ v ih => exact (ih n e).imp_left (·.convert v)
  | app _ v _ ih =>
    have stuck := headSettled _ n
    simp only [settled,Bool.and_eq_true] at n
    rcases ih n.1.2 e with w | ⟨k,w,h⟩
    · obtain ⟨_,_,rfl,_⟩ := (w.convert v).function
      simp [step] at stuck
    · exact .inr ⟨k,.app w,h⟩
  | split _ v _ _ ih =>
    have stuck := headSettled _ n
    simp only [settled,Bool.and_eq_true] at n
    rcases ih n.1.1.2 e with w | ⟨k,w,h⟩
    · obtain ⟨_,_,_,rfl,_⟩ := (w.convert v).pair
      simp [step] at stuck
    · exact .inr ⟨k,.split w,h⟩
  | elim found routes arms _ v _ _ _ ms ih _ _ =>
    have stuck := headSettled _ n
    simp only [settled,Bool.and_eq_true] at n
    rcases ih n.2 e with w | ⟨k,w,h⟩
    · obtain ⟨_,_,_,_,rfl,f,tag,args,_⟩ := (w.convert v).data
      subst e
      cases found.symm.trans f
      exact absurd stuck (fires routes arms ms tag args)
    · exact .inr ⟨k,.elim w,h⟩
  | _ => trivial

/-- Every closed term reaches a value, or a term that waits for a hole. -/
theorem Declared.value (D : Declared d) (j : Types d [] t a) :
    ∃ u, Star t u ∧ (Value d a u ∨ ∃ k, Waits k u ∧ (d.hole? k).isSome = true) := by
  obtain ⟨p,s⟩ := reaches (strong D .nil j)
  exact ⟨_,p,(valueOr (multiType D.tidy j p) s rfl).imp_right fun ⟨k,w,h⟩ =>
    ⟨k,w,Option.isSome_iff_exists.mpr h⟩⟩

theorem Declared.canonical (D : Declared d) (full : d.holes = []) (j : Types d [] t a) : ∃ u, Star t u ∧ Value d a u := by
  obtain ⟨u,p,v | ⟨k,_,h⟩⟩ := D.value j
  · exact ⟨u,p,v⟩
  · simp [Sig.hole?,full] at h

/-- Without holes, a family without constructors has no closed term. -/
theorem Declared.consistent (D : Declared d) (full : d.holes = []) {key f xs} (found : d.find key = some f)
    (none : f.shape.rows = []) : ¬ Types d [] t (.fam key xs) := by
  intro j
  obtain ⟨_,_,v⟩ := D.canonical full j
  obtain ⟨_,_,_,_,_,h,r,_⟩ := v.data
  cases found.symm.trans h
  simp [none] at r

#print axioms Declared.value
end Yuta.Typing
