import Yuta.Kernel.Parameters.Unfold
import Yuta.Kernel.UK3.Canonical

/-! The normal form of a closed term. It is a value of its type, or it waits
for a constant without a body. Without such constants every closed term reaches
a value, and a family without constructors has no closed term. -/
namespace Param
open UK2 UK3 Expr
open UK3.Compute (settled headSettled)
open M1.Total (reaches)


/-- The term that decides the next step is the constant `k`. -/
inductive Waits (k : String) : Expr → Prop where
  | global : Waits k (.global k)
  | app : Waits k f → Waits k (.app f x)
  | split : Waits k x → Waits k (.split x m t)
  | elim : Waits k x → Waits k (.elim key p m bs x)

variable {d : Sig} {g : Ctx} {t a : Expr}

/-- A closed value and its type, which is recorded up to conversion. -/
inductive Value (d : Sig) (T : Expr) : Expr → Prop where
  | univ : Join (.univ (l+1)) T → Value d T (.univ l)
  | pi : Join (.univ l) T → Value d T (.pi k m A B)
  | sigma : Join (.univ l) T → Value d T (.sigma m n A B)
  | fam : Join (.univ 0) T → Value d T (.fam key xs)
  | lam : Types d [⟨m,A⟩] e B → Join (.pi k m A B) T → Value d T (.lam k m A e)
  | pack : Join S (.sigma m n A B) → Insts d [] [] [⟨m,A⟩,⟨n,B⟩] [x,y] → Join S T → Value d T (.pack S x y)
  | intro : d.find key = some f → f.shape.rows[j]? = some row → Insts d [] [] (row.fields.map (Field.binding key)) xs →
      Join (.fam key (row.result.map (UK2.subst xs.reverse))) T → Value d T (.intro key j xs)

theorem Value.convert (v : Value d a t) (p : Join a b) : Value d b t := by
  cases v with
  | univ h => exact .univ (h.trans p)
  | pi h => exact .pi (h.trans p)
  | sigma h => exact .sigma (h.trans p)
  | fam h => exact .fam (h.trans p)
  | lam j h => exact .lam j (h.trans p)
  | pack s i h => exact .pack s i (h.trans p)
  | intro f r i h => exact .intro f r i (h.trans p)

open Canonical (Join.head) in
theorem Value.function {k m A B} (v : Value d (.pi k m A B) t) : ∃ C e, t = .lam k m C e := by
  cases v with
  | lam j h => obtain ⟨rfl,rfl,_⟩ := h.pi; exact ⟨_,_,rfl⟩
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

open Canonical (Join.head) in
theorem Value.pair {m n A B} (v : Value d (.sigma m n A B) t) : ∃ S x y, t = .pack S x y := by
  cases v with
  | pack => exact ⟨_,_,_,rfl⟩
  | _ => rename_i h; cases Join.head h rfl rfl

open Canonical (Join.head) in
theorem Value.data {key ix} (v : Value d (.fam key ix) t) : ∃ f j row xs, t = .intro key j xs ∧ d.find key = some f ∧
    f.shape.rows[j]? = some row ∧ Insts d [] [] (row.fields.map (Field.binding key)) xs ∧
    Join (.fam key (row.result.map (UK2.subst xs.reverse))) (.fam key ix) := by
  cases v with
  | intro f r i h => cases Join.head h rfl rfl; exact ⟨_,_,_,_,rfl,f,r,i,h⟩
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

/-- `elim` always fires on a constructor of its own family. -/
theorem fires {key p m bs j xs n Ps ps} {rs : List Row} {row : Row} (routes : p.length = rs.length) (arms : bs.length = rs.length)
    (ms : Arms d g n Ps key ps m (rs.zipIdx.zip (p.zip bs))) (tag : rs[j]? = some row)
    (args : Insts d g [] (row.fields.map (Field.binding key)) xs) : step (.elim key p m bs (.intro key j xs)) ≠ none := by
  have lt := (List.getElem?_eq_some_iff.mp tag).choose
  have arm := List.getElem?_eq_getElem (arms ▸ lt)
  have route := List.getElem?_eq_getElem (routes ▸ lt)
  have z : rs.zipIdx[j]? = some (row,j) := by simp [tag]
  obtain ⟨_,scope,_⟩ := selected ms (List.mem_of_getElem? (zipAt z (zipAt route arm)))
  rw [dispatch arm route ((scopeOK scope).2.1.trans (by simpa using (instLength args).symm))]
  exact Option.some_ne_none _

theorem valueOr (j : Types d g t a) (n : settled t = true) (e : g = []) :
    Value d a t ∨ ∃ k, Waits k t ∧ (d.hole? k).isSome = true := by
  induction j using Types.rec (motive_2 := fun _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | var h => subst e; simp at h
  | global h => exact .inr ⟨_,.global,by rw [h]; rfl⟩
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
    · obtain ⟨_,_,rfl⟩ := (w.convert v).function
      simp [step] at stuck
    · exact .inr ⟨k,.app w,h⟩
  | split _ v _ _ ih =>
    have stuck := headSettled _ n
    simp only [settled,Bool.and_eq_true] at n
    rcases ih n.1.1.2 e with w | ⟨k,w,h⟩
    · obtain ⟨_,_,_,rfl⟩ := (w.convert v).pair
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
  exact ⟨_,p,valueOr (multiType D.tidy j p) s rfl⟩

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

/-- The same for what the checker accepts, with bodies in the column. -/
theorem Built.consistent {c : Column} (h : Built c) (full : ∀ s ∈ c.slots, s.body.isSome = true) {key f xs t}
    (found : c.sig.find key = some f) (none : f.shape.rows = []) : ¬ RequestOK c ⟨[],.fam key xs⟩ t := by
  have holes : c.sig.holes = [] := by
    clear found
    induction h with
    | nil => rfl
    | @push c i h ok ih =>
      cases i with
      | data a => exact ih full
      | const s =>
        have rest := ih fun a m => full a (List.mem_cons_of_mem _ m)
        have here := full _ (List.mem_cons_self ..)
        simp only [Column.push,here,ite_true]; exact rest
  rintro ⟨_,_,j,_⟩
  exact h.declared.1.consistent holes found none (by rw [SigMap.act] at j; exact j)

#print axioms Declared.value
#print axioms Built.consistent
end Param
