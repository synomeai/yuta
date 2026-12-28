import Yuta.Kernel.UK3.Canonical
import research.CheckerRuleNormalForm
import research.CheckerRulePrincipal

namespace UK3
open UK2
namespace Canonical
variable {d : Env} {g : Ctx} {t a u : Expr}

-- An eliminator meeting a constructor of its own family always fires.
theorem fires {key p m bs j xs} {f : Family} {row : Row} (routes : p.length = f.rows.length)
    (arms : bs.length = f.rows.length) (ms : Methods d g key m (f.rows.zipIdx.zip (p.zip bs)))
    (tag : f.rows[j]? = some row)
    (args : Inst d g [] (row.fields.map (Field.binding key)) xs) :
    step (.elim key p m bs (.intro key j xs)) ≠ none := by
  have lt := (List.getElem?_eq_some_iff.mp tag).choose
  have arm := List.getElem?_eq_getElem (arms ▸ lt)
  have route := List.getElem?_eq_getElem (routes ▸ lt)
  have z : f.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  obtain ⟨_,scope,_⟩ := selected ms (List.mem_of_getElem? (zipAt z (zipAt route arm)))
  have len := (scopeWidth scope).trans (by simpa using (instLength args).symm)
  rw [dispatch arm route len]
  exact Option.some_ne_none _

-- No premise on the environment is needed: `normal false` already excludes the
-- globals, and every other neutral head needs a local variable.
private theorem valueAt (j : Judges d g t a) (n : normal false t = true) (e : g = []) :
    Value d a t := by
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | var h => subst e; simp at h
  | global => simp [normal] at n
  | univ => exact .univ (.refl _)
  | pi => exact .pi (.refl _)
  | sigma => exact .sigma (.refl _)
  | fam => exact .fam (.refl _)
  | lam _ h => subst e; exact .lam h (.refl _)
  | pack _ v i => subst e; exact .pack v.meaning i (.refl _)
  | intro f r i => subst e; exact .intro f r i (.refl _)
  | conv _ v ih => exact (ih n e).convert v.meaning
  | app _ v _ ih =>
    have stuck := headStable _ n
    simp only [normal,Bool.and_eq_true] at n
    obtain ⟨_,_,rfl,_⟩ := ((ih n.1.2 e).convert v.meaning).function
    simp [step] at stuck
  | split _ v _ _ ih =>
    have stuck := headStable _ n
    simp only [normal,Bool.and_eq_true] at n
    obtain ⟨_,_,_,rfl,_⟩ := ((ih n.1.1.2 e).convert v.meaning).pair
    simp [step] at stuck
  | elim found routes arms _ _ v ms _ ih _ =>
    have stuck := headStable _ n
    simp only [normal,Bool.and_eq_true] at n
    obtain ⟨_,_,_,_,rfl,f,tag,args,_⟩ := ((ih n.2 e).convert v.meaning).data
    subst e
    cases found.symm.trans f
    exact absurd stuck (fires routes arms ms tag args)
  | _ => trivial

theorem value (j : Judges d [] t a) (n : normal false t = true) : Value d a t := valueAt j n rfl

theorem noNormal {key ix} {f : Family} (found : family d key = .ok f) (empty : f.rows = [])
    (j : Judges d [] t (.fam key ix)) : normal false t = false := by
  cases n : normal false t with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,_,h,r,_⟩ := (value j n).data
    cases found.symm.trans h
    simp [empty] at r

-- A closed normal proof in the family built by UK2.equality relates only
-- indices that already compute to the same term.
theorem equalityValue {key x y A} (found : family d key =
      .ok ⟨[A,lift 1 A],[⟨[.stored (.index A)],[.var 0,.var 0]⟩]⟩)
    (j : Judges d [] t (.fam key [x,y])) (n : normal false t = true) : Join x y := by
  obtain ⟨_,i,row,xs,_,h,r,args,p⟩ := (value j n).data
  cases found.symm.trans h
  cases i with
  | succ => simp at r
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at r
    subst r
    cases args with
    | cons _ rest =>
      cases rest
      exact (Join.components p 0 rfl rfl).symm.trans (Join.components p 1 rfl rfl)

-- Any reduction order may be used to reach the normal form.
theorem reachedValue {q : Request} (closed : q.ctx = []) (ok : q.check d t = .ok ())
    (p : Star (expanded d t) u) (n : normal false u = true) :
    Value {d with globals := []} (expanded d q.expected) u := by
  have j := Delta.expandedMulti ok p
  rw [closed,List.map_nil] at j
  exact value j n

theorem checkedValue {q : Request} {n} (closed : q.ctx = [])
    (ok : q.check d t = .ok ()) (run : computeAt n (expanded d t) = .ok u) :
    Value {d with globals := []} (expanded d q.expected) u :=
  reachedValue closed ok (Compute.star run) (checkedNormal ok run)

-- A closed term accepted at an empty family reaches no normal form. This
-- is not yet consistency: normalization would have to exclude the term.
theorem emptyUnreachable {key ix} {f : Family} (found : family d key = .ok f)
    (empty : f.rows = []) (ok : Request.check ⟨[],.fam key ix⟩ d t = .ok ())
    (p : Star (expanded d t) u) : normal false u = false := by
  cases n : normal false u with
  | false => rfl
  | true =>
    have v := reachedValue rfl ok p n
    simp only [expanded,expand] at v
    obtain ⟨_,_,_,_,_,h,r,_⟩ := v.data
    cases found.symm.trans h
    simp [empty] at r

theorem emptyDiverges {key ix} {f : Family} (found : family d key = .ok f)
    (empty : f.rows = []) (ok : Request.check ⟨[],.fam key ix⟩ d t = .ok ()) (n : Nat) :
    computeAt n (expanded d t) ≠ .ok u := by
  intro run
  have bad := emptyUnreachable found empty ok (Compute.star run)
  rw [checkedNormal ok run] at bad
  contradiction

#print axioms value
#print axioms equalityValue
#print axioms checkedValue
#print axioms emptyUnreachable
#print axioms emptyDiverges
end Canonical
end UK3
