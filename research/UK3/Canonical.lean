import research.UK3.NormalForm
import research.UK3.Certificate

namespace UK3
open UK2
namespace Canonical
variable {d : Env} {g : Ctx} {t a u : Expr}

-- Conversion can never identify two different type formers.
def head : Expr → Option (Nat × String)
  | .univ _ => some (0,"")
  | .pi .. => some (1,"")
  | .sigma .. => some (2,"")
  | .fam key _ => some (3,key)
  | _ => none

theorem Par.head {h} (p : Par t u) (e : head t = some h) : head u = some h := by
  cases p <;> simp_all [Canonical.head]

theorem Star.head {h} (p : Star t u) (e : head t = some h) : head u = some h := by
  induction p with
  | refl => exact e
  | cons l _ ih => exact ih (Par.head l e)

theorem Join.head {h k} (p : Join t u) (e : head t = some h) (f : head u = some k) : h = k := by
  obtain ⟨_,l,r⟩ := p
  exact Option.some.inj ((Star.head l e).symm.trans (Star.head r f))

-- The form of a closed value, indexed by the term. The type is recorded
-- up to a common reduct, exactly as the kernel compares types.
inductive Value (d : Env) (T : Expr) : Expr → Prop where
  | univ : Join (.univ (l+1)) T → Value d T (.univ l)
  | pi : Join (.univ l) T → Value d T (.pi k m A B)
  | sigma : Join (.univ l) T → Value d T (.sigma m n A B)
  | fam : Join (.univ 0) T → Value d T (.fam key xs)
  | lam : Judges d [⟨m,A⟩] e B → Join (.pi k m A B) T → Value d T (.lam k m A e)
  | pack : Join S (.sigma m n A B) → Inst d [] [] [⟨m,A⟩,⟨n,B⟩] [x,y] → Join S T →
      Value d T (.pack S x y)
  | intro : family d key = .ok f → f.rows[j]? = some row →
      Inst d [] [] (row.fields.map (Field.binding key)) xs →
      Join (.fam key (row.result.map (UK2.subst xs.reverse))) T → Value d T (.intro key j xs)

theorem Value.convert (v : Value d t u) (p : Join t a) : Value d a u := by
  cases v with
  | univ h => exact .univ (h.trans p)
  | pi h => exact .pi (h.trans p)
  | sigma h => exact .sigma (h.trans p)
  | fam h => exact .fam (h.trans p)
  | lam j h => exact .lam j (h.trans p)
  | pack s i h => exact .pack s i (h.trans p)
  | intro f r i h => exact .intro f r i (h.trans p)

theorem Value.function {k m A B} (v : Value d (.pi k m A B) t) :
    ∃ C e, t = .lam k m C e ∧ Join C A ∧ ∃ D, Judges d [⟨m,C⟩] e D ∧ Join D B := by
  cases v with
  | lam j h => obtain ⟨rfl,rfl,p,q⟩ := h.pi; exact ⟨_,_,rfl,p,_,j,q⟩
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

theorem Value.pair {m n A B} (v : Value d (.sigma m n A B) t) :
    ∃ S x y, t = .pack S x y ∧ Join S (.sigma m n A B) ∧
      ∃ C D, Join C A ∧ Join D B ∧ Inst d [] [] [⟨m,C⟩,⟨n,D⟩] [x,y] := by
  cases v with
  | pack s i h =>
    obtain ⟨rfl,rfl,p,q⟩ := (s.symm.trans h).sigma
    exact ⟨_,_,_,rfl,h,_,_,p,q,i⟩
  | _ => rename_i h; cases Join.head h rfl rfl

theorem Value.data {key ix} (v : Value d (.fam key ix) t) :
    ∃ f j row xs, t = .intro key j xs ∧ family d key = .ok f ∧ f.rows[j]? = some row ∧
      Inst d [] [] (row.fields.map (Field.binding key)) xs ∧
      Join (.fam key (row.result.map (UK2.subst xs.reverse))) (.fam key ix) := by
  cases v with
  | intro f r i h => cases Join.head h rfl rfl; exact ⟨_,_,_,_,rfl,f,r,i,h⟩
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

theorem Value.type {l} (v : Value d (.univ l) t) :
    (∃ i, t = .univ i ∧ l = i+1) ∨ (∃ k m A B, t = .pi k m A B) ∨
      (∃ m n A B, t = .sigma m n A B) ∨ (∃ key xs, t = .fam key xs ∧ l = 0) := by
  cases v with
  | univ h => exact .inl ⟨_,rfl,h.levels.symm⟩
  | pi => exact .inr (.inl ⟨_,_,_,_,rfl⟩)
  | sigma => exact .inr (.inr (.inl ⟨_,_,_,_,rfl⟩))
  | fam h => exact .inr (.inr (.inr ⟨_,_,rfl,h.levels.symm⟩))
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

theorem scopeWidth {key row bits m s} (h : branchScope key row bits m = .ok s) :
    bits.length = row.fields.length := by
  unfold branchScope at h
  rw [bindOK] at h
  obtain ⟨_,_,h⟩ := h
  simp only at h
  split at h
  · rename_i guard; simp at guard; exact guard.1.1
  · contradiction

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

-- No premise on the environment is needed: 'normal' already excludes the
-- globals, and every other neutral head needs a local variable.
private theorem valueAt (j : Judges d g t a) (n : normal t = true) (e : g = []) :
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

theorem value (j : Judges d [] t a) (n : normal t = true) : Value d a t := valueAt j n rfl

theorem noNormal {key ix} {f : Family} (found : family d key = .ok f) (empty : f.rows = [])
    (j : Judges d [] t (.fam key ix)) : normal t = false := by
  cases n : normal t with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,_,h,r,_⟩ := (value j n).data
    cases found.symm.trans h
    simp [empty] at r

-- The checked version. Definitions are expanded first, as in checkedNormal.
theorem Star.components {key xs} (p : Star (.fam key xs) t) :
    ∃ ys, t = .fam key ys ∧ ∀ i : Nat, ∀ x, xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ Star x y := by
  generalize e : Expr.fam key xs = z at p
  induction p generalizing xs with
  | refl => exact ⟨_,e.symm,fun _ _ h => ⟨_,h,.refl⟩⟩
  | cons h _ ih =>
    cases e
    cases h with
    | fam r =>
      obtain ⟨_,eq,k⟩ := ih rfl
      refine ⟨_,eq,fun i x h => ?_⟩
      obtain ⟨_,m,l⟩ := r.get h
      obtain ⟨_,n,q⟩ := k i _ m
      exact ⟨_,n,.cons l q⟩

theorem Join.components {key xs ys} (p : Join (.fam key xs) (.fam key ys)) (i : Nat) {x y}
    (l : xs[i]? = some x) (r : ys[i]? = some y) : Join x y := by
  obtain ⟨_,s,t⟩ := p
  obtain ⟨_,rfl,h⟩ := Star.components s
  obtain ⟨_,e,k⟩ := Star.components t
  cases e
  obtain ⟨_,m,q⟩ := h i _ l
  obtain ⟨_,n,w⟩ := k i _ r
  cases m.symm.trans n
  exact ⟨_,q,w⟩

-- A closed normal proof in the family built by UK2.equality relates only
-- indices that already compute to the same term.
theorem equalityValue {key x y A} (found : family d key =
      .ok ⟨[A,lift 1 A],[⟨[.stored (.index A)],[.var 0,.var 0]⟩]⟩)
    (j : Judges d [] t (.fam key [x,y])) (n : normal t = true) : Join x y := by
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
    (p : Star (expanded d t) u) (n : normal u = true) :
    Value {d with globals := []} (expanded d q.expected) u := by
  have j := Delta.expandedMulti ok p
  rw [closed,List.map_nil] at j
  exact value j n

theorem checkedValue {q : Request} {n} (closed : q.ctx = [])
    (ok : q.check d t = .ok ()) (run : norm n (expanded d t) = .ok u) :
    Value {d with globals := []} (expanded d q.expected) u :=
  reachedValue closed ok (normStar run) (checkedNormal ok run)

-- A closed term accepted at an empty family reaches no normal form. This
-- is not yet consistency: normalization would have to exclude the term.
theorem emptyUnreachable {key ix} {f : Family} (found : family d key = .ok f)
    (empty : f.rows = []) (ok : Request.check ⟨[],.fam key ix⟩ d t = .ok ())
    (p : Star (expanded d t) u) : normal u = false := by
  cases n : normal u with
  | false => rfl
  | true =>
    have v := reachedValue rfl ok p n
    simp only [expanded,expand] at v
    obtain ⟨_,_,_,_,_,h,r,_⟩ := v.data
    cases found.symm.trans h
    simp [empty] at r

theorem emptyDiverges {key ix} {f : Family} (found : family d key = .ok f)
    (empty : f.rows = []) (ok : Request.check ⟨[],.fam key ix⟩ d t = .ok ()) (n : Nat) :
    norm n (expanded d t) ≠ .ok u := by
  intro run
  have bad := emptyUnreachable found empty ok (normStar run)
  rw [checkedNormal ok run] at bad
  contradiction

-- Consistency for the terms admitted by the termination certificate.
theorem certifiedEmpty {key ix n} {f : Family} (found : family d key = .ok f) (empty : f.rows = [])
    (ok : Request.check ⟨[],.fam key ix⟩ d t = .ok ()) :
    Termination.certifies n (expanded d t) = false := by
  cases h : Termination.certifies n (expanded d t) with
  | false => rfl
  | true =>
    obtain ⟨u,i,_,run⟩ := Termination.certified h
    exact absurd (run i (Nat.le_refl _)) (emptyDiverges found empty ok i)

#print axioms value
#print axioms equalityValue
#print axioms checkedValue
#print axioms emptyUnreachable
#print axioms emptyDiverges
#print axioms certifiedEmpty
end Canonical
end UK3
