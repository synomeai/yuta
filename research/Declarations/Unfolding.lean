import research.Declarations.Closed

/-! Unfolding a definition as a step of reduction. Conversion may then compare
names first and unfold only where it has to. Typed terms still terminate when
these steps are mixed with the others in any order. -/
namespace Decl
open UK2 UK3 Expr

/-- How often a term mentions constants, each with its weight. -/
def weigh (w : String → Nat) : Expr → Nat
  | .var _ | .univ _ => 0
  | .global k => w k
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b | .app a b => weigh w a + weigh w b
  | .pack a b c | .split a b c => weigh w a + weigh w b + weigh w c
  | .fam _ xs | .intro _ _ xs => (xs.map (weigh w)).sum
  | .elim _ _ m bs x => weigh w m + (bs.map (weigh w)).sum + weigh w x

theorem weighAct {w : String → Nat} (θ : SigMap) (t : Expr) :
    weigh w (θ.act t) = weigh (fun k => weigh w (θ.glob k)) t := by
  induction t using Expr.rec
    (motive_2 := fun xs => ((xs.map θ.act).map (weigh w)).sum =
      (xs.map (weigh (fun k => weigh w (θ.glob k)))).sum) with
  | nil => rfl
  | cons _ _ a b => simp only [List.map_cons,List.sum_cons,a,b]
  | _ => simp_all [SigMap.act,weigh]

theorem weighMono {v w : String → Nat} (t : Expr) (h : ∀ k, mentions (· == k) t = true → v k ≤ w k) :
    weigh v t ≤ weigh w t := by
  induction t using Expr.rec
    (motive_2 := fun xs => (∀ k, (xs.map (mentions (· == k))).any id = true → v k ≤ w k) →
      (xs.map (weigh v)).sum ≤ (xs.map (weigh w)).sum) with
  | global k => simpa [weigh] using h k (by simp [mentions])
  | nil => simp
  | cons x xs a b =>
    rename_i h
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (a fun k e => h k (by simp [e])) (b fun k e => h k (by simpa using .inr (by simpa using e)))
  | var | univ => simp [weigh]
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b | app _ _ a b =>
    simp only [weigh]
    exact Nat.add_le_add (a fun k e => h k (by simp [mentions,e])) (b fun k e => h k (by simp [mentions,e]))
  | pack _ _ _ a b c | split _ _ _ a b c =>
    simp only [weigh]
    exact Nat.add_le_add (Nat.add_le_add (a fun k e => h k (by simp [mentions,e])) (b fun k e => h k (by simp [mentions,e])))
      (c fun k e => h k (by simp [mentions,e]))
  | fam _ _ a | intro _ _ _ a => simp only [weigh]; exact a fun k e => h k (by simpa [mentions] using e)
  | elim _ _ _ _ _ a b c =>
    simp only [weigh]
    exact Nat.add_le_add (Nat.add_le_add (a fun k e => h k (by simp [mentions,e])) (b fun k e => h k (by simp only [mentions,e]; simp)))
      (c fun k e => h k (by simp [mentions,e]))

/-- One more than everything in the body. -/
def rank : List Entry → String → Nat
  | [],_ => 0
  | a::es,k => if k = a.name then (match body a with | some t => weigh (rank es) t + 1 | none => 0) else rank es k

theorem weighWithin {a es t} (f : Delta.Fresh es a.name) (w : Within es t) :
    weigh (rank (a::es)) t = weigh (rank es) t := by
  have e : ∀ k, mentions (· == k) t = true → rank (a::es) k = rank es k := by
    intro k m
    have : k ≠ a.name := by rintro rfl; rw [w _ f] at m; contradiction
    simp [rank,this]
  exact Nat.le_antisymm (weighMono t fun k m => Nat.le_of_eq (e k m)) (weighMono t fun k m => Nat.le_of_eq (e k m).symm)

theorem rankBody {es} (o : Ordered es) {k t} (h : bodyOf es k = some t) : rank es k = weigh (rank es) t + 1 := by
  induction o with
  | nil => simp [bodyOf] at h
  | @cons es a o f _ b ih =>
    rw [bodyOf] at h
    split at h
    · rename_i n; subst n
      rw [weighWithin f (b t h),rank]; simp [h]
    · rename_i n
      rw [weighWithin f (o.bodyWithin h),rank,ite_eq_right (Ne.symm n)]; exact ih h

/-- One occurrence of a constant gives way to its body. -/
inductive Opens (es : List Entry) : Expr → Expr → Prop where
  | here : bodyOf es k = some t → Opens es (.global k) t
  | piA : Opens es a a' → Opens es (.pi k b a t) (.pi k b a' t)
  | piB : Opens es t t' → Opens es (.pi k b a t) (.pi k b a t')
  | lamA : Opens es a a' → Opens es (.lam k b a t) (.lam k b a' t)
  | lamB : Opens es t t' → Opens es (.lam k b a t) (.lam k b a t')
  | sigmaA : Opens es a a' → Opens es (.sigma b c a t) (.sigma b c a' t)
  | sigmaB : Opens es t t' → Opens es (.sigma b c a t) (.sigma b c a t')
  | appA : Opens es a a' → Opens es (.app a t) (.app a' t)
  | appB : Opens es t t' → Opens es (.app a t) (.app a t')
  | packA : Opens es a a' → Opens es (.pack a x y) (.pack a' x y)
  | packB : Opens es x x' → Opens es (.pack a x y) (.pack a x' y)
  | packC : Opens es y y' → Opens es (.pack a x y) (.pack a x y')
  | splitA : Opens es a a' → Opens es (.split a x y) (.split a' x y)
  | splitB : Opens es x x' → Opens es (.split a x y) (.split a x' y)
  | splitC : Opens es y y' → Opens es (.split a x y) (.split a x y')
  | fam : Opens es x x' → Opens es (.fam k (xs++x::ys)) (.fam k (xs++x'::ys))
  | intro : Opens es x x' → Opens es (.intro k j (xs++x::ys)) (.intro k j (xs++x'::ys))
  | elimA : Opens es m m' → Opens es (.elim k p m bs x) (.elim k p m' bs x)
  | elimB : Opens es b b' → Opens es (.elim k p m (xs++b::ys) x) (.elim k p m (xs++b'::ys) x)
  | elimC : Opens es x x' → Opens es (.elim k p m bs x) (.elim k p m bs x')

theorem Opens.lighter {es t u} (o : Ordered es) (h : Opens es t u) : weigh (rank es) u < weigh (rank es) t := by
  induction h with
  | here b => rw [weigh,rankBody o b]; exact Nat.lt_succ_self _
  | _ => simp only [weigh,List.map_append,List.map_cons,List.sum_append,List.sum_cons]; omega

/-- Unfolding changes nothing once everything is unfolded. -/
theorem Opens.full {es t u} (o : Ordered es) (h : Opens es t u) : (full es).act t = (full es).act u := by
  induction h with
  | here b => rw [SigMap.act]; exact fullBody o b
  | _ => rename_i ih; simp only [SigMap.act,List.map_append,List.map_cons,ih]

/-- Reduction with unfolding. -/
def Steps (es : List Entry) (t u : Expr) : Prop := Red t u ∨ Opens es t u

theorem steps {es} (o : Ordered es) (cl : (full es).Closed) {t} (h : SN ((full es).act t)) :
    Acc (fun u t => Steps es t u) t := by
  generalize e : (full es).act t = z at h
  induction h generalizing t with
  | intro z _ ih =>
    generalize n : weigh (rank es) t = m
    induction m using Nat.strongRecOn generalizing t with
    | ind m inner =>
      refine ⟨_,fun u s => ?_⟩
      rcases s with r | d
      · exact ih _ (e ▸ Red.act cl r) rfl
      · exact inner _ (n ▸ d.lighter o) ((d.full o).symm.trans e) rfl

variable {s : List Item} {θ : SigMap} {g : Ctx} {t a : Expr}

/-- Typed terms of a closed column terminate, with unfolding in any order. -/
theorem Column.ends (h : Column s) (c : Complete (env s)) (v : View (env s).globals θ) (w : Forms (env s) θ g)
    (j : Types (env s) θ g t a) : Acc (fun u t => Steps (env s).globals t u) t :=
  steps h.ordered.1 h.closes (h.strong c v w j).2

#print axioms Column.ends
end Decl
