import Yuta.Kernel.OneContext.Rules
import Yuta.Kernel.M1.Real

/-! Demands as data. A demand gives a number for every name, and nearly all of
them are zero, so only the others are kept, each with its distance to the one
before. The rules speak of the function that this stands for. -/
namespace OneContext
open UK2 UK3
open YutaUsage (Mode)
open M1.Total (Rule yields thenR require found reject viaPi viaPair Real)

abbrev Count := YutaUsage.D

theorem timesNone (w : Count) : w * 0 = 0 := (YutaUsage.Rig.mc w 0).trans (YutaUsage.Rig.zm w)
theorem plusNone (w : Count) : w + 0 = w := (YutaUsage.Rig.ac w 0).trans (YutaUsage.Rig.za w)

inductive Sparse where
  | none
  /-- `gap` names pay nothing, then one pays `d`. -/
  | some (gap : Nat) (d : Count) (rest : Sparse)

namespace Sparse
def den : Sparse → Uses
  | none,_ => 0
  | some g d r,i => if i < g then 0 else if i = g then d else den r (i-(g+1))

def one (i : Nat) : Sparse := some i 1 none
def tail : Sparse → Sparse
  | none => none
  | some 0 _ r => r
  | some (g+1) d r => some g d r

/-- `w` times this. Weight zero leaves nothing. -/
def scale (w : Count) : Sparse → Sparse
  | none => none
  | some g d r => some g (w*d) (scale w r)
def times (w : Count) (s : Sparse) : Sparse := if w.get 0 == 0 && w.get 1 == 0 then none else scale w s

def size : Sparse → Nat | none => 0 | some _ _ r => r.size+1

def add : Sparse → Sparse → Sparse
  | none,t => t
  | s,none => s
  | some g d r,some h e s =>
    if g = h then some g (d+e) (add r s)
    else if g < h then some g d (add r (some (h-(g+1)) e s))
    else some h e (add (some (g-(h+1)) d r) s)
termination_by s t => s.size+t.size
decreasing_by all_goals simp only [size]; omega

/-- The names that this mentions, with other counts. -/
def over (f : Nat → Count) : Nat → Sparse → Sparse
  | _,none => none
  | k,some g _ r => some g (f (k+g)) (over f (k+(g+1)) r)

theorem denNone : den none = UK3.zero := rfl
theorem denOne (i : Nat) : den (one i) = delta i := by
  funext j; simp only [one,den,delta]
  by_cases h : j < i
  · have : ¬ i = j := by omega
    simp [h,this]
  · by_cases e : j = i
    · subst e; simp
    · have : ¬ i = j := fun z => e z.symm
      simp [h,e,this]
theorem denTail : (s : Sparse) → den (tail s) = UK3.tail (den s)
  | none => rfl
  | some 0 d r => by funext i; simp [tail,UK3.tail,den]
  | some (g+1) d r => by
    funext i; simp only [tail,UK3.tail,den,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
    rw [show i+1-(g+1+1) = i-(g+1) by omega]
theorem denScale (w) (s : Sparse) : den (scale w s) = UK3.times w (den s) := by
  funext i
  induction s generalizing i with
  | none => exact (timesNone w).symm
  | some g d r ih =>
    have z := timesNone w
    simp only [scale,UK3.times,den]
    split
    · exact z.symm
    · split
      · rfl
      · exact ih _
theorem denTimes (w) (s : Sparse) : den (times w s) = UK3.times w (den s) := by
  unfold times; split
  · rename_i h
    have h : w = 0 := by
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      apply YutaUsage.Grade.ext; intro c; match c with | 0 => exact h.1 | 1 => exact h.2
    subst h; funext i; exact (YutaUsage.Rig.zm _).symm
  · exact denScale w s
theorem denAdd (s t : Sparse) : den (add s t) = plus (den s) (den t) := by
  fun_induction add s t with
  | case1 t => funext i; exact (YutaUsage.Rig.za _).symm
  | case2 s _ => funext i; exact (plusNone _).symm
  | case3 g d r e s ih =>
    funext i; simp only [den,plus]
    split
    · exact (YutaUsage.Rig.za _).symm
    · split
      · rfl
      · exact congrFun ih _
  | case4 g d r h e s ne lt ih =>
    funext i; simp only [den,plus]
    by_cases a : i < g
    · rw [ite_eq_left a,ite_eq_left a,ite_eq_left (by omega : i < h)]; exact (YutaUsage.Rig.za _).symm
    · rw [ite_eq_right a,ite_eq_right a]
      by_cases b : i = g
      · rw [ite_eq_left b,ite_eq_left b,ite_eq_left (by omega : i < h)]; exact (plusNone _).symm
      · rw [ite_eq_right b,ite_eq_right b,ih]
        simp only [plus,den]
        congr 1
        by_cases c : i < h
        · rw [ite_eq_left c,ite_eq_left (by omega)]
        · rw [ite_eq_right c,ite_eq_right (by omega : ¬ i-(g+1) < h-(g+1))]
          by_cases f : i = h
          · rw [ite_eq_left f,ite_eq_left (by omega)]
          · rw [ite_eq_right f,ite_eq_right (by omega : ¬ i-(g+1) = h-(g+1))]; congr 1; omega
  | case5 g d r h e s ne lt ih =>
    funext i; simp only [den,plus]
    by_cases a : i < h
    · rw [ite_eq_left a,ite_eq_left a,ite_eq_left (by omega : i < g)]; exact (YutaUsage.Rig.za _).symm
    · rw [ite_eq_right a,ite_eq_right a]
      by_cases b : i = h
      · rw [ite_eq_left b,ite_eq_left b,ite_eq_left (by omega : i < g)]; exact (YutaUsage.Rig.za _).symm
      · rw [ite_eq_right b,ite_eq_right b,ih]
        simp only [plus,den]
        congr 1
        by_cases c : i < g
        · rw [ite_eq_left c,ite_eq_left (by omega)]
        · rw [ite_eq_right c,ite_eq_right (by omega : ¬ i-(h+1) < g-(h+1))]
          by_cases f : i = g
          · rw [ite_eq_left f,ite_eq_left (by omega)]
          · rw [ite_eq_right f,ite_eq_right (by omega : ¬ i-(h+1) = g-(h+1))]; congr 1; omega
end Sparse

/-! ## What the branches of an `elim` pay -/

/-- Which names this mentions. -/
def Sparse.has : Sparse → Nat → Prop
  | .none,_ => False
  | .some g _ r,i => i = g ∨ (g < i ∧ r.has (i-(g+1)))

theorem Sparse.denOver (f) : (s : Sparse) → ∀ k i, (s.has i → den (over f k s) i = f (k+i)) ∧ (¬ s.has i → den (over f k s) i = 0)
  | .none,k,i => ⟨False.elim,fun _ => rfl⟩
  | .some g d r,k,i => by
    have ih := denOver f r (k+(g+1)) (i-(g+1))
    simp only [Sparse.has,Sparse.over,Sparse.den]
    constructor
    · rintro (rfl | ⟨l,h⟩)
      · simp
      · rw [ite_eq_right (by omega),ite_eq_right (by omega),ih.1 h]; congr 1; omega
    · intro no
      have a : i ≠ g := fun z => no (.inl z)
      split
      · rfl
      · exact ih.2 fun h => no (.inr ⟨by omega,h⟩)

theorem Sparse.denHas : (s : Sparse) → ∀ i, ¬ s.has i → den s i = 0
  | .none,_,_ => rfl
  | .some g d r,i,no => by
    have a : i ≠ g := fun z => no (.inl z)
    simp only [den]; split
    · rfl
    · have := denHas r (i-(g+1)) fun h => no (.inr ⟨by omega,h⟩)
      simpa [a] using this

theorem Sparse.hasAdd (s t : Sparse) : ∀ i, (s.has i ∨ t.has i) → (add s t).has i := by
  fun_induction add s t with
  | case1 t => simp [has]
  | case2 s _ => simp [has]
  | case3 g d r e s ih =>
    intro i; simp only [has]
    rintro ((h | ⟨l,h⟩) | (h | ⟨l,h⟩))
    · exact .inl h
    · exact .inr ⟨l,ih _ (.inl h)⟩
    · exact .inl h
    · exact .inr ⟨l,ih _ (.inr h)⟩
  | case4 g d r h e s ne lt ih =>
    intro i; simp only [has] at ih ⊢
    rintro ((z | ⟨l,z⟩) | (z | ⟨l,z⟩))
    · exact .inl z
    · exact .inr ⟨l,ih _ (.inl z)⟩
    · exact .inr ⟨by omega,ih _ (.inr (.inl (by omega)))⟩
    · exact .inr ⟨by omega,ih _ (.inr (.inr ⟨by omega,by rwa [show i-(g+1)-(h-(g+1)+1) = i-(h+1) by omega]⟩))⟩
  | case5 g d r h e s ne lt ih =>
    intro i; simp only [has] at ih ⊢
    rintro ((z | ⟨l,z⟩) | (z | ⟨l,z⟩))
    · exact .inr ⟨by omega,ih _ (.inl (.inl (by omega)))⟩
    · exact .inr ⟨by omega,ih _ (.inl (.inr ⟨by omega,by rwa [show i-(h+1)-(g-(h+1)+1) = i-(g+1) by omega]⟩))⟩
    · exact .inl z
    · exact .inr ⟨l,ih _ (.inr z)⟩

abbrev Plans := List (List Mode × Sparse)
def denPlans (ps : Plans) : Bills := ps.map fun p => (p.1,p.2.den)
def allNames (ps : Plans) : Sparse := ps.foldr (fun p s => p.2.add s) .none

theorem namesAll {ps : Plans} {i} (no : ¬ (allNames ps).has i) : ∀ p ∈ ps, ¬ p.2.has i := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    refine List.forall_mem_cons.mpr ⟨fun h => no (Sparse.hasAdd _ _ _ (.inl h)),ih fun h => no (Sparse.hasAdd _ _ _ (.inr h))⟩

def spentOf (ps : Plans) : Sparse := (allNames ps).over (spent (denPlans ps)) 0

theorem denSpent (ps : Plans) : (spentOf ps).den = spent (denPlans ps) := by
  funext i
  by_cases h : (allNames ps).has i
  · exact (((allNames ps).denOver (spent (denPlans ps)) 0 i).1 h).trans (by rw [Nat.zero_add])
  · rw [show (spentOf ps).den i = 0 from ((allNames ps).denOver _ 0 i).2 h]
    have no := namesAll h
    have : ∀ c, cost ((denPlans ps).map fun p => (p.1,⟨.univ 0,p.2⟩)) i c = 0 := by
      intro c
      unfold cost
      rw [ite_eq_left]
      simp only [denPlans,List.all_map,List.all_eq_true,Function.comp]
      intro p m
      rw [p.2.denHas i (no p m)]; rfl
    unfold spent charge; simp only [this]
    apply YutaUsage.Grade.ext; intro c; match c with | 0 | 1 => rfl

/-! ## Computations that come with the rule they realize, and keep such data -/

/-- As `Real`, where `den` says what the result stands for. -/
structure Via {α β : Type} (den : β → α) (r : Rule α) where
  run : Option β
  iff_run : ∀ x, run.map den = some x ↔ r x

namespace Via
variable {α β γ δ : Type} {den : β → α} {den' : δ → γ} {p : Rule α} {q : α → Rule γ}

def recast {r : Rule α} (a : Via den p) (h : ∀ x, p x ↔ r x) : Via den r := ⟨a.run,fun x => (a.iff_run x).trans (h x)⟩
def done {x : α} (y : β) (e : den y = x) : Via den (yields x) := ⟨some y,by simp [yields,e]⟩
def impossible (h : ∀ x, ¬ p x) : Via den p := ⟨none,by simp [h]⟩

def seq (a : Via den p) (b : (y : β) → (x : α) → x = den y → Via den' (q x)) : Via den' (thenR p q) :=
  ⟨a.run.bind fun y => (b y (den y) rfl).run,by
    intro z
    cases e : a.run with
    | none =>
      simp only [Option.bind_none,Option.map_none,reduceCtorEq,false_iff]
      rintro ⟨x,h,_⟩
      rw [← a.iff_run,e] at h; cases h
    | some y =>
      have hit : p (den y) := (a.iff_run _).mp (by rw [e]; rfl)
      simp only [Option.bind_some]
      refine ((b y (den y) rfl).iff_run z).trans ⟨fun h => ⟨_,hit,h⟩,fun ⟨x,h,k⟩ => ?_⟩
      have := (a.iff_run x).mpr h
      rw [e] at this; cases this; exact k⟩

/-- First something that is what it stands for. -/
def ask {p : Rule α} (a : Real p) (b : ∀ x, Via den' (q x)) : Via den' (thenR p q) :=
  seq (den := id) ⟨a.run,fun x => by rw [Option.map_id]; exact a.iff_run x⟩ fun _ x _ => b x

def guardR {c : Prop} (test : Decidable c) (b : Unit → Via den p) : Via den (require c p) := match test with
  | .isTrue h => ⟨(b ()).run,by simp [require,h,(b ()).iff_run]⟩
  | .isFalse h => impossible fun _ v => h v.1

def satisfies {test : α → Prop} (a : Via den p) (dec : (y : β) → (x : α) → x = den y → Decidable (test x)) : Decidable (∃ x, p x ∧ test x) :=
  match e : a.run with
  | none => .isFalse fun ⟨x,h,_⟩ => by rw [← a.iff_run,e] at h; cases h
  | some y =>
    have hit : p (den y) := (a.iff_run _).mp (by rw [e]; rfl)
    match dec y (den y) rfl with
    | .isTrue h => .isTrue ⟨_,hit,h⟩
    | .isFalse h => .isFalse fun ⟨x,k,t⟩ => by
      rw [← a.iff_run,e] at k; cases k; exact h t

def existsR (a : Via den p) : Decidable (∃ x, p x) := match e : a.run with
  | some y => .isTrue ⟨den y,(a.iff_run _).mp (by rw [e]; rfl)⟩
  | none => .isFalse fun ⟨x,h⟩ => by rw [← a.iff_run,e] at h; cases h
end Via

abbrev Paid (p : Rule Uses) := Via Sparse.den p

def piR {p' : Rule Expr} (a : Real p') {f : Mode → Rule Uses} (b : ∀ x, Paid (f x)) : Paid (viaPi p' f) := by
  unfold viaPi
  refine .ask a ?_
  intro x
  cases x <;> first | exact b _ | exact .impossible (by simp [reject])

def pairR {p' : Rule Expr} (a : Real p') {f : Mode → Mode → Expr → Expr → Rule Uses}
    (b : ∀ x y s t, Paid (f x y s t)) : Paid (viaPair p' f) := by
  unfold viaPair
  refine .ask a ?_
  intro x
  cases x <;> first | exact b _ _ _ _ | exact .impossible (by simp [reject])

/-! ## Questions about a demand, asked for the names that it mentions -/

def Sparse.entries : Nat → Sparse → List (Nat × Count)
  | _,.none => []
  | k,.some g d r => (k+g,d)::r.entries (k+(g+1))

theorem Sparse.inEntries : (s : Sparse) → ∀ k i, (den s i).get 0 ≠ 0 → (k+i,den s i) ∈ s.entries k
  | .none,_,_,h => absurd rfl h
  | .some g d r,k,i,h => by
    simp only [den] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i l
      split at h
      · rename_i e; subst e; simp [entries]
      · rename_i e
        rw [ite_eq_right l,ite_eq_right e]
        have := inEntries r (k+(g+1)) (i-(g+1)) h
        rw [show k+(g+1)+(i-(g+1)) = k+i by omega] at this
        exact List.mem_cons_of_mem _ this

theorem Sparse.fromEntries : (s : Sparse) → ∀ k p, p ∈ s.entries k → ∃ i, p.1 = k+i ∧ den s i = p.2
  | .none,_,_,h => nomatch h
  | .some g d r,k,p,h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨g,rfl,by simp [den]⟩
    · obtain ⟨i,a,b⟩ := fromEntries r _ _ h
      exact ⟨i+(g+1),by omega,by simp only [den]; rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]; exact b⟩

/-- A question for every name that is paid for. -/
def Sparse.allR (s : Sparse) {P : Nat → Count → Prop} (dec : ∀ i d, Decidable (P i d)) : Decidable (∀ i, (s.den i).get 0 ≠ 0 → P i (s.den i)) :=
  @decidable_of_iff _ (∀ p : Nat × Count, p ∈ s.entries 0 → p.2.get 0 ≠ 0 → P p.1 p.2)
    ⟨fun h i n => by have := h _ (s.inEntries 0 i n) n; rwa [Nat.zero_add] at this,
     fun h p m n => by obtain ⟨i,a,b⟩ := s.fromEntries 0 p m; rw [a,← b,Nat.zero_add]; exact h i (by rwa [b])⟩
    (@List.decidableBAll _ (fun p : Nat × Count => p.2.get 0 ≠ 0 → P p.1 p.2) (fun p => @instDecidableForall _ _ _ (dec p.1 p.2)) _)

def eachR (r : Ctx) (s : Sparse) {P : Mode → Count → Prop} (dec : ∀ m d, Decidable (P m d)) :
    Decidable (∀ i b, r[i]? = some b → (s.den i).get 0 ≠ 0 → P b.mode (s.den i)) :=
  @decidable_of_iff _ (∀ i, (s.den i).get 0 ≠ 0 → ∀ b, r[i]? = some b → P b.mode (s.den i))
    ⟨fun h i b e n => h i n b e,fun h i n b e => h i b e n⟩
    (s.allR (P := fun i d => ∀ b, r[i]? = some b → P b.mode d) fun i d => match e : r[i]? with
      | none => .isTrue fun _ h => nomatch h
      | some b => match dec b.mode d with
        | .isTrue h => .isTrue fun _ k => by cases k; exact h
        | .isFalse h => .isFalse fun k => h (k _ rfl))

def captureR (r : Ctx) (s : Sparse) : Decidable (Capture r s.den) :=
  @decidable_of_iff _ _ ⟨fun h i b e => (Decidable.em ((s.den i).get 0 = 0)).elim .inr fun n => .inl (h i b e n),
    fun h i b e n => (h i b e).resolve_right n⟩ (eachR r s (P := fun m _ => m.weight.get 0 = .many) fun _ _ => inferInstance)
end OneContext
