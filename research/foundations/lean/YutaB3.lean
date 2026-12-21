import K11.Composition

namespace Yuta.B3
namespace Contract
variable {A B O : Type}
abbrev Rel (A B : Type) := A → B → Prop
def allowed (run : A → B → O) (want : B → O → Prop) : Rel A B :=
  fun a b => want b (run a b)
def safe (r : Rel A B) (p : A → Prop) (q : B → Prop) :=
  ∀ a b, p a → q b → r a b
def need (r : Rel A B) (q : B → Prop) (a : A) := ∀ b, q b → r a b
def use (r : Rel A B) (p : A → Prop) (b : B) := ∀ a, p a → r a b
def refines (r : Rel A B) (a b : A) := ∀ c, r b c → r a c

theorem residual (r : Rel A B) (p : A → Prop) (q : B → Prop) :
    safe r p q ↔ ∀ a, p a → need r q a :=
  ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩
theorem replacement (r : Rel A B) (a b : A) :
    refines r a b ↔ ∀ q, need r q b → need r q a :=
  ⟨fun h _ k c hc => h c (k c hc), fun h => h (r b) (fun _ x => x)⟩

-- Saturating the opposite side yields a maximal safe pair.
theorem maximal (r : Rel A B) (q : B → Prop) :
    let p := need r q
    let u := use r p
    safe r p u ∧ (∀ b, q b → u b) ∧
      ∀ p' q', safe r p' q' → (∀ a, p a → p' a) → (∀ b, u b → q' b) →
        (∀ a, p' a → p a) ∧ (∀ b, q' b → u b) := by
  intro p u
  have sub : ∀ b, q b → u b := fun b h _ k => k b h
  exact ⟨fun a b h k => k a h,sub,fun _ _ s hp hq =>
    ⟨fun a ha b hb => s a b ha (hq b (sub b hb)),fun b hb a ha => s a b (hp a ha) hb⟩⟩

theorem lost (old new : Rel A B) (q : B → Prop) (a : A) (ok : need old q a) :
    ¬ need new q a ↔ ∃ b, q b ∧ old a b ∧ ¬ new a b := by
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun no => h fun b hb => Classical.byContradiction fun bad => no ⟨b,hb,ok b hb,bad⟩
  · rintro ⟨b,h,_,v⟩ k
    exact v (k b h)

theorem product (r : Rel A B) :
    (∃ (p : A → Prop) (q : B → Prop), ∀ a b, r a b ↔ p a ∧ q b) ↔
    (∀ a b x y, r a b → r x y → r a y) := by
  constructor
  · rintro ⟨p,q,h⟩ a b x y u v
    exact (h _ _).mpr ⟨((h _ _).mp u).1,((h _ _).mp v).2⟩
  · intro h
    exact ⟨fun a => ∃ b, r a b,fun b => ∃ a, r a b,fun a b =>
      ⟨fun k => ⟨⟨b,k⟩,⟨a,k⟩⟩,fun ⟨⟨c,u⟩,⟨d,v⟩⟩ => h a c d b u v⟩⟩
end Contract

namespace Partition
variable {I : Type} {V : I → Type} (r : ((i : I) → V i) → Prop)
abbrev Mask (I : Type) := I → Bool
def mix (s : Mask I) (a b : (i : I) → V i) (i : I) := if s i then a i else b i
def cut (s : Mask I) := ∀ a b, r a → r b → r (mix s a b)
def together (i j : I) := ∀ s, cut r s → s i = s j
theorem equivalence : Equivalence (together r) :=
  ⟨fun _ _ _ => rfl,fun h s hs => (h s hs).symm,fun h k s hs => (h s hs).trans (k s hs)⟩
theorem intersect {s t : Mask I} (u : cut r s) (v : cut r t) :
    cut r (fun i => s i && t i) := by
  intro a b x y
  have e : mix (fun i => s i && t i) a b = mix s (mix t a b) b := by
    funext i; cases h : s i <;> simp [mix,h]
  rw [e]; exact u _ _ (v _ _ x y) y
theorem flip {s : Mask I} (u : cut r s) : cut r (fun i => !(s i)) := by
  intro a b x y
  have e : mix (fun i => !(s i)) a b = mix s b a := by
    funext i; cases h : s i <;> simp [mix,h]
  rw [e]; exact u _ _ y x

theorem isolate (i : I) (xs : List I) :
    ∃ s, cut r s ∧ s i = true ∧ ∀ j ∈ xs, s j = true → together r i j := by
  classical
  induction xs with
  | nil =>
    refine ⟨fun _ => true,?_,rfl,by simp⟩
    intro a b x _
    exact x
  | cons j js ih =>
    obtain ⟨s,hs,hi,h⟩ := ih
    by_cases e : together r i j
    · refine ⟨s,hs,hi,?_⟩
      intro k hk v
      rcases List.mem_cons.mp hk with rfl|m
      · exact e
      · exact h _ m v
    · have sep : ∃ t, cut r t ∧ t i = true ∧ t j = false := by
        apply Classical.byContradiction
        intro no
        apply e
        intro t ht
        cases a : t i <;> cases b : t j
        · rfl
        · exact False.elim (no ⟨_,flip r ht,by simp [a],by simp [b]⟩)
        · exact False.elim (no ⟨_,ht,a,b⟩)
        · rfl
      obtain ⟨t,ht,u,v⟩ := sep
      refine ⟨_,intersect r hs ht,by simp [hi,u],?_⟩
      intro k hk y
      rcases List.mem_cons.mp hk with rfl|m
      · simp [v] at y
      · exact h _ m (Bool.and_eq_true _ _ |>.mp y).1

def fits (i : I) (x : (j : I) → V j) :=
  ∃ a, r a ∧ ∀ j, together r i j → a j = x j

theorem patch (possible : ∃ a, r a) (x : (j : I) → V j)
    (h : ∀ i, fits r i x) (xs : List I) :
    ∃ a, r a ∧ ∀ j ∈ xs, a j = x j := by
      induction xs with
      | nil => exact ⟨possible.choose,possible.choose_spec,by simp⟩
      | cons i is ih =>
        obtain ⟨a,ha,ea⟩ := ih
        obtain ⟨b,hb,eb⟩ := h i
        obtain ⟨s,hs,hi,f⟩ := isolate r i (i :: is)
        refine ⟨_,hs b a hb ha,?_⟩
        intro j hj
        unfold mix
        split
        · exact eb j (f j hj ‹_›)
        · rcases List.mem_cons.mp hj with rfl|m
          · contradiction
          · exact ea j m

def finiteWitness := ∀ x, ¬ r x →
  ∃ xs : List I, ∀ a, (∀ j ∈ xs, a j = x j) → ¬ r a

theorem closedProduct (possible : ∃ a, r a) (w : finiteWitness r)
    (x : (j : I) → V j) : r x ↔ ∀ i, fits r i x := by
  constructor
  · exact fun hx _ => ⟨x,hx,fun _ _ => rfl⟩
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨xs,z⟩ := w x no
    obtain ⟨a,ha,e⟩ := patch r possible x h xs
    exact z a e ha

theorem finest (all : List I) (covers : ∀ i, i ∈ all) (possible : ∃ a, r a)
    (x : (j : I) → V j) : r x ↔ ∀ i, fits r i x := by
  constructor
  · exact fun hx _ => ⟨x,hx,fun _ _ => rfl⟩
  · intro h
    obtain ⟨a,ha,eq⟩ := patch r possible x h all
    rwa [← funext (fun i => eq i (covers i))]
end Partition
end Yuta.B3

namespace Yuta.B3.Partition
variable {I : Type} {V : I → Type} (r : ((i : I) → V i) → Prop)
-- Any exact decomposition by independent teams must keep each class together.
theorem indivisible {Team : Type} (owner : I → Team)
    (p : Team → ((i : I) → V i) → Prop)
    (locality : ∀ t x y, (∀ i, owner i = t → x i = y i) → p t x → p t y)
    (exactly : ∀ x, r x ↔ ∀ t, p t x)
    (i j : I) (h : together r i j) : owner i = owner j := by
  classical
  let s := fun k => decide (owner k = owner i)
  have u : cut r s := by
    intro a b ha hb
    apply (exactly _).mpr
    intro t
    by_cases e : t = owner i
    · exact locality t a _ (fun k hk => by simp [mix,s,hk,e]) ((exactly _).mp ha t)
    · exact locality t b _ (fun k hk => by simp [mix,s,hk,e]) ((exactly _).mp hb t)
  have eq := h s u
  simpa [s,eq_comm] using eq

theorem fitsLocal (i : I) (a b : (i : I) → V i)
    (h : ∀ j, together r i j → a j = b j) (m : fits r i a) : fits r i b := by
  obtain ⟨x,hx,e⟩ := m
  exact ⟨x,hx,fun j k => (e j k).trans (h j k)⟩
end Yuta.B3.Partition

namespace Yuta.B3.State
-- Arbitrary states, environment inputs, nondeterminism, refusal and safety.
variable {S A : Type}
structure System (S A : Type) where
  safe : S → Prop
  allow : S → A → Prop
  step : S → A → S → Prop
variable (d : System S A)
def total (s : S) := ∀ a, d.allow s a → ∃ t, d.step s a t
def localOK (p : S → Prop) := ∀ s, p s → d.safe s ∧ total d s ∧
    ∀ a t, d.allow s a → d.step s a t → p t
inductive Reach (s : S) : S → Prop where
  | start : Reach s s
  | next {u v a} : Reach s u → d.allow u a → d.step u a v → Reach s v
def good (s : S) := ∀ t, Reach d s t → d.safe t ∧ total d t

theorem greatest : localOK d (good d) ∧ ∀ p, localOK d p → ∀ s, p s → good d s := by
  constructor
  · intro s h
    obtain ⟨u,v⟩ := h s .start
    refine ⟨u,v,?_⟩
    intro a t ha ht z hz
    apply h
    induction hz with
    | start => exact .next .start ha ht
    | next _ e r ih => exact .next ih e r
  · intro p l s h t ht
    have v : p t := by
      induction ht with
      | start => exact h
      | next _ e r ih => exact (l _ ih).2.2 _ _ e r
    exact ⟨(l _ v).1,(l _ v).2.1⟩

theorem derive (init : S → Prop) :
    (∀ s, init s → good d s) ↔ ∃ p, localOK d p ∧ ∀ s, init s → p s :=
  ⟨fun h => ⟨_,(greatest d).1,h⟩,fun ⟨p,l,h⟩ s v => (greatest d).2 p l s (h s v)⟩
end Yuta.B3.State

namespace Yuta.B3.Kernel
open K7 K11 K11.Composition K11.Guarantee
def accepts (cs : List Code) (a b : Nat) (goal : Value → Value) :=
  ∀ v, exec 16 cs (stamping a) (stamping b) v = some (goal v)
def order (a b : Nat) (v : Value) := mark b (mark a v)
variable {cs : List Code}
theorem invert (h : Valid cs 0) (a b x y : Nat) :
    accepts cs a b (order x y) ↔ a = x ∧ b = y := by
  have runEq (v : Value) : exec 16 cs (stamping a) (stamping b) v =
      some (order a b v) := correct h _ _ _ _ (by change 7 ≤ 16; decide)
  constructor
  · intro p
    have e := (runEq (.atom 0)).symm.trans (p _)
    simpa [order,mark,and_comm] using e
  · rintro ⟨rfl,rfl⟩; exact runEq

def either (cs : List Code) (a b : Nat) :=
  accepts cs a b (order 1 2) ∨ accepts cs a b (order 2 1)
theorem coupled (h : Valid cs 0) :
    ¬ ∃ (p q : Nat → Prop), ∀ a b, either cs a b ↔ p a ∧ q b := by
  intro e
  have mix := (Contract.product (either cs)).mp e
  have bad := mix 1 2 2 1 (.inl ((invert h ..).mpr ⟨rfl,rfl⟩))
    (.inr ((invert h ..).mpr ⟨rfl,rfl⟩))
  simp [either,invert h] at bad

theorem residual (h : Valid cs 0) (a : Nat) :
    Contract.need (either cs) (fun b => b = 2) a ↔ a = 1 := by
  simp [Contract.need,either,invert h]
theorem impossible (h : Valid cs 0) (a : Nat) :
    ¬ Contract.need (either cs) (fun b => b = 1 ∨ b = 2) a := by
  intro k
  have one := k 1 (.inl rfl)
  have two := k 2 (.inr rfl)
  simp [either,invert h] at one two
  omega

theorem weaker (h : Valid cs 0) (a b : Nat) :
    (∀ v, (exec 16 cs (stamping a) (stamping b) v).isSome = true) := by
  intro v
  rw [correct h _ _ _ _ (by change 7 ≤ 16; decide)]
  rfl
end Yuta.B3.Kernel

namespace Yuta.B3.Contract
variable {A B O : Type}
-- Coarsest lossless public classifier for a fixed acceptance relation.
def row (r : Rel A B) (a : A) : B → Prop := fun b => r a b
theorem least {T : Type} (r : Rel A B) (publish : A → T) (test : T → B → Prop)
    (ok : ∀ a b, test (publish a) b ↔ r a b) (x y : A) (e : publish x = publish y) :
    row r x = row r y := by
  funext b
  apply propext
  change r x b ↔ r y b
  rw [← ok,← ok,e]

-- If all postconditions are allowed, exact observation is recoverable.
theorem distinguish (run : A → B → O) (x y : A) :
    (∀ want, refines (allowed run want) x y) ↔ ∀ b, run x b = run y b := by
  constructor
  · exact fun h b => h (fun c o => o = run y c) b rfl
  · intro h want b
    unfold allowed
    rw [h]; exact id

def lostAt (old new : Rel A B) (p : A → Prop) (q : B → Prop) (a : A) (b : B) :=
  p a ∧ q b ∧ old a b ∧ ¬ new a b

-- With the right team frozen, this is the largest surviving sub-contract.
theorem repair (old new : Rel A B) (p : A → Prop) (q : B → Prop) (h : safe old p q)
    (a : A) :
    (p a ∧ need new q a) ↔ p a ∧ ¬ ∃ b, lostAt old new p q a b := by
  constructor
  · rintro ⟨ha,u⟩
    exact ⟨ha,fun ⟨b,_,v,_,w⟩ => w (u b v)⟩
  · rintro ⟨ha,no⟩
    exact ⟨ha,fun b hb => Classical.byContradiction fun e => no ⟨b,ha,hb,h a b ha hb,e⟩⟩

-- An unrestricted outcome alone cannot determine which combinations are approved.
theorem choiceRequired :
    ∃ (run : Bool → Bool → Unit) (p q : Bool → Unit → Prop),
      allowed run p ≠ allowed run q := by
  refine ⟨fun _ _ => (),fun _ _ => True,fun _ _ => False,?_⟩
  intro eq
  have z : allowed (fun (_ _ : Bool) => ()) (fun _ _ => True) true true := trivial
  rw [eq] at z
  exact z
end Yuta.B3.Contract
#print axioms Yuta.B3.Partition.finest
#print axioms Yuta.B3.Partition.indivisible
#print axioms Yuta.B3.State.derive
#print axioms Yuta.B3.Kernel.invert
#print axioms Yuta.B3.Contract.repair

namespace Yuta.B3.Contract
-- Every broken pair is an edge. Removing variants repairs the contract
-- exactly when the removed vertices cover all broken edges.
theorem cover {A B : Type} (old new : Rel A B) (p : A → Prop) (q : B → Prop)
    (h : safe old p q) (left : A → Prop) (right : B → Prop) :
    safe new (fun a => p a ∧ ¬ left a) (fun b => q b ∧ ¬ right b) ↔
    ∀ a b, lostAt old new p q a b → left a ∨ right b := by
  constructor
  · rintro k a b ⟨u,v,_,w⟩
    by_cases x : left a
    · exact .inl x
    · exact .inr (Classical.byContradiction fun y => w (k a b ⟨u,x⟩ ⟨v,y⟩))
  · rintro k a b ⟨u,x⟩ ⟨v,y⟩
    apply Classical.byContradiction
    intro z
    exact (k a b ⟨u,v,h a b u v,z⟩).elim x y
end Yuta.B3.Contract
#print axioms Yuta.B3.Contract.cover

namespace Yuta.B3.Partition.Infinite
-- Every cut is valid, yet mixing infinitely many local choices can fail.
def finiteSupport (x : Nat → Bool) := ∃ n, ∀ j, n ≤ j → x j = false
theorem every (s : Mask Nat) : cut (V := fun _ => Bool) finiteSupport s := by
  rintro a b ⟨n,u⟩ ⟨m,v⟩
  refine ⟨max n m,fun j h => ?_⟩
  simp [mix,u j (by omega),v j (by omega)]
theorem limit :
    (∀ i, fits (V := fun _ => Bool) finiteSupport i (fun _ => true)) ∧
    ¬ finiteSupport (fun _ => true) := by
  constructor
  · intro i
    let s := fun j => decide (j = i)
    refine ⟨s,⟨i+1,fun j h => by simp [s,show j ≠ i by omega]⟩,?_⟩
    intro j h
    rw [← h s (every s)]
    simp [s]
  · rintro ⟨n,h⟩
    cases h n (by exact Nat.le_refl n)
end Yuta.B3.Partition.Infinite
#print axioms Yuta.B3.Partition.Infinite.limit

namespace Yuta.B3.Coordinates
-- Preserve the exact observation on all four configurations by a bijection.
def obs (x y : Bool) := xor x y
def change (v : Bool × Bool) := (v.1, xor v.1 v.2)
theorem reversible (v : Bool × Bool) : change (change v) = v := by
  obtain ⟨x,y⟩ := v
  cases x <;> cases y <;> rfl
theorem preserves (x y : Bool) : obs (change (x,y)).1 (change (x,y)).2 = y := by
  cases x <;> cases y <;> rfl
theorem coupled :
    ¬ ∃ (p q : Bool → Prop), ∀ x y, (obs x y = true ↔ p x ∧ q y) := by
  intro e
  have k := (Contract.product (fun x y => obs x y = true)).mp e
  cases k true false false true rfl rfl
theorem independent (x y : Bool) :
    obs (change (x,y)).1 (change (x,y)).2 = true ↔ True ∧ y = true := by
  simp [preserves]
end Yuta.B3.Coordinates
#print axioms Yuta.B3.Partition.closedProduct
