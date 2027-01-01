import Yuta.Kernel_CompositionOrigin_SpaceTime

/-! Ordered success tests give residual states. The choice of which words
denote additions is a separate inverse problem. No assumption that time
orientation itself is recoverable from an undirected graph. -/
namespace CompositionOrigin.FromSuccess
variable {A S : Type}
def future (ok : List A → Prop) (p : List A) := fun q => ok (p ++ q)
theorem advance (ok : List A → Prop) (p : List A) (a : A) :
    future ok (p ++ [a]) = (fun q => future ok p (a :: q)) := by
  funext q; simp [future]
theorem minimum (ok : List A → Prop) (code : List A → S) :
    (∃ read : S → List A → Prop, ∀ p q, read (code p) q ↔ ok (p ++ q)) ↔
    ∀ p r, code p = code r → future ok p = future ok r := by
  constructor
  · rintro ⟨read,h⟩ p r eq
    funext q; exact propext ((h p q).symm.trans (eq ▸ h r q : read (code p) q ↔ _))
  · intro h
    refine ⟨fun s q => ∃ p, code p = s ∧ ok (p ++ q),fun p q => ?_⟩
    exact ⟨fun ⟨r,k,u⟩ => (congrFun (h r p k) q).mp u,fun a => ⟨p,rfl,a⟩⟩

variable {B : Type} (e : S) (F : B → S → S)
def Comm (f g : S → S) := ∀ x, f (g x) = g (f x)

/-- Left translations commute and agree with the given actions. -/
def Laws (j : S → S → S) :=
  (∀ x y, Comm (j x) (j y)) ∧ ∀ b x, j (F b e) x = F b x

section
variable {e F} {j : S → S → S} (h : Laws e F j) (onto : ∀ x, ∃ b, F b e = x)
include h onto

theorem Laws.right (x : S) : j x e = x := by
  obtain ⟨b,rfl⟩ := onto x
  exact h.2 b e

theorem Laws.comm (x y : S) : j x y = j y x := by
  simpa only [h.right onto] using h.1 x y e

theorem Laws.unit (x : S) : j e x = x :=
  (h.comm onto e x).trans (h.right onto x)

theorem Laws.assoc (x y z : S) : j (j x y) z = j x (j y z) := by
  rw [h.comm onto _ z,h.1 z x y,h.comm onto z y]

end

/-- Every state is obtained by a single member of F, which can be a whole word. -/
theorem reconstruct (onto : ∀ x, ∃ b, F b e = x) :
    (∀ a b x, F a (F b x) = F b (F a x)) ↔
    ∃ j, Laws e F j ∧ ∀ k, Laws e F k → k = j := by
  constructor
  · intro swap
    let rep := fun x => Classical.choose (onto x)
    have hit (x) : F (rep x) e = x := Classical.choose_spec (onto x)
    let j := fun x => F (rep x)
    have move (x b y) : j x (F b y) = F b (j x y) := swap _ _ _
    have right (x) : j x e = x := hit x
    have action (b x) : j (F b e) x = F b x := by
      calc
        _ = j (F b e) (F (rep x) e) := by rw [hit]
        _ = F (rep x) (F b e) := by rw [move,right]
        _ = _ := by rw [swap,hit]
    refine ⟨j,⟨fun _ _ => swap _ _,action⟩,?_⟩
    intro k h
    funext x y
    exact (congrArg (fun u => k u y) (hit x).symm).trans (h.2 _ _)
  · rintro ⟨j,⟨swap,action⟩,_⟩ u v x
    simpa only [action] using swap (F u e) (F v e) x

def cmd (a s : Bool) := if a then true else !s
theorem observed (p r : List Bool) :
    let accepts := fun p : List Bool => p.foldl (fun s a => cmd a s) false = true
    future accepts p = future accepts r ↔
    p.foldl (fun s a => cmd a s) false = r.foldl (fun s a => cmd a s) false := by
  intro accepts
  constructor
  · intro h
    have t := congrFun h []
    simp [future,accepts] at t
    exact t
  · intro h; funext q; simp [future,accepts,List.foldl_append,h]

def provision (b : Bool) (takeIt : Bool) (s : Bool) := if takeIt then cmd b s else s
theorem ambiguous :
    (∀ b x, ∃ a, provision b a false = x) ∧
    Laws false (provision true) Bool.or ∧
    Laws false (provision false) Bool.xor ∧
    Bool.or true true ≠ Bool.xor true true ∧
    ¬ ∃ j, Laws false cmd j := by
  refine ⟨?_,?_,?_,by decide,?_⟩
  · intro b x; exact ⟨x,by cases b <;> cases x <;> rfl⟩
  · unfold Laws Comm; decide
  · unfold Laws Comm; decide
  · rintro ⟨j,_,h⟩
    have h1 : j true true = false := h false true
    have h2 : j true true = true := h true true
    exact Bool.false_ne_true (h1.symm.trans h2)

def Polar (R : A → A → Prop) (c : A → Bool) := ∀ x y, R x y → c x ≠ c y
theorem flip (R : A → A → Prop) (c : A → Bool) (h : Polar R c) :
    Polar R (fun x => !c x) := by
  intro x y e; simpa using h x y e
theorem anchored (R : A → A → Prop) (c d : A → Bool) (h : Polar R c) (k : Polar R d)
    (root : A) (eq : c root = d root)
    (connected : ∀ P : A → Prop, P root →
      (∀ x y, R x y → (P x ↔ P y)) → ∀ x, P x) : c = d := by
  funext x
  apply connected (fun t => c t = d t) eq _ x
  intro a b r
  have hl := h a b r
  have hr := k a b r
  revert hl hr
  generalize c a = u; generalize c b = v; generalize d a = w; generalize d b = z
  cases u <;> cases v <;> cases w <;> cases z <;> decide

open Yuta.ResourceBalance (Flow)
theorem least (p : Nat → Prop) (ex : ∃ n, p n) :
    ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
  obtain ⟨n,h⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃ k, k < n ∧ p k
    · obtain ⟨k,l,g⟩ := a; exact ih k l g
    · exact ⟨n,h,fun k g => Nat.le_of_not_gt (fun l => a ⟨k,l,g⟩)⟩

/-- A deterministic nonempty nat relation is a Flow exactly when it preserves frames. -/
theorem exactFlow (T : Nat → Nat → Prop) :
    ((∃ n m, T n m) ∧ (∀ n m k, T n m → T n k → m = k) ∧
      ∀ n m f, T n m → T (n+f) (m+f)) ↔
    ∃ u : Flow, T = u.rel ∧ ∀ v : Flow, T = v.rel → v = u := by
  constructor
  · rintro ⟨ex,det,frame⟩
    obtain ⟨n,⟨m,e⟩,small⟩ := least (fun n => ∃ m, T n m) ex
    let u : Flow := ⟨n,m⟩
    have eq : T = u.rel := by
      funext s t
      apply propext
      rw [Flow.frame]
      constructor
      · intro a
        have le := small s ⟨t,a⟩
        have k := frame n m (s-n) e
        rw [Nat.add_sub_of_le le] at k
        exact ⟨s-n,(Nat.add_sub_of_le le).symm,det _ _ _ a k⟩
      · rintro ⟨f,rfl,rfl⟩; exact frame n m f e
    exact ⟨u,eq,fun v h => Flow.faithful v u fun x y => by rw [← h,← eq]⟩
  · rintro ⟨u,rfl,_⟩
    unfold Flow.rel
    exact ⟨⟨u.need,u.give,by omega⟩,by intros; omega,by intros; omega⟩

theorem wipe : ¬ ∃ u : Flow, (fun _ t => t = 0) = u.rel := by
  rintro ⟨u,h⟩
  have k := (exactFlow _).mpr ⟨u,h,fun v e => Flow.faithful v u fun x y => by rw [← e,← h]⟩
  exact absurd (k.2.2 0 0 1 rfl) (by decide)

abbrev State (ok : List A → Prop) := {f : List A → Prop // ∃ p, future ok p = f}
def init (ok : List A → Prop) : State ok := ⟨future ok [],[],rfl⟩
def after (ok : List A → Prop) (w : List A) (s : State ok) : State ok :=
  ⟨fun q => s.val (w ++ q),by
    obtain ⟨p,h⟩ := s.property
    refine ⟨p ++ w,?_⟩
    funext q
    rw [← h]; simp [future]⟩

theorem allWords (ok : List A → Prop) :
    (∀ p u v q : List A, ok (p ++ u ++ v ++ q) ↔ ok (p ++ v ++ u ++ q)) ↔
    ∃ j, Laws (init ok) (after ok) j ∧ ∀ k, Laws (init ok) (after ok) k → k = j := by
  have onto : ∀ s : State ok, ∃ w, after ok w (init ok) = s := by
    rintro ⟨f,p,rfl⟩
    exact ⟨p,rfl⟩
  rw [← reconstruct _ _ onto]
  constructor
  · rintro h a b ⟨_,p,rfl⟩
    apply Subtype.ext; funext q
    change ok (p ++ (b ++ (a ++ q))) = ok (p ++ (a ++ (b ++ q)))
    simpa only [List.append_assoc,eq_iff_iff] using propext (h p b a q)
  · intro h p u v q
    have z := congrArg (fun s : State ok => s.val q) (h v u (after ok p (init ok)))
    change ok (p ++ (u ++ (v ++ q))) = ok (p ++ (v ++ (u ++ q))) at z
    simpa only [List.append_assoc] using z.to_iff

/-! Families are predicates on *functions*, so labels and redundant syntax
have already been forgotten. Full refers to all finite additions, including
the empty one. It does not demand every stock be a primitive. -/
abbrev Family (X : Type) := (X → X) → Prop
structure Full (C : Family S) : Prop where
  covers : ∀ x, ∃ f, C f ∧ f e = x
  swaps : ∀ f g, C f → C g → Comm f g

variable {e : S} {C D : Family S}

theorem extAt (covers : ∀ x, ∃ f, C f ∧ f e = x) {f g : S → S}
    (a : ∀ k, C k → Comm f k) (b : ∀ k, C k → Comm g k)
    (same : f e = g e) : f = g := by
  funext x
  obtain ⟨k,m,rfl⟩ := covers x
  rw [a k m, b k m,same]

/-- A full family is its own centralizer, hence already maximal. -/
theorem Full.test (h : Full e C) (f : S → S) :
    C f ↔ ∀ g, C g → Comm f g := by
  refine ⟨fun a g b => h.swaps f g a b,fun a => ?_⟩
  obtain ⟨g,b,t⟩ := h.covers (f e)
  rw [extAt h.covers a (fun k => h.swaps g k b) t.symm]
  exact b

theorem Full.close (h : Full e C) {f g : S → S} (a : C f) (b : C g) :
    C (f ∘ g) := by
  apply (h.test _).mpr
  intro k w x
  simp only [Function.comp_apply,h.swaps g k b w x,h.swaps f k a w (g x)]

theorem Full.equal (h : Full e C) (k : Full e D) :
    C = D ↔ ∀ f g, C f → D g → Comm f g := by
  constructor
  · rintro rfl; exact h.swaps
  · intro cross
    funext f
    exact propext ⟨fun m => (k.test f).mpr (fun g => cross f g m),
      fun m => (h.test f).mpr (fun g n x => (cross g f n m x).symm)⟩

/-- Checking just the generators works, even before taking word closure. -/
inductive Word (G : Family S) : (S → S) → Prop where
  | empty : Word G id
  | more {f g} : G f → Word G g → Word G (f ∘ g)

theorem generated (G : Family S) (reach : ∀ x, ∃ f, Word G f ∧ f e = x)
    (swap : ∀ f g, G f → G g → Comm f g) :
    ∀ f, Word G f ↔ ∀ g, G g → Comm f g := by
  have extendW (f : S → S) (m : ∀ g, G g → Comm f g) :
      ∀ k, Word G k → Comm f k := by
    intro k hk
    induction hk with
    | empty => exact fun _ => rfl
    | @more a b ha _ ih =>
      intro x
      exact (m a ha (b x)).trans (congrArg a (ih x))
  have h : Full e (Word G) := by
    refine ⟨reach,fun f g a b => extendW f ?_ g b⟩
    exact fun k n x => (extendW k (fun l => swap k l n) f a x).symm
  intro f
  rw [h.test]
  exact ⟨fun m g n => m g (.more n .empty),extendW f⟩

/-- The quantity gained from any starting state equals the amount
produced from empty. The frame itself is conserved. -/
structure Admissible (e : S) (mass : S → Nat)
    (C : Family S) : Prop extends Full e C where
  cancel : ∀ f, C f → Function.Injective f
  balance : ∀ f, C f → ∀ x, mass (f x) = mass (f e) + mass x


/-- Strict conservation on all additions forces every state to have
the same observation as empty. Internal steps can still conserve it. -/
theorem constant {T : Type} (covers : ∀ x, ∃ f, C f ∧ f e = x) (obs : S → T)
    (law : ∀ f, C f → ∀ x, obs (f x) = obs x) (x : S) : obs x = obs e := by
  obtain ⟨f,a,rfl⟩ := covers x
  exact law f a e

section Readings
variable {I : Type} (q : I → S → Nat)
def additive (e : S) (f : S → S) := ∀ i x, q i (f x) = q i (f e) + q i x

/-- No basis of operations is given. Separating readings identify
the translations extensionally, provided one complete model exists. -/
theorem identify (sep : ∀ x y, (∀ i, q i x = q i y) → x = y)
    (covers : ∀ x, ∃ f, C f ∧ f e = x) (law : ∀ f, C f → additive q e f) :
    C = additive q e := by
  funext f
  apply propext
  refine ⟨law f,fun a => ?_⟩
  obtain ⟨g,b,t⟩ := covers (f e)
  have eq : g = f := by
    funext x
    apply sep
    intro i
    rw [law g b i x,a i x,t]
  exact eq ▸ b

/-- Separation turns the coordinate laws into commutation and
cancellation. Neither needs to be imposed on the action family. -/
theorem additive.full (sep : ∀ x y, (∀ i, q i x = q i y) → x = y)
    (covers : ∀ x, ∃ f, additive q e f ∧ f e = x) : Full e (additive q e) := by
  refine ⟨covers,fun f g a b x => sep _ _ fun i => ?_⟩
  rw [a i (g x),b i (f x),a i x,b i x,Nat.add_left_comm]

theorem additive.injective (sep : ∀ x y, (∀ i, q i x = q i y) → x = y)
    {f : S → S} (a : additive q e f) : Function.Injective f := by
  intro x y h
  exact sep _ _ fun i => Nat.add_left_cancel ((a i x).symm.trans
    ((congrArg (q i) h).trans (a i y)))

/-- Existence reduces to coverage by the uniquely identified family. -/
theorem exists_iff (sep : ∀ x y, (∀ i, q i x = q i y) → x = y) :
    (∀ x, ∃ f, additive q e f ∧ f e = x) ↔
    (∀ i, q i e = 0) ∧ ∀ x y, ∃ z, ∀ i, q i z = q i x + q i y := by
  constructor
  · intro covers
    refine ⟨fun i => ?_,fun x y => ?_⟩
    · obtain ⟨f,a,_⟩ := covers e
      exact Nat.add_left_cancel ((a i e).symm.trans (Nat.add_zero _).symm)
    obtain ⟨f,a,rfl⟩ := covers x
    exact ⟨f y,fun i => a i y⟩
  · rintro ⟨zero,plus⟩ x
    let f := fun y => Classical.choose (plus x y)
    have m (y i) : q i (f y) = q i x + q i y := Classical.choose_spec (plus x y) i
    have b : f e = x := sep _ _ (by intro i; rw [m,zero,Nat.add_zero])
    exact ⟨f,fun i y => by rw [b,m],b⟩
end Readings

private theorem zeroIncrement {mass : S → Nat} (h : Full e C)
    (pos : ∀ x, mass x = 0 → x = e) {f : S → S} (a : C f) (z : mass (f e) = 0) : f = id :=
  extAt h.covers (fun k => h.swaps f k a) (fun _ _ _ => rfl) (pos _ z)

namespace Ambiguity
abbrev Stock := Nat × Nat
def weight (x : Stock) := x.1 + x.2
def pre (x y : Stock) := x = y ∨ weight x < weight y
def add (x y : Stock) : Stock := (x.1+y.1,x.2+y.2)
def sets (k : Stock → Stock) : Family Stock := fun f =>
  ∃ x, f = fun y => k (add x (k y))

theorem positive (x : Stock) : weight x = 0 ↔ x = (0,0) := by
  simp [weight,Prod.ext_iff]

theorem model (k : Stock → Stock) (inv : ∀ x, k (k x) = x)
    (w : ∀ x, weight (k x) = weight x) :
    Admissible (0,0) weight (sets k) := by
  have z : k (0,0) = (0,0) := (positive _).mp (w (0,0))
  have total (x y : Stock) : weight (add x y) = weight x + weight y := by
    simp only [weight,add]; omega
  have inj : Function.Injective k := fun x y h => by simpa [inv] using congrArg k h
  constructor
  · constructor
    · intro x
      exact ⟨_,⟨k x,rfl⟩,by simp [z,add,inv]⟩
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ t
      simp only [inv]
      apply congrArg k
      simp only [add,Prod.mk.injEq]; omega
  · rintro _ ⟨x,rfl⟩ a b h
    apply inj
    have hh := inj h
    simp [add] at hh
    exact Prod.ext hh.1 hh.2
  · rintro _ ⟨x,rfl⟩ y
    simp only [w,total]; simp [weight]

def twist (x : Stock) : Stock := if weight x = 2 then (x.2,x.1) else x
theorem mass (x : Stock) : weight (twist x) = weight x := by
  unfold twist; split <;> simp [weight,Nat.add_comm]
theorem twice (x : Stock) : twist (twist x) = x := by
  change (if weight (twist x) = 2 then ((twist x).2,(twist x).1) else twist x) = x
  rw [mass]
  by_cases h : weight x = 2 <;> simp [twist,h]


theorem order (x y z : Stock) :
    pre x x ∧ (pre x y → pre y x → x = y) ∧ (pre x y → pre y z → pre x z) := by
  unfold pre; grind

/-- The same fixed order is reflected, and no addition ever decreases it. -/
theorem strong {K : Family Stock} (a : Admissible (0,0) weight K)
    {f : Stock → Stock} (m : K f) (x y : Stock) :
    (pre (f x) (f y) ↔ pre x y) ∧ pre x (f x) := by
  have inj := a.cancel f m
  constructor
  · unfold pre
    rw [inj.eq_iff,a.balance f m x,a.balance f m y,Nat.add_lt_add_iff_left]
  · by_cases z : weight (f (0,0)) = 0
    · have unit := zeroIncrement a.toFull (fun t => (positive t).mp) m z
      exact Or.inl (by rw [unit]; rfl)
    · right; rw [a.balance f m x]; omega
end Ambiguity

/-- Separately from identifiability of the whole family, what are its
irredundant primitives? -/
def Atom (C : Family S) (f : S → S) :=
  C f ∧ f ≠ id ∧ ∀ g h, C g → C h → f = g ∘ h → g = id ∨ h = id

theorem wordComp {G : Family S} {f g : S → S}
    (u : Word G f) (v : Word G g) : Word G (f ∘ g) := by
  induction u with
  | empty => exact v
  | @more k l a _ ih => exact Word.more (f := k) (g := l ∘ g) a ih

theorem necessary {G : Family S} (all : ∀ f, Word G f ↔ C f)
    {f : S → S} (a : Atom C f) : G f := by
  have w := (all f).mpr a.1
  induction w with
  | empty => exact (a.2.1 rfl).elim
  | @more g h m n ih =>
    have cg : C g := (all g).mp (.more m .empty)
    rcases a.2.2 g h cg ((all h).mp n) rfl with rfl | rfl
    · exact ih a
    · exact m

section Decomposition
variable {mass : S → Nat} (h : Full e C)
    (balance : ∀ f, C f → ∀ x, mass (f x) = mass (f e) + mass x)
    (pos : ∀ x, mass x = 0 → x = e)

include h balance pos

/-- Strictly positive increments guarantee well-founded decomposition.
This asserts uniqueness of the least generating *set*, not of a word. -/
theorem basis :
    ∀ f, Word (Atom C) f ↔ C f := by
  have nz (f) (a : C f) (ne : f ≠ id) : 0 < mass (f e) := by
    apply Nat.pos_of_ne_zero
    intro z
    exact ne (zeroIncrement h pos a z)
  intro f
  constructor
  · intro w
    induction w with
    | empty => exact (h.test id).mpr (fun _ _ _ => rfl)
    | more a _ ih => exact h.close a.1 ih
  · intro a
    generalize eq : mass (f e) = n
    induction n using Nat.strongRecOn generalizing f with
    | ind n ih =>
      by_cases u : f = id
      · subst f; exact .empty
      by_cases d : ∃ g k, C g ∧ C k ∧ f = g ∘ k ∧ g ≠ id ∧ k ≠ id
      · obtain ⟨g,k,b,c,rfl,x,y⟩ := d
        have p := nz g b x
        have q := nz k c y
        change mass (g (k e)) = n at eq
        rw [balance g b] at eq
        exact wordComp (ih (mass (g e)) (by omega) g b rfl)
          (ih (mass (k e)) (by omega) k c rfl)
      · have atom : Atom C f := by
          refine ⟨a,u,fun g k b c t => ?_⟩
          by_cases v : g = id
          · exact Or.inl v
          exact Or.inr (Classical.byContradiction fun w => d ⟨g,k,b,c,t,v,w⟩)
        exact Word.more atom .empty

/-- Weight one is a sufficient witness of indecomposability. -/
theorem unitAtom
    {f : S → S} (a : C f) (one : mass (f e) = 1) : Atom C f := by
  refine ⟨a,?_,?_⟩
  · rintro rfl
    have := balance id a e
    simp only [id_eq] at this one
    omega
  · rintro g k b c rfl
    change mass (g (k e)) = 1 at one
    rw [balance g b] at one
    by_cases z : mass (g e) = 0
    · exact Or.inl (zeroIncrement h pos b z)
    · exact Or.inr (zeroIncrement h pos c (by omega))

end Decomposition

namespace Ambiguity
/-- The generators agree at empty, but differ after a second unit. -/
theorem basisGap :
    ∃ f g, Atom (sets id) f ∧ Atom (sets twist) g ∧
      f (0,0) = g (0,0) ∧ f (1,0) ≠ g (1,0) ∧ ¬ sets twist f ∧ ¬ sets id g := by
  let f := fun y => add (1,0) y
  let g := fun y => twist (add (1,0) (twist y))
  have a := model id (fun _ => rfl) (fun _ => rfl)
  have b := model twist twice mass
  have l : sets id f := ⟨(1,0),rfl⟩
  have r : sets twist g := ⟨(1,0),rfl⟩
  have pos := fun x => (positive x).mp
  have bad : ¬ Comm f g := fun h => (by decide : (2,0) ≠ ((0,2) : Stock)) (h (0,0))
  exact ⟨f,g,unitAtom a.toFull a.balance pos l rfl,unitAtom b.toFull b.balance pos r rfl,rfl,
    (by decide : (2,0) ≠ ((0,2) : Stock)),
    fun t => bad (b.swaps f g t r),fun t => bad (a.swaps f g l t)⟩

theorem five :
    Admissible (0,0) weight (sets id) ∧
    Admissible (0,0) weight (sets twist) ∧
    sets id ≠ sets twist := by
  obtain ⟨f,_,a,_,_,_,bad,_⟩ := basisGap
  exact ⟨model id (fun _ => rfl) (fun _ => rfl),model twist twice mass,
    fun e => bad (e ▸ a.1)⟩
end Ambiguity
end CompositionOrigin.FromSuccess
