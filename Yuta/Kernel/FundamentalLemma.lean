import Yuta.Kernel.ReducibleElimination

-- Every typing rule respects the interpretation, for the whole syntax except
-- global names, which are expanded beforehand.
namespace Yuta.Metatheory
open Yuta.Term Expr

/-! A relation may compare coordinates, or require reducibility separately
at each coordinate. Both use the same substitution and context rules. -/
namespace Logical
variable {ι : Type}

abbrev Member {X : Type} (I : ReadingOf X) (A t : X) := ∃ P, I A P ∧ P t

abbrev Valid (R : (ι → Expr) → (ι → Expr) → Prop) (s : ι → Sub) (g : Ctx) :=
  ∀ (i : Nat) (b : Binder), g[i]? = some b →
    R (fun k => run (s k) (lift (i+1) b.ty)) (fun k => s k i)

abbrev image (s : ι → Sub) (t : Expr) := fun k => run (s k) t

abbrev Preserves (I : ReadingOf (ι → Expr)) (g : Ctx) (t a : Expr) :=
  ∀ s, Valid (Member I) s g → Member I (image s a) (image s t)

theorem Valid.extend {R : (ι → Expr) → (ι → Expr) → Prop} {s g a b x}
    (v : Valid R s g) (m : R (fun k => run (s k) a) x) :
    Valid R (fun k => Yuta.Metatheory.Sub.put (s k) (x k)) (⟨b,a⟩::g) := by
  intro i c e
  cases i with
  | zero => cases e; simp only [Nat.zero_add,snocLift]; exact m
  | succ i =>
    rw [show lift (i+1+1) c.ty = lift 1 (lift (i+1) c.ty) from (lift_add _ _ _).symm]
    simp only [snocLift]
    exact v i c e

/-- Reduce one coordinate. The other terms, including their annotations,
are unchanged. This works for arbitrary index types. -/
def Step (x y : ι → Expr) :=
  ∃ i, Red (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j

theorem Step.replace {x : ι → Expr} {i : ι} {v} (r : Red (x i) v) :
    ∃ y, Step x y ∧ y i = v ∧ ∀ j, j ≠ i → y j = x j := by
  classical
  let y := fun j => if j = i then v else x j
  have e : ∀ j, j ≠ i → y j = x j := fun j h => by simp [y,h]
  exact ⟨y,⟨i,by simpa [y] using r,e⟩,by simp [y],e⟩

abbrev Normal (x : ι → Expr) := ∀ i, SN (x i)
abbrev Neutral (x : ι → Expr) := ∀ i, inert (x i) = true
abbrev TupleCandidate (P : (ι → Expr) → Prop) := Reducible Step Normal Neutral P

theorem tuple {P : ι → Pred} (c : ∀ i, Candidate (P i)) :
    TupleCandidate (fun x => ∀ i, P i (x i)) := by
  refine ⟨fun h i => (c i).strong (h i),?_,?_⟩
  · rintro x y ⟨i,r,e⟩ h j
    by_cases a : j = i
    · subst j; exact (c i).closed r (h i)
    · rw [e j a]; exact h j
  · intro x n h i
    apply (c i).expand (n i)
    intro u r
    obtain ⟨y,w,e,_⟩ := Step.replace r
    exact e ▸ h y w i

/-- Accessibility for interleaving reductions on a finite set of coordinates.
Pointwise normalization alone does not bound an infinite interleaving. -/
theorem Normal.acc {x : ι → Expr} (n : Normal x) (is : List ι) (cover : ∀ i, i ∈ is) :
    Acc (fun y x => Step x y) x := by
  let move := fun (js : List ι) (y x : ι → Expr) =>
    ∃ i, i ∈ js ∧ Red (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j
  have finite : ∀ js t, Normal t → Acc (move js) t := by
    intro js
    induction js with
    | nil => exact fun _ _ => .intro _ fun _ ⟨_,h,_⟩ => nomatch h
    | cons i js tail =>
      intro t nt
      have hi := nt i
      generalize e : t i = v at hi
      induction hi generalizing t with
      | intro v _ next =>
        induction tail t nt with
        | intro t _ rest =>
          refine .intro _ ?_
          rintro u ⟨j,m,r,h⟩
          have nu := (tuple (P := fun _ => SN) fun _ => strongCandidate).closed ⟨j,r,h⟩ nt
          by_cases a : j = i
          · subst j; exact next _ (e ▸ r) u nu rfl
          · exact rest u ⟨j,(List.mem_cons.mp m).resolve_left a,r,h⟩ nu ((h i (Ne.symm a)).trans e)
  have h := finite is x n
  clear n
  induction h with
  | intro t _ ih =>
    exact .intro _ fun u ⟨i,r,h⟩ => ih u ⟨i,cover i,r,h⟩

theorem candidate_iff {P : Pred} :
    Candidate P ↔ TupleCandidate (fun x : Unit → Expr => P (x ())) := by
  constructor
  · intro c
    have e : (fun x : Unit → Expr => P (x ())) = fun x => ∀ i, P (x i) :=
      funext fun x => propext ⟨fun m _ => m,fun m => m ()⟩
    rw [e]
    exact tuple (P := fun _ => P) fun _ => c
  · intro c
    refine ⟨fun {t} m => c.strong (t := fun _ => t) m (),?_,?_⟩
    · intro t u r h
      exact c.closed (t := fun _ => t) (u := fun _ => u) ⟨(),r,fun _ ne => (ne rfl).elim⟩ h
    · intro t n h
      exact c.expand (t := fun _ => t) (fun _ => n) fun u ⟨_,r,_⟩ => h (u ()) r

/-- The product reading does not identify convertible terms. Each component
retains its own candidate, including strong normalization. -/
def product (I : ReadingOf Expr) : ReadingOf (ι → Expr) := fun A R =>
  ∃ P : ι → Pred, (∀ k, I (A k) (P k)) ∧ R = fun x => ∀ k, P k (x k)

variable {I : ReadingOf Expr}

theorem product_candidate {A : ι → Expr} {R}
    (c : ∀ {B P}, I B P → Candidate P) (r : product I A R) : TupleCandidate R := by
  obtain ⟨P,p,rfl⟩ := r
  exact tuple fun k => c (p k)

theorem product_iff {A x : ι → Expr} :
    Member (product I) A x ↔ ∀ k, Member I (A k) (x k) := by
  constructor
  · rintro ⟨_,⟨P,h,rfl⟩,m⟩ k
    exact ⟨P k,h k,m k⟩
  · intro m
    obtain ⟨P,h⟩ := Classical.skolem.mp m
    exact ⟨_,⟨P,fun k => (h k).1,rfl⟩,fun k => (h k).2⟩

theorem singleton {A : Unit → Expr} {R : (Unit → Expr) → Prop} :
    product I A R ↔ I (A ()) (fun x => R fun _ => x) := by
  constructor
  · rintro ⟨P,h,rfl⟩
    have e : (fun x => ∀ k, P k x) = P () := funext fun _ => propext ⟨fun f => f (),fun p _ => p⟩
    exact e.symm ▸ h ()
  · intro h
    exact ⟨fun _ x => R (fun _ => x),fun _ => h,funext fun _ => propext ⟨fun p _ => p,fun f => f ()⟩⟩

abbrev Unary (I : ReadingOf Expr) (s : Sub) :=
  Valid (ι := Unit) (fun A x => Member I (A ()) (x ())) (fun _ => s)

theorem valid_iff {s : ι → Sub} {g} :
    Valid (Member (product I)) s g ↔ ∀ k, Unary I (s k) g :=
  ⟨fun v k i b e => product_iff.mp (v i b e) k,
   fun v i b e => product_iff.mpr fun k => v k i b e⟩

theorem componentwise {g t a} (h : ∀ s, Unary I s g → Member I (run s a) (run s t)) :
    Preserves (ι := ι) (product I) g t a :=
  fun s v => product_iff.mpr fun k => h (s k) (valid_iff.mp v k)

theorem atUnit {g t a} (h : Preserves (ι := Unit) (product I) g t a)
    (s : Sub) (v : Unary I s g) : Member I (run s a) (run s t) := by
  obtain ⟨R,r,m⟩ := h (fun _ => s) (valid_iff.mpr fun _ => v)
  exact ⟨_,singleton.mp r,m⟩

theorem Unary.snoc {s g a b x P} (v : Unary I s g) (h : I (run s a) P) (m : P x) :
    Unary I (Yuta.Metatheory.Sub.put s x) (⟨b,a⟩::g) :=
  Valid.extend (ι := Unit) (R := fun A t => Member I (A ()) (t ()))
    (s := fun _ => s) (a := a) (x := fun _ => x) v ⟨P,h,m⟩

theorem Unary.snocVar {g k a b P}
    (v : Unary I (fun i => .var (i+(k+1))) g)
    (h : I (run (fun i => .var (i+(k+1))) a) P) (c : Candidate P) :
    Unary I (fun i => .var (i+k)) (⟨b,a⟩::g) := by
  have eq : Yuta.Metatheory.Sub.put (fun i => .var (i+(k+1))) (.var k) = fun i => .var (i+k) := by
    funext i
    cases i with
    | zero => simp [Yuta.Metatheory.Sub.put]
    | succ i => simp only [Yuta.Metatheory.Sub.put]; congr 1; omega
  exact eq ▸ v.snoc h (c.var k)

end Logical

abbrev Valid (M : Model) := Logical.Unary (Means M)

theorem SN.binder {a : Expr} (f : Expr → Expr → Expr) {e : Expr} (sa : SN a) (se : SN e)
    (inv : ∀ {a e u}, Red (f a e) u → (∃ a', u = f a' e ∧ Red a a') ∨ (∃ e', u = f a e' ∧ Red e e')) :
    SN (f a e) := by
  induction sa generalizing e with
  | intro a ha ia =>
    induction se with
    | intro e he ie =>
      refine .intro _ fun u r => ?_
      rcases inv r with ⟨_,rfl,k⟩ | ⟨_,rfl,k⟩
      · exact ia _ k (.intro _ he)
      · exact ie _ k

theorem SN.triple {s x y : Expr} (hs : SN s) (hx : SN x) (hy : SN y) : SN (.pack s x y) := by
  induction hs generalizing x y with
  | intro s hs is =>
    induction hx generalizing y with
    | intro x hx ix =>
      induction hy with
      | intro y hy iy =>
        refine .intro _ fun u r => ?_
        cases r with
        | packS r => exact is _ r (.intro _ hx) (.intro _ hy)
        | packL r => exact ix _ r (.intro _ hy)
        | packR r => exact iy _ r

theorem SN.constructor {xs : List Expr} (h : ∀ x ∈ xs, SN x) (key : String) (j : Nat) :
    SN (.intro key j xs) := by
  have q := SN.family h ""
  clear h
  generalize e : Expr.fam "" xs = w at q
  induction q generalizing xs with
  | intro w _ ih =>
    subst e
    refine .intro _ fun u r => ?_
    cases r with
    | intro r => exact ih _ (.fam (key := "") r) rfl

theorem Reds.packParts {s x y s' x' y'} (h : Reds (.pack s x y) (.pack s' x' y')) :
    Reds s s' ∧ Reds x x' ∧ Reds y y' := by
  generalize e : Expr.pack s x y = t at h
  generalize e' : Expr.pack s' x' y' = u at h
  induction h generalizing s x y with
  | refl => subst e; cases e'; exact ⟨.refl,.refl,.refl⟩
  | cons r _ ih =>
    subst e
    cases r with
    | packS r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨.cons r a,b,c⟩
    | packL r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨a,.cons r b,c⟩
    | packR r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨a,b,.cons r c⟩

theorem Candidate.split {Q : Pred} (c : Candidate Q) {x m e} (sx : SN x) (sm : SN m) (se : SN e)
    (h : ∀ s u v, Reds x (.pack s u v) → Q (Yuta.Term.subst [v,u] e)) : Q (.split x m e) := by
  induction sx generalizing m e with
  | intro x hx ix =>
    induction sm generalizing e with
    | intro m hm im =>
      induction se with
      | intro e he ie =>
        refine c.expand rfl fun u r => ?_
        cases r with
        | pair => exact h _ _ _ .refl
        | splitX r => exact ix _ r (.intro _ hm) (.intro _ he) fun s u v w => h s u v (.cons r w)
        | splitM r => exact im _ r (.intro _ he) h
        | splitT r => exact ie _ r fun s u v w => c.many (h s u v w) (r.par.inst (.same _)).reds

theorem reflectPlug {xs : List Expr} {t : Expr} (h : SN (Yuta.Term.subst xs t)) : SN t :=
  h.reflect _ fun r => by rw [← runPlug]; exact r.run _

namespace Logical

theorem Member.universe {F : FamilyRule} {S : Nat → Pred} {s : Sub} {a i}
    (h : Member (Interpretation F S (fun _ => True)) (run s (.univ i)) a) : S i a := by
  obtain ⟨_,p,m⟩ := h
  rw [runUniv] at p
  cases p.ofUniv.1
  exact m

/-- Π and Σ use the same domain and fiber readings at the larger universe.
The open interpretation may admit more families than the universe itself. -/
theorem formation {F G : FamilyRule}
    (read : ∀ {n A}, F.level n A → SN A ∧ ∃ P, Interpretation G F.level (fun _ => True) A P ∧
      ∀ m, n ≤ m → Interpretation F F.level (· < m) A P)
    (candidate : ∀ {A P}, Interpretation G F.level (fun _ => True) A P → Candidate P)
    {g a b u i j}
    (l : ∀ s, Unary (Interpretation G F.level (fun _ => True)) s g →
      Member (Interpretation G F.level (fun _ => True)) (run s (.univ i)) (run s a))
    (r : ∀ s, Unary (Interpretation G F.level (fun _ => True)) s (⟨b,a⟩::g) →
      Member (Interpretation G F.level (fun _ => True)) (run s (.univ j)) (run s u))
    {s} (v : Unary (Interpretation G F.level (fun _ => True)) s g) :
    (∀ k, F.level (max i j) (.pi k b (run s a) (run (up s) u))) ∧
    (∀ c, F.level (max i j) (.sigma b c (run s a) (run (up s) u))) := by
  obtain ⟨sa,P,hP,liftP⟩ := read (Member.universe (l s v))
  have body : ∀ x, P x → F.level j (Yuta.Term.subst [x] (run (up s) u)) := by
    intro x hx
    rw [Compute.beta]
    exact Member.universe (r _ (v.snoc hP hx))
  have sn := reflectPlug (FamilyRule.levelIff.mp (body _ ((candidate hP).var 0))).1
  let R := fun x Q => P x ∧ Interpretation F F.level (· < max i j) (Yuta.Term.subst [x] (run (up s) u)) Q
  have fibers : ∀ x, P x → ∃ Q, R x Q := by
    intro x hx
    obtain ⟨_,Q,_,z⟩ := read (body x hx)
    exact ⟨Q,hx,z _ (Nat.le_max_right _ _)⟩
  have dom := liftP _ (Nat.le_max_left i j)
  constructor
  · intro k
    refine FamilyRule.levelIff.mpr ⟨SN.binder (.pi k b) sa sn ?_,_,.pi R dom fibers fun _ _ h => h.2⟩
    intro _ _ _ red; cases red with
    | piL r => exact .inl ⟨_,rfl,r⟩
    | piR r => exact .inr ⟨_,rfl,r⟩
  · intro c
    refine FamilyRule.levelIff.mpr ⟨SN.binder (.sigma b c) sa sn ?_,_,.sigma R dom fibers fun _ _ h => h.2⟩
    intro _ _ _ red; cases red with
    | sigmaL r => exact .inl ⟨_,rfl,r⟩
    | sigmaR r => exact .inr ⟨_,rfl,r⟩

end Logical

theorem Args.strong {I : Expr → Pred → Prop} (c : ∀ A P, I A P → Candidate P) {seen bs xs}
    (h : Args I seen bs xs) : ∀ x ∈ xs, SN x := by
  induction h with
  | nil => simp
  | cons a b _ ih => exact List.forall_mem_cons.mpr ⟨(c _ _ a).strong b,ih⟩

-- Binding a variable in a type of level l.
theorem Level.open {M : Model} (good : M.Good) {l a P} (h : Level M l a) (p : Means M a P) :
    SN a ∧ Candidate P ∧ ∀ m, l ≤ m → Interp M (Level M) (· < m) M.known a P := by
  obtain ⟨s,Q,q,z⟩ := h.means
  cases p.unique good q
  exact ⟨s,q.candidate good,z⟩

end Yuta.Metatheory
