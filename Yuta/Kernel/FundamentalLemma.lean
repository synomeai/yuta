import Yuta.Kernel.ReducibleElimination

-- Every typing rule respects the interpretation, for the whole syntax except
-- global names, which are expanded beforehand.
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory

/-- A reading respects conversion, is single-valued and assigns reducibility candidates. -/
structure Tame (I : ReadingOf Expr) : Prop where
  join : ∀ {A B P}, I A P → Join A B → I B P
  same : ∀ {A P Q}, I A P → I A Q → P = Q
  candidate : ∀ {A P}, I A P → Candidate P

end Yuta.Typing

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
  obtain ⟨_,_,_,eq,a,b,c⟩ := h.star.packParts
  cases eq
  exact ⟨a.reds,b.reds,c.reds⟩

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

/-- The two family semantics share these rules. The universe reads closed
types with F, while G may also interpret an open family. -/
private abbrev OpenReading (F G : FamilyRule) := Interpretation G F.level (fun _ => True)

section
variable {F G : FamilyRule}
  (read : ∀ {n A}, F.level n A → SN A ∧ ∃ P, OpenReading F G A P ∧
    ∀ m, n ≤ m → Interpretation F F.level (· < m) A P)
  (tame : Yuta.Typing.Tame (OpenReading F G))
include tame

include read in
theorem abstraction {g a i b e u k}
    (l : ∀ s, Unary (OpenReading F G) s g → Member (OpenReading F G) (run s (.univ i)) (run s a))
    (r : ∀ s, Unary (OpenReading F G) s (⟨b,a⟩::g) → Member (OpenReading F G) (run s u) (run s e)) :
    ∀ s, Unary (OpenReading F G) s g → Member (OpenReading F G) (run s (.pi k b a u)) (run s (.lam k b a e)) := by
  intro s v
  simp only [runPi,runLam]
  have m := Logical.Member.universe (l s v)
  obtain ⟨sa,P,hP,_⟩ := read m
  have body : ∀ x, P x → ∃ Q, OpenReading F G (Yuta.Term.subst [x] (run (up s) u)) Q ∧
      Q (Yuta.Term.subst [x] (run (up s) e)) := by
    intro x hx
    obtain ⟨Q,q,m⟩ := r (Yuta.Metatheory.Sub.put s x) (v.snoc hP hx)
    rw [Compute.beta,Compute.beta]; exact ⟨Q,q,m⟩
  refine ⟨_,.pi (fun x Q => P x ∧ OpenReading F G (Yuta.Term.subst [x] (run (up s) u)) Q) hP
    (fun x hx => (body x hx).imp fun _ h => ⟨hx,h.1⟩) fun _ _ h => h.2,?_⟩
  rintro x hx Q ⟨_,q⟩
  obtain ⟨Q',q',n⟩ := body x hx
  cases tame.same q q'
  obtain ⟨_,q₀,n₀⟩ := body _ ((tame.candidate hP).var 0)
  exact (tame.candidate q).beta sa (reflectPlug ((tame.candidate q₀).strong n₀))
    ((tame.candidate hP).strong hx) n

theorem application {g f ty k b a e x} (w : Join ty (.pi k b a e))
    (l : ∀ s, Unary (OpenReading F G) s g → Member (OpenReading F G) (run s ty) (run s f))
    (r : ∀ s, Unary (OpenReading F G) s g → Args (OpenReading F G) [] (tel s [⟨b,a⟩]) [run s x]) :
    ∀ s, Unary (OpenReading F G) s g → Member (OpenReading F G) (run s (Yuta.Term.subst [x] e)) (run s (.app f x)) := by
  intro s v
  obtain ⟨P,p,m⟩ := l s v
  have p' := tame.join p (w.runBoth s)
  rw [runPi] at p'
  obtain ⟨P',R,a,t,q,rfl⟩ := p'.ofPi
  cases r s v with
  | cons x n _ =>
    simp only [runEmpty,id_eq,onBinder] at x
    cases tame.same a x
    obtain ⟨Q,hQ⟩ := t _ n
    refine ⟨Q,?_,by rw [runApp]; exact m _ n _ hQ⟩
    rw [runSub]
    exact q _ _ hQ

include read in
theorem pair {g ty i b c a body x y} (w : Join ty (.sigma b c a body))
    (l : ∀ s, Unary (OpenReading F G) s g → Member (OpenReading F G) (run s (.univ i)) (run s ty))
    (r : ∀ s, Unary (OpenReading F G) s g → Args (OpenReading F G) [] (tel s [⟨b,a⟩,⟨c,body⟩]) [run s x,run s y]) :
    ∀ s, Unary (OpenReading F G) s g → Member (OpenReading F G) (run s ty) (run s (.pack ty x y)) := by
  intro s v
  have m := Logical.Member.universe (l s v)
  obtain ⟨ss,P,hP,_⟩ := read m
  refine ⟨P,hP,?_⟩
  have j := w.runBoth s
  have p' := tame.join hP j
  rw [runSigma] at p' j
  obtain ⟨P',R,a,t,q,rfl⟩ := p'.ofSigma
  cases r s v with
  | cons x n rest =>
    cases rest with
    | cons y k _ =>
      simp only [runEmpty,id_eq,onBinder] at x y
      cases tame.same a x
      rw [runPack]
      refine ⟨ss.triple ((tame.candidate x).strong n) ((tame.candidate y).strong k),?_⟩
      intro s' x' y' red
      obtain ⟨rs,rx,ry⟩ := red.packParts
      refine ⟨rs.star.join.symm.trans j,(tame.candidate x).many n rx,fun Q hQ => ?_⟩
      have e : Join (Yuta.Term.subst [_] (run (up s) body)) (Yuta.Term.subst [x'] (run (up s) body)) :=
        rx.star.join.map (fun z => Yuta.Term.subst [z] (run (up s) body)) (fun h => (Par.same _).inst (.cons h .nil))
      cases tame.same (tame.join y e) (q _ _ hQ)
      exact (tame.candidate y).many k ry

include read in
theorem unpack {g x ty b c a u m lv e} (w : Join ty (.sigma b c a u))
    (l : ∀ s, Unary (OpenReading F G) s g → Member (OpenReading F G) (run s ty) (run s x))
    (r : ∀ s, Unary (OpenReading F G) s (.index ty::g) → Member (OpenReading F G) (run s (.univ lv)) (run s m))
    (z : ∀ s, Unary (OpenReading F G) s (⟨c,u⟩::⟨b,a⟩::g) → Member (OpenReading F G) (run s (exposePair ty m)) (run s e)) :
    ∀ s, Unary (OpenReading F G) s g → Member (OpenReading F G) (run s (Yuta.Term.subst [x] m)) (run s (.split x m e)) := by
  intro s v
  obtain ⟨P,p,hx⟩ := l s v
  have motive : ∀ y, P y → F.level lv (Yuta.Term.subst [y] (run (up s) m)) := by
    intro y hy
    rw [Compute.beta]
    exact Logical.Member.universe (r _ (v.snoc p hy))
  obtain ⟨_,Q,hQ,_⟩ := read (motive _ hx)
  refine ⟨Q,by rw [runSub]; exact hQ,?_⟩
  have p' := tame.join p (w.runBoth s)
  rw [runSigma] at p'
  obtain ⟨P',R,ha,t,q,rfl⟩ := p'.ofSigma
  replace ha : OpenReading F G _ P' := ha
  replace q : ∀ y Q, R y Q → OpenReading F G _ Q := q
  have body : ∀ y z' Q, P' y → R y Q → Q z' → ∃ B,
      OpenReading F G (Yuta.Term.subst [.pack (run s ty) y z'] (run (up s) m)) B ∧
        B (Yuta.Term.subst [z',y] (run (up (up s)) e)) := by
    intro y z' Q hy hQ hz
    have second := q _ _ hQ
    rw [Compute.beta] at second
    obtain ⟨B,hB,n⟩ := z (Yuta.Metatheory.Sub.put (Yuta.Metatheory.Sub.put s y) z') ((v.snoc ha hy).snoc second hz)
    rw [← Compute.two] at hB n
    rw [runExpose,unpack_expose] at hB
    exact ⟨B,hB,n⟩
  have cx := tame.candidate p
  have v0 := (tame.candidate ha).var 0
  obtain ⟨Q0,hQ0⟩ := t _ v0
  obtain ⟨B0,hB0,n0⟩ := body _ _ _ v0 hQ0 ((tame.candidate (q _ _ hQ0)).var 0)
  rw [runSplit]
  refine (tame.candidate hQ).split (cx.strong hx) (reflectPlug (FamilyRule.levelIff.mp (motive _ (cx.var 0))).1)
    (reflectPlug ((tame.candidate hB0).strong n0)) ?_
  intro s' y z' red
  obtain ⟨js,hy,hz⟩ := hx.2 _ _ _ red
  obtain ⟨Q1,hQ1⟩ := t _ hy
  obtain ⟨B,hB,n⟩ := body y z' Q1 hy hQ1 (hz _ hQ1)
  have jt : Join (run s ty) s' := by
    have := w.runBoth s
    rw [runSigma] at this
    exact this.trans js.symm
  have e1 : Join (.pack (run s ty) y z') (run s x) :=
    (jt.map (fun w => .pack w y z') (fun h => .pack h (.same _) (.same _))).trans red.star.join.symm
  have e2 := e1.map (fun w => Yuta.Term.subst [w] (run (up s) m)) (fun h => (Par.same _).inst (.cons h .nil))
  cases tame.same (tame.join hB e2) hQ
  exact n

end

/-- Lift the fundamental lemma through a dependent telescope. -/
theorem arguments {I : ReadingOf Expr} {R : Yuta.Typing.Resolution} {d g seen bs xs}
    (fund : ∀ {t a}, Yuta.Typing.TypesWith R d g t a → ∀ s, Unary I s g → Member I (run s a) (run s t))
    (j : Yuta.Typing.InstsWith R d g seen bs xs) (s : Sub) (v : Unary I s g) :
    Args I (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)) := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a k =>
      obtain ⟨P,p,m⟩ := fund a s v
      rw [runSub] at p
      exact .cons p m (ih k)

end Logical

theorem Args.strong {I : Expr → Pred → Prop} (c : ∀ A P, I A P → Candidate P) {seen bs xs}
    (h : Args I seen bs xs) : ∀ x ∈ xs, SN x := by
  induction h with
  | nil => simp
  | cons a b _ ih => exact List.forall_mem_cons.mpr ⟨(c _ _ a).strong b,ih⟩

end Yuta.Metatheory
