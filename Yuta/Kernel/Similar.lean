import Yuta.Kernel.Sharing
import Yuta.Kernel.SigAction
import Yuta.Kernel.ResourceSteps
import Yuta.Kernel.Signature
import Yuta.Kernel.Inversion
import Yuta.Kernel.NormalForm
import Yuta.Kernel.Payload
import Yuta.Kernel.ComputeSoundness

/-! Compare by parts first where the blocking names agree. If that fails,
try comparing by parts regardless of names. Each search can use `budget`
steps before we fall back to normalizing both sides (`equalAgrees`). -/
namespace Yuta.Metatheory.Names
attribute [local csimp] Yuta.Term.Shared.comparison_eq
open Yuta.Term Yuta.Metatheory Expr

def Same (θ : SigMap) (a b : Expr) : Prop := Join (θ.act a) (θ.act b)

/-- The body of a constant that a view shows, with its place in the column. -/
abbrev Bodies := String → Option (Nat × Expr)

/-- The head form of a term. Definitions are unfolded only when `δ` gives them. -/
def weak (δ : Bodies) : Nat → Expr → Expr
  | 0,t => t
  | n+1,.app f x => match weak δ n f with
    | .lam _ _ _ b => weak δ n (Yuta.Term.subst [x] b)
    | f => .app f x
  | n+1,.split x m b => match weak δ n x with
    | .pack _ y z => weak δ n (Yuta.Term.subst [z,y] b)
    | x => .split x m b
  | n+1,.elim k p m bs x =>
    let x := weak δ n x
    match step (.elim k p m bs x) with
    | some u => weak δ n u
    | none => .elim k p m bs x
  | n+1,.global k => match δ k with | some (_,t) => weak δ n t | none => .global k
  | _+1,t => t

/-- The constant that blocks a head form. -/
def blocks : Expr → Option String
  | .global k => some k
  | .app f _ => blocks f
  | .split x _ _ | .elim _ _ _ _ x => blocks x
  | _ => none

/-- Unfold that constant once. -/
def reveal (δ : Bodies) : Expr → Expr
  | .global k => (δ k).elim (.global k) (·.2)
  | .app f x => .app (reveal δ f) x
  | .split x m b => .split (reveal δ x) m b
  | .elim k p m bs x => .elim k p m bs (reveal δ x)
  | t => t

def age (δ : Bodies) (t : Expr) : Option Nat := do return (← δ (← blocks t)).1

def none_ : Bodies := fun _ => none

abbrev Count := StateM Nat
def tick : Count Bool := fun n => (n != 0,n-1)
def both (a b : Count Bool) : Count Bool := do if ← a then b else pure false

def pairwise (go : Expr → Expr → Count Bool) : List Expr → List Expr → Count Bool
  | [],[] => pure true
  | x::xs,y::ys => both (go x y) (pairwise go xs ys)
  | _,_ => pure false

/-- Compare the parts of two head forms. -/
def parts (go : Expr → Expr → Count Bool) : Expr → Expr → Count Bool
  | .pi k b a t,.pi k' b' a' t' | .lam k b a t,.lam k' b' a' t' =>
    if k = k' ∧ b = b' then both (go a a') (go t t') else pure false
  | .sigma b c a t,.sigma b' c' a' t' => if b = b' ∧ c = c' then both (go a a') (go t t') else pure false
  | .app f x,.app f' x' => both (go f f') (go x x')
  | .pack s x y,.pack s' x' y' | .split s x y,.split s' x' y' => both (go s s') (both (go x x') (go y y'))
  | .fam k xs,.fam k' xs' => if k = k' then pairwise go xs xs' else pure false
  | .intro k j xs,.intro k' j' xs' => if k = k' ∧ j = j' then pairwise go xs xs' else pure false
  | .elim k p m bs x,.elim k' p' m' bs' x' =>
    if k = k' ∧ p = p' then both (go x x') (both (go m m') (pairwise go bs bs')) else pure false
  | _,_ => pure false

/-- `true` only for equal terms. `false` says nothing. -/
def similarBy (tryParts : Expr → Expr → Bool) (δ : Bodies) : Nat → Expr → Expr → Count Bool
  | 0,_,_ => pure false
  | n+1,a,b => do
    if a == b then return true
    unless ← tick do return false
    let a := weak none_ n a
    let b := weak none_ n b
    if a == b then return true
    if ← (if tryParts a b then parts (similarBy tryParts δ n) a b else pure false) then return true
    match age δ a,age δ b with
    | some i,some j =>
      similarBy tryParts δ n (if j ≤ i then reveal δ a else a) (if i ≤ j then reveal δ b else b)
    | some _,none => similarBy tryParts δ n (reveal δ a) b
    | none,some _ => similarBy tryParts δ n a (reveal δ b)
    | none,none => return false

/-- A failed search says nothing. Give the second search its own copy of the
initial budget, only at the outermost comparison. -/
def retry (first second : Count Bool) : Count Bool := fun s =>
  let r := first s
  if r.1 then r else second s

theorem retry_true (x y : Count Bool) (s : Nat) :
    (retry x y s).1 = true ↔ (x s).1 = true ∨ (y s).1 = true := by
  cases e : (x s).1 <;> simp [retry,e]

/-- Different heads often hide a short unfolding. But unfolding can duplicate
arguments or cost depth on every application, so retain congruence as a fallback. -/
def similar (δ : Bodies) (n : Nat) (a b : Expr) : Count Bool :=
  retry (similarBy (fun x y => blocks x == blocks y) δ n a b)
    (similarBy (fun _ _ => true) δ n a b)

/-- What the bodies and a view have in common. -/
structure Reads (θ : SigMap) (δ : Bodies) : Prop where
  closed : θ.Closed
  body : ∀ k i t, δ k = some (i,t) → θ.glob k = θ.act t

variable {θ : SigMap} {δ : Bodies}

theorem Same.refl (a) : Same θ a a := Join.refl _
theorem Same.symm {a b} (h : Same θ a b) : Same θ b a := Join.symm h
theorem Same.trans {a b c} (h : Same θ a b) (k : Same θ b c) : Same θ a c := Join.trans h k
theorem Same.reduce {a b} (cl : θ.Closed) (h : Star a b) : Same θ a b := (SigMap.star cl h).join

theorem Same.two {a a' b b'} (f : Expr → Expr → Expr) (h : Same θ a a') (k : Same θ b b')
    (e : ∀ x y, θ.act (f x y) = f (θ.act x) (θ.act y))
    (l : ∀ {u v y}, Par u v → Par (f u y) (f v y)) (r : ∀ {x u v}, Par u v → Par (f x u) (f x v)) :
    Same θ (f a b) (f a' b') := by
  unfold Same at *
  rw [e,e]
  exact (Join.map h (f · (θ.act b)) l).trans (Join.map k (f (θ.act a') ·) r)

theorem Same.three {a a' b b' c c'} (f : Expr → Expr → Expr → Expr) (h : Same θ a a') (k : Same θ b b') (w : Same θ c c')
    (e : ∀ x y z, θ.act (f x y z) = f (θ.act x) (θ.act y) (θ.act z))
    (l : ∀ {u v y z}, Par u v → Par (f u y z) (f v y z)) (m : ∀ {x u v z}, Par u v → Par (f x u z) (f x v z))
    (r : ∀ {x y u v}, Par u v → Par (f x y u) (f x y v)) : Same θ (f a b c) (f a' b' c') := by
  unfold Same at *
  rw [e,e]
  exact ((Join.map h (f · (θ.act b) (θ.act c)) l).trans (Join.map k (f (θ.act a') · (θ.act c)) m)).trans
    (Join.map w (f (θ.act a') (θ.act b') ·) r)

inductive Alike (R : Expr → Expr → Prop) : List Expr → List Expr → Prop where
  | nil : Alike R [] []
  | cons : R x y → Alike R xs ys → Alike R (x::xs) (y::ys)

theorem Alike.join {xs ys} (h : Alike (Same θ) xs ys) (f : List Expr → Expr)
    (k : ∀ {us vs}, Pars us vs → Par (f us) (f vs)) : Join (f (xs.map θ.act)) (f (ys.map θ.act)) := by
  induction h generalizing f with
  | nil => exact Join.refl _
  | @cons x y xs ys a _ ih =>
    exact (Join.map a (fun w => f (w::xs.map θ.act)) (fun r => k (.cons r (.same _)))).trans
      (ih (fun ws => f (θ.act y::ws)) (fun r => k (.cons (.same _) r)))

theorem stepStar {k p m bs x u} (h : step (.elim k p m bs x) = some u) : Star (.elim k p m bs x) u := by
  cases x <;> simp only [step,reduceCtorEq] at h
  rename_i i j xs
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,beq_iff_eq] at h
  have g : ∀ (c : Prop) [Decidable c] v, (guard c : Option Unit) = some v → c := by
    intro c _ v h; by_cases e : c
    · exact e
    · simp [guard,e] at h
  obtain ⟨_,e,b,hb,bits,hp,_,l,h⟩ := h
  have e := g _ _ e; subst e
  have l := g _ _ l
  simp only [Option.pure_def,Option.some.injEq] at h
  subst h
  exact .cons (.iota (.same _) (.same _) (.same _) hb hp l) .refl

/-- The three contexts in which both head reduction and unfolding descend. -/
structure HeadCongruence (R : Expr → Expr → Prop) : Prop where
  app : ∀ {a b} x, R a b → R (.app a x) (.app b x)
  split : ∀ {a b} m t, R a b → R (.split a m t) (.split b m t)
  elim : ∀ {a b} k p m bs, R a b → R (.elim k p m bs a) (.elim k p m bs b)

theorem weakOf {R : Expr → Expr → Prop} (eqv : Equivalence R)
    (body : ∀ k i t, δ k = some (i,t) → R (.global k) t)
    (reduce : ∀ {a b}, Star a b → R a b) (head : HeadCongruence R) :
    ∀ n t, R t (weak δ n t) := by
  intro n
  induction n with
  | zero => intro t; rw [weak]; exact eqv.refl _
  | succ n ih =>
    intro t
    cases t with
    | app f x =>
      have h := head.app x (ih f)
      rw [weak]
      split
      · rename_i e; rw [e] at h
        exact eqv.trans h (eqv.trans (reduce (.cons (.beta (.same _) (.same _)) .refl)) (ih _))
      · exact h
    | split x m b =>
      have h := head.split m b (ih x)
      rw [weak]
      split
      · rename_i e; rw [e] at h
        exact eqv.trans h (eqv.trans (reduce (.cons (.pair (.same _) (.same _) (.same _)) .refl)) (ih _))
      · exact h
    | elim k p m bs x =>
      have h := head.elim k p m bs (ih x)
      rw [weak]
      simp only
      split
      · rename_i e; exact eqv.trans h (eqv.trans (reduce (stepStar e)) (ih _))
      · exact h
    | global k =>
      rw [weak]
      split
      · rename_i i t e; exact eqv.trans (body k i t e) (ih t)
      · exact eqv.refl _
    | _ => rw [weak] <;> first | exact eqv.refl _ | simp

theorem weakSame (w : Reads θ δ) : ∀ n t, Same θ t (weak δ n t) := by
  refine weakOf ⟨Same.refl,Same.symm,Same.trans⟩ ?_ (Same.reduce w.closed) ⟨?_,?_,?_⟩
  · intro k i t e
    unfold Same
    rw [SigMap.act,w.body k i t e]
    exact Join.refl _
  · intro a b x h
    simpa [Same,SigMap.act] using Join.map h (.app · (θ.act x)) (fun p => .app p (.same _))
  · intro a b m t h
    simpa [Same,SigMap.act] using Join.map h (.split · (θ.act m) (θ.act t)) (fun p => .split p (.same _) (.same _))
  · intro a b k p m bs h
    simpa [Same,SigMap.act] using Join.map h (.elim (θ.fam k) p (θ.act m) (bs.map θ.act) ·)
      (fun q => .elim (.same _) (.same _) q)

theorem revealOf {R : Expr → Expr → Prop} (refl : ∀ t, R t t)
    (body : ∀ k i t, δ k = some (i,t) → R t (.global k))
    (head : HeadCongruence R) (t) : R (reveal δ t) t := by
  induction t using reveal.induct with
  | case1 k =>
    rw [reveal]
    cases h : δ k with
    | none => exact refl _
    | some z => exact body k z.1 z.2 h
  | case2 f x ih => rw [reveal]; exact head.app x ih
  | case3 x m b ih => rw [reveal]; exact head.split m b ih
  | case4 k p m bs x ih => rw [reveal]; exact head.elim k p m bs ih
  | case5 t => simp only [reveal]; exact refl _

theorem revealSame (w : Reads θ δ) (t) : θ.act (reveal δ t) = θ.act t := by
  refine revealOf (R := fun a b => θ.act a = θ.act b) (fun _ => rfl) ?_ ⟨?_,?_,?_⟩ t
  · intro k i u h; rw [SigMap.act,w.body k i u h]
  all_goals intros; simp only [SigMap.act, *]

/-- `true` from a comparison means that `P` holds. -/
def Tells (c : Count Bool) (P : Prop) : Prop := ∀ n, (c n).1 = true → P

theorem Tells.pureTrue {P : Prop} (h : P) : Tells (pure true) P := fun _ _ => h
theorem Tells.pureFalse {P : Prop} : Tells (pure false) P := fun _ h => by cases h
theorem Tells.bind {c : Count Bool} {f : Bool → Count Bool} {P Q : Prop} (h : Tells c P)
    (yes : P → Tells (f true) Q) (no : Tells (f false) Q) : Tells (c >>= f) Q := by
  intro n r
  change ((f (c n).1) (c n).2).1 = true at r
  cases e : (c n).1 with
  | true => rw [e] at r; exact yes (h n e) _ r
  | false => rw [e] at r; exact no _ r
theorem Tells.both {a b : Count Bool} {P Q : Prop} (h : Tells a P) (k : Tells b Q) : Tells (both a b) (P ∧ Q) :=
  h.bind (fun p n r => ⟨p,k n r⟩) .pureFalse

theorem pairwiseTells {R : Expr → Expr → Prop} {go} (h : ∀ a b, Tells (go a b) (R a b)) :
    ∀ xs ys, Tells (pairwise go xs ys) (Alike R xs ys)
  | [],[] => .pureTrue .nil
  | x::xs,y::ys => fun n r => by
    obtain ⟨a,b⟩ := Tells.both (h x y) (pairwiseTells h xs ys) n r
    exact .cons a b
  | [],_::_ | _::_,[] => .pureFalse

theorem Tells.ite {c : Prop} [Decidable c] {x y : Count Bool} {P : Prop} (h : c → Tells x P) (k : ¬c → Tells y P) :
    Tells (if c then x else y) P := by split <;> simp_all
theorem Tells.guard {c : Prop} [Decidable c] {x : Count Bool} {P : Prop} (h : Tells x P) :
    Tells (if c then x else pure false) P := .ite (fun _ => h) (fun _ => .pureFalse)

theorem Tells.retry {x y : Count Bool} {P : Prop} (h : Tells x P) (k : Tells y P) :
    Tells (retry x y) P := fun s r => ((retry_true x y s).mp r).elim (h s) (k s)

theorem Tells.imp {c : Count Bool} {P Q : Prop} (h : Tells c P) (k : P → Q) : Tells c Q := fun n r => k (h n r)

theorem partsTells {go} (h : ∀ a b, Tells (go a b) (Same θ a b)) (a b) : Tells (parts go a b) (Same θ a b) := by
  unfold parts
  split
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q
    exact (Tells.both (h _ _) (h _ _)).imp fun ⟨x,y⟩ =>
      .two (.pi _ _) x y (by simp [SigMap.act]) (fun p => .pi p (.same _)) (fun p => .pi (.same _) p)
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q
    exact (Tells.both (h _ _) (h _ _)).imp fun ⟨x,y⟩ =>
      .two (.lam _ _) x y (by simp [SigMap.act]) (fun p => .lam p (.same _)) (fun p => .lam (.same _) p)
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q
    exact (Tells.both (h _ _) (h _ _)).imp fun ⟨x,y⟩ =>
      .two (.sigma _ _) x y (by simp [SigMap.act]) (fun p => .sigma p (.same _)) (fun p => .sigma (.same _) p)
  · exact (Tells.both (h _ _) (h _ _)).imp fun ⟨x,y⟩ =>
      .two .app x y (by simp [SigMap.act]) (fun p => .app p (.same _)) (fun p => .app (.same _) p)
  · exact (Tells.both (h _ _) (Tells.both (h _ _) (h _ _))).imp fun ⟨x,y,z⟩ =>
      .three .pack x y z (by simp [SigMap.act]) (fun p => .pack p (.same _) (.same _)) (fun p => .pack (.same _) p (.same _))
        (fun p => .pack (.same _) (.same _) p)
  · exact (Tells.both (h _ _) (Tells.both (h _ _) (h _ _))).imp fun ⟨x,y,z⟩ =>
      .three .split x y z (by simp [SigMap.act]) (fun p => .split p (.same _) (.same _)) (fun p => .split (.same _) p (.same _))
        (fun p => .split (.same _) (.same _) p)
  · refine .ite (fun p => ?_) fun _ => .pureFalse
    subst p
    exact (pairwiseTells h _ _).imp fun x => by
      simpa [Same,SigMap.act] using x.join (.fam (θ.fam _)) (fun p => .fam p)
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q
    exact (pairwiseTells h _ _).imp fun x => by
      simpa [Same,SigMap.act] using x.join (.intro (θ.fam _) _) (fun p => .intro p)
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q
    refine (Tells.both (h _ _) (Tells.both (h _ _) (pairwiseTells h _ _))).imp fun ⟨x,m,b⟩ => ?_
    unfold Same at *
    simp only [SigMap.act]
    exact ((Join.map x (.elim _ _ _ _ ·) (fun q => .elim (.same _) (.same _) q)).trans
      (Join.map m (.elim _ _ · _ _) (fun q => .elim q (.same _) (.same _)))).trans
      (b.join (.elim _ _ _ · _) (fun q => .elim (.same _) q (.same _)))
  · exact .pureFalse

/-- A successful comparison respects any equivalence preserved by weak reduction,
unfolding and comparison of the parts. -/
theorem similarTellsOf {R : Expr → Expr → Prop} (eqv : Equivalence R)
    (reduces : ∀ n t, R t (weak none_ n t)) (unfolds : ∀ t, R (reveal δ t) t)
    (congruent : ∀ {go}, (∀ a b, Tells (go a b) (R a b)) → ∀ a b, Tells (parts go a b) (R a b)) :
    ∀ n a b, Tells (similar δ n a b) (R a b) := by
  have similarByTells (tryParts : Expr → Expr → Bool) : ∀ n a b, Tells (similarBy tryParts δ n a b) (R a b) := by
    intro n
    induction n with
    | zero => intro a b; rw [similarBy]; exact .pureFalse
    | succ n ih =>
      intro a b
      have back {a' b'} (h : R a' b') (p : R a' (weak none_ n a)) (q : R b' (weak none_ n b)) : R a b := by
        have left := eqv.trans (reduces n a) (eqv.symm p)
        have right := eqv.trans (reduces n b) (eqv.symm q)
        exact eqv.trans left (eqv.trans h (eqv.symm right))
      rw [similarBy]
      split
      · rename_i e; rw [eq_of_beq e]; exact .pureTrue (eqv.refl _)
      refine .bind (P := True) (fun _ _ => trivial) (fun _ => ?_) .pureFalse
      simp only [ite_true]
      split
      · rename_i e; exact .pureTrue (back (eqv.refl _) (eqv.refl _) (by rw [eq_of_beq e]; exact eqv.refl _))
      refine .bind (congruent ih _ _).guard (fun p => .pureTrue (back p (eqv.refl _) (eqv.refl _))) ?_
      simp only [Bool.false_eq_true,ite_false]
      split
      · refine (ih _ _).imp fun h => back h ?_ ?_ <;> split <;> first | exact unfolds _ | exact eqv.refl _
      · exact (ih _ _).imp fun h => back h (unfolds _) (eqv.refl _)
      · exact (ih _ _).imp fun h => back h (eqv.refl _) (unfolds _)
      · exact .pureFalse
  exact fun n a b => .retry (similarByTells _ n a b) (similarByTells _ n a b)

/-- The comparison by names is right when it says yes. -/
theorem similarTells (w : Reads θ δ) : ∀ n a b, Tells (similar δ n a b) (Same θ a b) := by
  refine similarTellsOf ⟨Same.refl,Same.symm,Same.trans⟩
    (weakSame ⟨w.closed,fun _ _ _ h => by cases h⟩) ?_ partsTells
  intro t
  unfold Same
  rw [revealSame w]
  exact Join.refl _

def budget : Nat := 20000

/-- Compare by names, and normalize both sides if that does not settle it. -/
def equal (θ : SigMap) (δ : Bodies) (a b : Expr) : E Unit := do
  if (similar δ 400 a b budget).1 then return
  unless (← compute (θ.act a)) == (← compute (θ.act b)) do throw s!"type mismatch: {repr a} vs {repr b}"

theorem equalSame (w : Reads θ δ) {a b} (h : equal θ δ a b = .ok ()) : Same θ a b := by
  unfold equal at h
  split at h
  · rename_i e; exact similarTells w _ _ _ _ e
  · simp only [bindOK] at h
    obtain ⟨x,p,y,q,h⟩ := h
    split at h
    · rename_i e
      have e := eq_of_beq e; subst e
      exact ⟨x,Compute.star p,Compute.star q⟩
    · contradiction

/-- On terms that have normal forms, the answer is that of comparing those. -/
theorem equalAgrees (w : Reads θ δ) {a b x y} (p : compute (θ.act a) = .ok x) (q : compute (θ.act b) = .ok y) :
    equal θ δ a b = .ok () ↔ x = y := by
  constructor
  · intro h
    have j : Join x y := by
      have := equalSame w h
      exact ((Compute.star p).join.symm.trans this).trans (Compute.star q).join
    exact Compute.unique j (Compute.correct p).2 (Compute.correct q).2
  · rintro rfl
    unfold equal
    split
    · rfl
    · simp [p,q,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Yuta.Metatheory.Names
