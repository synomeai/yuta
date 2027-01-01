import research.CompositionOrigin.SpaceTime
import research.CompositionOrigin.Insertion
import research.CompositionOrigin.Substitution

/-! Success under plugging. A general criterion for reconstruction,
then a joint experiment on interruptible finite schedules. -/
namespace CompositionOrigin.Contextual

section General
variable {I : Type} {X : I → Type} (L : Language I X) {i j k : I}

def eqv (i : I) : Setoid (X i) where
  r := L.Same
  iseqv := by
    refine ⟨fun x => ?_,fun {x y} h => ⟨h.2,h.1⟩,fun {x y z} h g => ?_⟩
    · exact ⟨fun _ _ _ e => e,fun _ _ _ e => e⟩
    · exact ⟨fun _ p t e => g.1 p t (h.1 p t e),fun _ p t e => h.2 p t (g.2 p t e)⟩

abbrev Meaning (i : I) := Quotient (eqv L i)
def see (x : X i) : Meaning L i := Quotient.mk (eqv L i) x

theorem same (a b : X i) : see L a = see L b ↔ L.Same a b :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

/-- Exactly the operations implementable on observable classes. -/
theorem descends (f : X i → X j) :
    (∃ g : Meaning L i → Meaning L j, ∀ a, g (see L a) = see L (f a)) ↔
    ∀ a b, L.Same a b → L.Same (f a) (f b) := by
  constructor
  · rintro ⟨g,h⟩ a b e
    rw [← same,← h,← h,(same L a b).mpr e]
  · intro h
    exact ⟨Quotient.lift (fun a => see L (f a))
      (fun a b e => (same L ..).mpr (h a b e)),fun _ => rfl⟩

theorem plug (p : L.Path i j) {x y : X i} (h : L.Same x y) :
    L.Same (L.run p x) (L.run p y) := by
  rw [L.same_iff] at h ⊢
  intro _ r t
  simpa only [L.run_seq] using h (L.seq p r) t

def subst (p : L.Path i j) : Meaning L i → Meaning L j :=
  Quotient.lift (fun x => see L (L.run p x))
    (fun _ _ e => (same L ..).mpr (plug L p e))

theorem compose (p : L.Path i j) (q : L.Path j k) :
    subst L (L.seq p q) = subst L q ∘ subst L p := by
  funext a
  induction a using Quotient.inductionOn with
  | _ x => exact congrArg (fun z => see L z) (L.run_seq p q x)

theorem exactOperation (p q : L.Path i j) :
    subst L p = subst L q ↔
    ∀ ⦃k⦄ (r : L.Path j k) (t : L.Test k),
      L.pull (L.seq p r) (L.read t) = L.pull (L.seq q r) (L.read t) := by
  rw [← L.recover]
  constructor
  · exact fun e x => (same L ..).mp (congrFun e (see L x))
  · intro h
    funext a
    induction a using Quotient.inductionOn with
    | _ x => exact (same L ..).mpr (h x)

end General

open SpaceTime
open Yuta.ResourceBalance (Flow)
variable {I : Type}
abbrev Script (I : Type) := List (Job I)

/-- At each exposed step add a finite multiset of concurrent jobs,
then intervene before continuing. Stop succeeds even on a prefix.
Attempting to advance past the end fails. -/
inductive Trial (I : Type) where
  | stop
  | step (beside : List (Job I)) (after : Job I) (rest : Trial I)

def passes : Script I → Trial I → Stock I → Prop
  | _, .stop, _ => True
  | [], .step .., _ => False
  | a::xs, .step b c r, s =>
    let u := time (space a (batch b)) c
    start u s ∧ passes xs r (fun i => s i - (u i).need + (u i).give)

theorem multiset (a : Job I) (xs : Script I) {b b' : List (Job I)}
    (h : b.Perm b') (c r s) :
    passes (a::xs) (.step b c r) s ↔ passes (a::xs) (.step b' c r) s := by
  rw [passes,passes,perm h]

def Obs (x y : Script I) := ∀ t s, passes x t s ↔ passes y t s

theorem first (a : Job I) (x : Script I) (b c s) :
    passes (a::x) (.step b c .stop) s ↔ start (time (space a (batch b)) c) s := by
  simp [passes]

theorem plain (a : Job I) : space a (batch []) = a := by
  funext i; simp [space,batch,idle,Flow.parallel,Flow.empty]

theorem finish (a : Job I) : time a idle = a := by
  funext i; simp [time,idle,Flow.seq,Flow.empty]

/-- One phase in isolation has precisely the old replacement order. -/
theorem atomic (a b : Job I) :
    (∀ c s, start (time a c) s → start (time b c) s) ↔ Safe a b := by
  constructor
  · intro h
    apply (refineIff ..).mpr
    intro i
    have u := h idle
    rw [finish,finish] at u
    let n := fun j => (a j).need
    let g := fun j => (a j).give
    have e := u n (fun _ => Nat.le_refl _) i
    have d := h (take g) n (by simp [start,time,take,Flow.seq,n,g]) i
    simp only [time,take,Flow.seq,n,g] at d
    exact ⟨e,by omega⟩
  · exact fun h c s => h (j := ()) (.cons (Slot.later c) .done) s

theorem head {a b : Job I} {x y : Script I} (e : Obs (a::x) (b::y)) : a = b := by
  have h (c : Job I) (s : Stock I) : start (time a c) s ↔ start (time b c) s := by
    simpa only [first,plain] using e (.step [] c .stop) s
  exact (complete ..).mp ⟨(atomic ..).mp fun c s => (h c s).mp,
    (atomic ..).mp fun c s => (h c s).mpr⟩

/-- Reserve the head's demand in addition to the desired residual.
Spend its return at the first cut. Thus any suffix test can run. -/
theorem reset (a : Job I) (x : Script I) (t : Trial I) (s : Stock I) :
    passes (a::x) (.step [] (take (fun i => (a i).give)) t)
      (fun i => (a i).need + s i) ↔ passes x t s := by
  rw [passes,plain]
  simp [time,take,Flow.seq,start]

theorem exactScript (x y : Script I) : Obs x y ↔ x = y := by
  constructor
  · induction x generalizing y with
    | nil =>
      cases y with
      | nil => exact fun _ => rfl
      | cons b ys =>
        intro h
        have e := h (.step [] idle .stop) (fun i => (b i).need)
        rw [first,plain,finish] at e
        exact (e.mpr (fun _ => Nat.le_refl _)).elim
    | cons a xs ih =>
      intro h
      cases y with
      | nil =>
        have e := h (.step [] idle .stop) (fun i => (a i).need)
        rw [first,plain,finish] at e
        exact (e.mp (fun _ => Nat.le_refl _)).elim
      | cons b ys =>
        obtain rfl := head h
        have u : Obs xs ys := fun t s =>
          (reset a xs t s).symm.trans ((h _ _).trans (reset a ys t s))
        rw [ih ys u]
  · rintro rfl; exact fun _ _ => .rfl

/-- Plug a finite script between two programs. Spatial and interposed
clients live in the terminal success test. -/
def core (I : Type) : Language Unit (fun _ => Script I) where
  Op _ _ := Script I × Script I
  act c x := c.1 ++ x ++ c.2
  Test _ := Trial I × Stock I
  read t x := passes x t.1 t.2

abbrev Replace (x y : Script I) := (core I).Refines (i := ()) x y
abbrev Equal (x y : Script I) := (core I).Same (i := ()) x y

theorem exactCore (x y : Script I) : Equal x y ↔ x = y := by
  constructor
  · intro h
    exact (exactScript ..).mp fun t s => ⟨h.1 .done (t,s),h.2 .done (t,s)⟩
  · rintro rfl; exact (eqv (core I) ()).iseqv.refl _

theorem minimal {M : Type} (f : Script I → M) :
    (∀ j (p : (core I).Path () j) (t : (core I).Test j),
      ∃ answer : M → Prop, ∀ x, answer (f x) ↔ (core I).read t ((core I).run p x)) ↔
    ∀ x y, f x = f y → x = y := by
  rw [(core I).sufficient]
  exact forall_congr' fun x => forall_congr' fun y =>
    imp_congr_right fun _ => exactCore x y

theorem monotone (x : Script I) (t : Trial I) {s u : Stock I}
    (h : ∀ i, s i ≤ u i) (e : passes x t s) : passes x t u := by
  induction t generalizing x s u with
  | stop => simp [passes]
  | step b c r ih =>
    cases x with
    | nil => exact e
    | cons a x =>
      rw [passes] at e ⊢
      exact ⟨fun i => Nat.le_trans (e.1 i) (h i),ih _ (fun i =>
        Nat.add_le_add_right (Nat.sub_le_sub_right (h i) _) _) e.2⟩

theorem replaceAt {a b : Job I} (h : Safe a b) (l r : Script I) (t s) :
    passes (l ++ a::r) t s → passes (l ++ b::r) t s := by
  induction l generalizing t s with
  | cons d l ih =>
    cases t with
    | stop => exact id
    | step =>
      simp only [List.cons_append,passes]
      exact fun e => ⟨e.1,ih _ _ e.2⟩
  | nil =>
    cases t with
    | stop => exact id
    | step z c t =>
      have u : Safe (time (space a (batch z)) c) (time (space b (batch z)) c) :=
        by
          intro j p v
          have k := h (Language.Path.cons (j := ()) (Slot.beside (batch z)) (.cons (Slot.later c) p)) v
          simpa only [Language.run,SpaceTime.lang,space,time] using k
      have g := (refineIff ..).mp u
      simp only [List.nil_append,passes]
      intro e
      refine ⟨fun i => Nat.le_trans (g i).1 (e.1 i),monotone r t ?_ e.2⟩
      intro i
      have := g i
      have := e.1 i
      omega

theorem singleton (a b : Job I) : Replace [a] [b] ↔ Safe a b := by
  constructor
  · intro h
    apply (atomic ..).mp
    intro c s e
    have u : passes [a] (.step [] c .stop) s := by rwa [first,plain]
    have v : passes [b] (.step [] c .stop) s := h .done (.step [] c .stop,s) u
    rwa [first,plain] at v
  · intro h
    let R := fun (_ : Unit) (x y : Script I) =>
      ∃ l r, x = l ++ a::r ∧ y = l ++ b::r
    have k : (core I).Preserves R := by
      constructor
      · rintro _ _ _ ⟨l,r,rfl,rfl⟩ t
        exact replaceAt h l r t.1 t.2
      · rintro _ _ c _ _ ⟨l,r,rfl,rfl⟩
        refine ⟨c.1 ++ l,r ++ c.2,?_,?_⟩ <;> simp [core,List.append_assoc]
    exact (core I).greatest (R := R) k ⟨[],[],rfl,rfl⟩

theorem rights (a : Job I) :
    (Replace [a] [idle] ↔ ∀ i, (a i).give ≤ (a i).need) ∧
    (Replace [a] [copies a 2] ↔ ∀ i, (a i).need = 0) ∧
    ((∀ n, Replace [a] [calls a (n+1)]) ↔ ∀ i, (a i).need ≤ (a i).give) := by
  simp only [singleton]
  exact ⟨discard a,duplicate a,again a⟩

/-- Aggregating a sequence hides its intermediate cut. -/
theorem hidden {p q : I} [DecidableEq I] (h : p ≠ q) :
    SpaceTime.Same (time (move p q) (move q p)) (time (touch p) (touch p)) ∧
    ¬ Equal [move p q,move q p] [touch p,touch p] := by
  constructor
  · rw [complete,touch,route,route]
  · intro e
    have k := (List.cons.inj ((exactCore ..).mp e)).1
    exact h ((distinguish p q p).mp ((complete ..).mpr k)).symm

/- Interpret the very same schedules in the earlier intervention model.
A blocked host tick reaches a dead state. A test can either probe the
current balance or run a phase with a spatial batch and a continuation. -/
open Insertion

abbrev Live (I : Type) := Script I × Stock I

inductive Action (I : Type) where
  | act (a : Job I)
  | advance (b : List (Job I)) (c : Job I)

noncomputable def pay (a : Job I) (xs : Script I) (s : Stock I) : Option (Live I) := by
  classical
  exact if start a s then some (xs,fun i => s i - (a i).need + (a i).give) else none

noncomputable def perform (o : Action I) : Live I → Option (Live I)
  | (xs,s) => match o with
    | .act a => pay a xs s
    | .advance b c => match xs with
      | [] => none
      | a::ys => pay (time (space a (batch b)) c) ys s

noncomputable def machine (I : Type) : Machine (Action I) (Option (Live I)) where
  tick x := x.bind (perform (.advance [] idle))
  probe a x := (x.bind (perform a)).map some

def encode : Trial I → List (Option (Action I))
  | .stop => []
  | .step b c t => some (.advance b c) :: encode t

theorem operational (x : Script I) (s : Stock I) (t : Trial I) :
    (machine I).pass (some (x,s)) (encode t) ↔ passes x t s := by
  induction t generalizing x s with
  | stop => simp [encode,Machine.pass,passes]
  | step b c t ih =>
    rw [encode,Machine.pass]
    change (∃ z, (perform (.advance b c) (x,s)).map some = some z ∧ _) ↔ _
    cases x with
    | nil => simp [perform,passes]
    | cons a xs =>
      by_cases h : start (time (space a (batch b)) c) s <;>
        simp [perform,pay,passes,h,ih]

theorem machineIff (x y : Script I) :
    (∀ s, (machine I).Same (some (x,s)) (some (y,s))) ↔ Equal x y := by
  rw [exactCore,← exactScript]
  constructor
  · exact fun h t s => (operational x s t).symm.trans ((h s (encode t)).trans
      (operational y s t))
  · intro h
    rw [(exactScript ..).mp h]
    exact fun _ _ => .rfl

section Owner
variable [DecidableEq I]

def useToken (p : I) : Action I := .act (touch p)

theorem enabled (xs : Script I) (p q : I) :
    (machine I).enabled (some (xs,one p)) (useToken q) 0 ↔ q = p := by
  change (∃ z, (pay (touch q) xs (one p)).map some = some z) ↔ _
  simp [pay,holds]

theorem advance (xs : Script I) (p q : I) :
    (machine I).tick (some (move p q::xs,one p)) = some (xs,one q) := by
  change pay (time (space (move p q) (batch [])) idle) xs (one p) = _
  rw [plain,finish]
  have e : start (move p q) (one p) := fun _ => Nat.le_refl _
  simp [pay,e]
  funext i
  simp [move]

theorem roundTrip (p q : I) (h : p ≠ q) :
    (machine I).loan useToken (some ([move p q,move q p],one p)) p q 0 2 := by
  have z (xs : Script I) (a : I) :
      (machine I).sole useToken (some (xs,one a)) a 0 := by
    simp [Machine.sole,enabled]
  have u (x : Option (Live I)) (a : I) (n : Nat) :
      (machine I).sole useToken x a n ↔
        (machine I).sole useToken ((machine I).atCut x n) a 0 := Iff.rfl
  refine ⟨h,by decide,z _ _,?_,?_⟩
  · rw [u]
    simp only [Machine.atCut,advance]
    exact z _ _
  · intro n a b
    have : n = 1 := by omega
    subst n
    rw [u]
    simp only [Machine.atCut,advance]
    exact z _ _
end Owner

namespace Terms
open Yuta.Term Yuta.Metatheory
open Substitution (build fusion)

/- The adapter from syntax to executable phases must be supplied.
Quantify over all syntactic substitutions, including open ones. -/
variable (emit : Expr → Script I)

def clients : Language Unit (fun _ => Expr) where
  Op _ _ := Sub
  act s t := build t s
  Test _ := Trial I × Stock I
  read t x := passes (emit x) t.1 t.2

abbrev Equivalent (t u : Expr) := (clients emit).Same (i := ()) t u

theorem flatten {i j} (p : (clients emit).Path i j) :
    ∃ s, ∀ t, (clients emit).run p t = build t s := by
  induction p with
  | done => exact ⟨Expr.var,fun t => (Substitution.identity t).symm⟩
  | cons o p ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨Substitution.route o s,fun t => (h (build t o)).trans (Substitution.fusion ..)⟩

theorem openIff (t u : Expr) :
    Equivalent emit t u ↔ ∀ s, Equal (emit (build t s)) (emit (build u s)) := by
  unfold Equivalent
  rw [Language.same_iff]
  constructor
  · intro h s
    rw [exactCore,← exactScript]
    exact fun r b => h (j := ()) (.cons s .done) (r,b)
  · intro h j p v
    obtain ⟨s,e⟩ := flatten emit p
    rw [e,e]
    exact (exactScript ..).mpr ((exactCore ..).mp (h s)) v.1 v.2

theorem coarsest (R : Expr → Expr → Prop)
    (sound : ∀ t u, R t u → Equal (emit t) (emit u))
    (stable : ∀ t u, R t u → ∀ s, R (build t s) (build u s)) :
    ∀ t u, R t u → Equivalent emit t u :=
  fun t u e => (openIff emit t u).mpr fun s => sound _ _ (stable t u e s)

def subPath (s : Sub) : (clients emit).Path () () := .cons s .done

theorem substitute {t u : Expr} (h : Equivalent emit t u) (s : Sub) :
    Equivalent emit (build t s) (build u s) :=
  Contextual.plug (clients emit) (subPath emit s) h

theorem bind (s : Sub) (t : Expr) :
    Contextual.subst (clients emit) (subPath emit s) (see (clients emit) (i := ()) t) =
      see (clients emit) (i := ()) (build t s) := rfl

theorem fusionOnClasses (r s : Sub) :
    Contextual.subst (clients emit) (subPath emit (Substitution.route r s)) =
      Contextual.subst (clients emit) (subPath emit s) ∘
      Contextual.subst (clients emit) (subPath emit r) := by
  funext a
  induction a using Quotient.inductionOn with
  | _ t =>
    change see (clients emit) (i := ()) (build t (Substitution.route r s)) =
      see (clients emit) (i := ()) (build (build t r) s)
    rw [Substitution.fusion]

theorem openMachine (t u : Expr) :
    Equivalent emit t u ↔ ∀ s b, (machine I).Same
      (some (emit (build t s),b)) (some (emit (build u s),b)) := by
  rw [openIff]
  exact forall_congr' fun _ => (machineIff ..).symm

/-- Even full observations of the emitted script at the identity
environment need not be closed under substitution. -/
def exampleEmit : Expr → Script Unit
  | .univ _ => [idle]
  | _ => []

theorem missed :
    Equal (exampleEmit (.var 0)) (exampleEmit (.var 1)) ∧
    ¬ Equivalent exampleEmit (.var 0) (.var 1) := by
  refine ⟨(exactCore ..).mpr rfl,fun h => ?_⟩
  have e := (exactCore ..).mp ((openIff _ _ _).mp h
    (fun n => if n = 0 then Expr.univ 0 else Expr.var n))
  cases (show ([idle] : Script Unit) = [] from e)

/-- For a single exported phase, the contextual preorder on open
terms is completely characterized by the pointwise balance inequalities
after each substitution. No correctness assumption on the adapter. -/
theorem openRights (f : Expr → Job I) (t u : Expr) :
    (clients (fun e => [f e])).Refines (i := ()) t u ↔
      ∀ s, Better (f (build t s)) (f (build u s)) := by
  constructor
  · intro h s
    apply (refineIff ..).mp
    apply (atomic ..).mp
    intro c b e
    have p : passes [f (build t s)] (.step [] c .stop) b := by rwa [first,plain]
    have q : passes [f (build u s)] (.step [] c .stop) b :=
      h (subPath (fun e => [f e]) s) (.step [] c .stop,b) p
    rwa [first,plain] at q
  · intro h j p v
    obtain ⟨s,e⟩ := flatten (fun e => [f e]) p
    rw [e,e]
    exact (singleton ..).mpr ((refineIff ..).mpr (h s)) .done v

/-- The client family cannot choose an interpretation of syntax.
Even distinct variables can become indistinguishable. -/
theorem adapterMatters :
    Equivalent (fun _ => ([] : Script Unit)) (.var 0) (.var 1) ∧
    ¬ Equivalent exampleEmit (.var 0) (.var 1) :=
  ⟨(openIff ..).mpr fun _ => (exactCore ..).mpr rfl,missed.2⟩

end Terms

/-- Hiding the second cut can change repeatability as a contextual
equation. A balanced invocation may repeat as an atomic phase but
exposing two invocations introduces a detectable new cut. -/
theorem exposed (a : Job I) (h : ∀ i, (a i).need = (a i).give) :
    Equal [a] [calls a 2] ∧ ¬ Equal [a] [a,a] := by
  rw [exactCore,exactCore]
  exact ⟨congrArg (fun x => [x]) ((complete ..).mp ((restored a).mpr h 1)),by simp⟩

end CompositionOrigin.Contextual
