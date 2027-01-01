import Yuta.Kernel_Names

/-! Exchange two adjacent entries checked over the same earlier context.
The newest name is at position zero. Only assumptions occupy context slots. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Yuta.Typing

def flipPair : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => i+2

@[simp] theorem flipPair_twice (i) : flipPair (flipPair i) = i := by
  match i with | 0 | 1 | _+2 => rfl

def Ren.exchange : Ren where
  to := flipPair
  back j := some (flipPair j)
  hit i := congrArg some (flipPair_twice i)
  only i j h := by rw [← Option.some.inj h,flipPair_twice]

private theorem fixedLift (i : Nat) (t : Expr) :
    run Ren.exchange.sub (lift (i+2) t) = lift (i+2) t := by
  rw [← runShift,runRun]
  congr 1
  funext j
  simp only [Function.comp_apply,runVar,Ren.sub,Ren.exchange,← Nat.add_assoc,flipPair]

variable {D : Fams} {base late : List Item} {a b : Item}

private theorem movedPair {g : Ctx} (x y : Binder)
    (good : Formed D.sig ({y with ty := lift 1 y.ty} :: x :: g)) :
    Moved D Ren.exchange.sub ({x with ty := lift 1 x.ty} :: y :: g)
      ({y with ty := lift 1 y.ty} :: x :: g) := by
  apply Renamed.moved
  refine ⟨?_,good,fun i => ⟨flipPair i,rfl⟩,fun i h => ⟨flipPair i,rfl,?_⟩⟩
  · intro i c e
    match i with
    | 0 =>
      cases e
      change Types _ _ (.var 1) (run _ (lift 1 (lift 1 x.ty)))
      rw [lift_add,fixedLift 0]
      exact .var (i := 1) rfl
    | 1 =>
      cases e
      change Types _ _ (.var 0) (run _ (lift (0+2) y.ty))
      rw [fixedLift,← lift_add 1 1]
      exact .var (i := 0) (b := {y with ty := lift 1 y.ty}) rfl
    | j+2 =>
      rw [fixedLift (j+1)]
      exact .var (i := j+2) (by simpa using e)
  · match i with
    | 0 | 1 | _+2 => exact h

/-- Both inputs use the indices of the same base. -/
def pairOver (base : List Item) (a b : Item) := a.rename .fresh :: b :: base

theorem Built.pairOver (T : Table D) (h : Built D base)
    (ha : ItemOK D (scope base) a) (hb : ItemOK D (scope base) b) :
    Built D (Yuta.Admission.pairOver base a b) :=
  .cons (.cons h hb) ((Extends.fresh T h hb).item T.ready ha)

private theorem putFresh (S : Scope) (m : YutaUsage.Grant) (x t : Expr) :
    (S.put m x).at_ (run Ren.fresh.sub t) = S.at_ t :=
  placeRen _ _ .fresh _ rfl

private theorem bindFresh (S : Scope) (m : Binder) (t : Expr) :
    (S.bind m).at_ (run Ren.fresh.sub t) = lift 1 (S.at_ t) := by
  rw [← runShift,← atMap (h := (S.bind m).ctx)]
  exact placeRen _ _ .fresh _ (by funext i; exact (congrFun (runShift 1) _).symm)

theorem Extends.exchange (T : Table D) (h : Built D base)
    (ha : ItemOK D (scope base) a) (hb : ItemOK D (scope base) b) :
    Extends D Ren.exchange (scope (pairOver base a b)) (scope (pairOver base b a)) := by
  have src := ((h.pairOver T ha hb).stands T).formed
  have dst := ((h.pairOver T hb ha).stands T).formed
  obtain ⟨ma,A,xa⟩ := a
  obtain ⟨mb,B,xb⟩ := b
  cases xa <;> cases xb <;>
    simp only [pairOver,scope,Scope.add,Item.rename,Option.map_none,Option.map_some,
      bindFresh,putFresh] at src dst ⊢
  · refine ⟨_,.mk (movedPair ⟨ma,(scope base).at_ A⟩ ⟨mb,(scope base).at_ B⟩ dst),
      fun i => ?_,rfl,?_⟩
    · match i with | 0 | 1 | _+2 => rfl
    · funext i
      match i with
      | 0 | 1 => simp [Scope.map,Scope.bind,Ren.exchange,Ren.sub,flipPair,Yuta.Metatheory.up,lift,mapVars,runVar]
      | i+2 =>
        change lift 1 (lift 1 _) = run _ (lift 1 (lift 1 _))
        rw [lift_add,fixedLift 0]
  all_goals
    refine ⟨_,.refl src,fun i => ?_,rfl,?_⟩
    · match i with | 0 | 1 | _+2 => rfl
    · funext i
      match i with | 0 | 1 | _+2 => rfl

private theorem along_flip (xs : List Item) (i : Nat) :
    (along Ren.exchange xs).to ((along Ren.exchange xs).to i) = i := by
  induction xs generalizing i with
  | nil => exact flipPair_twice i
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih i)

private theorem along_renamed (r q : Ren) (xs : List Item) :
    along r (renamed q xs) = along r xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [renamed,along,ih]

theorem exchange_twice (xs : List Item) :
    renamed Ren.exchange (renamed Ren.exchange xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let r := along Ren.exchange xs
    have twice (t : Expr) : run r.sub (run r.sub t) = t := by
      have eq : run r.sub ∘ r.sub = Expr.var := by
        funext i
        simp only [r,Function.comp_apply,Ren.sub,runVar,along_flip]
      rw [runRun,eq,idRun,id_eq]
    rw [renamed,renamed,ih,along_renamed]
    cases x with
    | mk m t body =>
      cases body <;> simp only [Item.rename,Option.map_none,Option.map_some,← show r = along Ren.exchange xs from rfl,twice]

theorem Built.exchange_iff (T : Table D) (h : Built D base)
    (ha : ItemOK D (scope base) a) (hb : ItemOK D (scope base) b) (xs : List Item) :
    Built D (xs ++ Yuta.Admission.pairOver base a b) ↔
    Built D (renamed Ren.exchange xs ++ Yuta.Admission.pairOver base b a) := by
  constructor
  · intro ok
    exact (Built.over T (h.pairOver T hb ha) (.exchange T h ha hb) ok).1
  · intro ok
    have back := (Built.over T (h.pairOver T ha hb) (.exchange T h hb ha) ok).1
    rwa [exchange_twice] at back

theorem TermOK.exchange (T : Table D) (h : Built D base)
    (ha : ItemOK D (scope base) a) (hb : ItemOK D (scope base) b)
    (ok : Built D (late ++ pairOver base a b)) {t A u}
    (j : TermOK D (scope (late ++ pairOver base a b)) t A u) :
    let r := along Ren.exchange late
    TermOK D (scope (renamed Ren.exchange late ++ pairOver base b a))
      (run r.sub t) (run r.sub A) (r.pull u) := by
  have ext := (Built.over T (h.pairOver T hb ha) (.exchange T h ha hb) ok).2
  apply ext.term T.ready j
  intro i _ miss
  have hit := (along Ren.exchange late).hit ((along Ren.exchange late).to i)
  rw [along_flip,miss] at hit
  cases hit

inductive Reorders (D : Fams) : List Item → List Item → Prop where
  | refl (xs) : Reorders D xs xs
  | step {base : List Item} {a b : Item} (late : List Item) (h : Built D base)
      (ha : ItemOK D (scope base) a) (hb : ItemOK D (scope base) b) :
      Reorders D (late ++ pairOver base a b)
        (renamed Ren.exchange late ++ pairOver base b a)
  | trans {xs ys zs} : Reorders D xs ys → Reorders D ys zs → Reorders D xs zs

theorem Reorders.built_iff (T : Table D) {xs ys} (p : Reorders D xs ys) :
    Built D xs ↔ Built D ys := by
  induction p with
  | refl => exact Iff.rfl
  | step late h ha hb => exact h.exchange_iff T ha hb late
  | trans _ _ ih jh => exact ih.trans jh

#print axioms Reorders.built_iff
#print axioms Extends.exchange

#print axioms Built.exchange_iff
#print axioms TermOK.exchange
end Yuta.Admission
