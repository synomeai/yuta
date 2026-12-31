import research.ResourceOrigin.GrantObservation
import Yuta.Kernel.Consumption
import research.Minimality
import Yuta.Kernel.ResourceSteps
import research.ResourceOrigin.History
import Yuta.Kernel.UseSplit

namespace Yuta.Origin.Reference
open YutaUsage Yuta.Term Yuta.Metatheory Yuta.Admission

/-! Occurrences in a dependency path, before accounting for ownership.
A mention is an index dependency, not a permission to inspect the value.
A hidden transfer still spends a right. These are potential paths, not
machine reads. See K10.6 and UK-H70. -/
inductive Event where
  | mention | hidden | live
  deriving DecidableEq, Repr

open Event
abbrev Trace := List Event

def debit : Event → Option Bool
  | mention => none
  | hidden => some false
  | live => some true

def paths (t : Trace) := t.filterMap debit
def cost (t : Trace) := measure (paths t)

def link : Event → Event → Event
  | mention, _ | _, mention => mention
  | live, live => live
  | _, _ => hidden

def compose (x y : Trace) : Trace := x.flatMap fun a => y.map (link a)

theorem parallel (x y : Trace) : cost (x ++ y) = cost x + cost y := by
  simp only [cost,paths,List.filterMap_append,appendD]

private theorem row (a : Event) (y : Trace) :
    paths (y.map (link a)) = (debit a).toList.flatMap
      (fun b => (paths y).map (fun c => b && c)) := by
  induction y with
  | nil => cases a <;> rfl
  | cons b ys ih =>
    cases a <;> cases b <;>
      simp [paths,debit,link,List.filterMap_cons] at ih ⊢ <;> exact ih

theorem compose_paths (x y : Trace) : paths (compose x y) = plug (paths x) (paths y) := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    change paths (y.map (link a) ++ compose xs y) = _
    rw [show ∀ u v, paths (u ++ v) = paths u ++ paths v from
      fun _ _ => List.filterMap_append, row, ih]
    cases a <;> simp [plug,paths,debit,List.filterMap_cons]

theorem substitution (x y : Trace) : cost (compose x y) = cost x * cost y := by
  unfold cost
  rw [compose_paths,plugD]

theorem stillFree (x : Trace) :
    cost (compose [mention] x) = 0 ∧ cost (compose x [mention]) = 0 := by
  rw [substitution,substitution,show cost [mention] = 0 from rfl,Rig.zm,Rig.mc,Rig.zm]
  exact ⟨rfl,rfl⟩

-- Discarding the distinction is an experiment, not the kernel's accounting.
def coarse (t : Trace) := measure (t.map fun a => a == live)

theorem sameCoarse : coarse [mention,live] = coarse [hidden,live] ∧
    coarse [mention,mention] = coarse [hidden,hidden] := ⟨rfl,rfl⟩

theorem counts (t : Trace) :
    (cost t).get 0 = clip (t.count hidden + t.count live) ∧
    (cost t).get 1 = clip (t.count live) := by
  have h (b : Bool) : (paths t).count b = t.count (if b then live else hidden) := by
    rw [paths,List.count_filterMap,List.count_eq_countP]
    apply List.countP_congr
    intro a _
    cases a <;> cases b <;> decide
  simpa only [cost,h, Bool.false_eq_true, ite_false, ite_true] using measure_counts (paths t)

theorem requirements (t : Trace) :
    need (cost t) =
      ⟨decide (t.count hidden + t.count live = 0),
       decide (2 ≤ t.count hidden + t.count live), decide (2 ≤ t.count live)⟩ := by
  have h (n : Nat) : (clip n == Q.none) = decide (n = 0) ∧
      (clip n == Q.many) = decide (2 ≤ n) := by
    cases n with
    | zero => decide
    | succ n => cases n <;> simp [clip]
  unfold need
  rw [(counts t).1,(counts t).2,(h _).1,(h _).2,(h _).2]

theorem ghost (t : Trace) (z : t.count live = 0) :
    need (cost t) = ⟨decide (t.count hidden = 0), decide (2 ≤ t.count hidden), false⟩ := by
  simp [requirements,z]

theorem mixedUse (t : Trace) (o : t.count live = 1) :
    need (cost t) = ⟨false,decide (hidden ∈ t),false⟩ := by
  simp [requirements,o,← List.count_pos_iff]

theorem noRecovery :
    ¬ ∃ f : D → Bool, ∀ t, f (coarse t) = (need (cost t)).logical := by
  rintro ⟨f,h⟩
  have a := h [mention,live]
  rw [sameCoarse.1,h] at a
  cases a

-- A path is free precisely when adding it through any substitution cannot
-- disturb an existing budget. A single identity argument suffices to test it.
theorem transparent (t : Trace) :
    (∀ x y, cost (x ++ compose t y) = cost x) ↔ ∀ a ∈ t, a = mention := by
  have zero : cost t = 0 ↔ ∀ a ∈ t, a = mention := by
    rw [cost,measure_zero,paths,List.filterMap_eq_nil_iff]
    exact forall_congr' fun a => forall_congr' fun _ => by cases a <;> simp [debit]
  rw [← zero]
  constructor
  · intro h
    have e := h [] [live]
    rw [parallel,substitution,show cost [] = 0 from rfl,
        show cost [live] = 1 from by
          apply Grade.ext; intro i
          rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl,
        Rig.za,Rig.mc,Rig.om] at e
    exact e
  · intro h x y
    rw [parallel,substitution,h,Rig.zm,Rig.ac,Rig.za]

-- The old upper bound for a ghost argument does not become free merely
-- because its value disappears. By contrast index has zero coefficient.
theorem freeBinder (m : Grant) :
    (∀ x : D, m.weight * x = 0) ↔ m = .index ∨ m = .copied := by
  constructor
  · intro h
    have e := congrArg (fun x : D => x.get 0) (h 1)
    rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact .inl rfl | exact .inr rfl | contradiction
  · rintro (rfl|rfl) x <;> exact Rig.zm x

-- A checked kernel experiment. The value is itself a one-shot function.
-- Its type fails Copyable even after arbitrary reduction.
namespace Kernel
open Closure.Separation (d)
open Surface.Machine
open GrantObservation (token)
def item (m : Grant) : Item := ⟨m,token,none⟩
abbrev env (m : Grant) := scope [item m]

theorem notCopy : ¬ Copyable d.sig (marks []) token :=
  fun h => (GrantObservation.probe d.sig .copied).mp (fun _ => h) rfl

theorem notGhostParameter : ¬ Asks d.sig [] ⟨.ghostReuse,token⟩ :=
  fun h => notCopy (h (by decide))

theorem formed (m : Grant) : Built d [item m] := by
  apply BuiltWith.cons .nil
  refine ⟨?_,⟨_,.usePi (fun h => by cases h) .useUniv .useUniv⟩,fun _ h => by cases h⟩
  simp only [item,Scope.at_,token,Yuta.Admission.place]
  exact ⟨2,GrantObservation.typed d.sig⟩

def field : Event → Grant
  | mention => .index
  | hidden => .erased
  | live => .linear

def result (a b : Event) := Expr.sigma (field a) (field b) token token
def twice (a b : Event) := Expr.pack (result a b) (.var 0) (.var 0)

theorem amount (a b : Event) : Real.amount (field a) (field b) 0 = cost [a,b] := by
  cases a <;> cases b <;> apply Grade.ext <;> intro i <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

-- Exact criterion for any pair of positions in any of the seven frames.
theorem checked (m : Grant) (a b : Event) :
    (∃ u, TermOK d (env m) (twice a b) (result a b) u) ↔ Fits m (cost [a,b]) := by
  rw [← amount]
  constructor
  · rintro ⟨u,_,p,h⟩
    cases p with
    | usePack j _ x y _ _ =>
      simp only [result] at j
      obtain ⟨rfl,rfl,_,_⟩ := j.sigma
      cases x
      cases y
      exact h 0 ⟨m,.univ 0⟩ rfl
  · intro cap
    have j := Yuta.Typing.Derivation.var (resolve := Yuta.Typing.Selected) (conversion := true) (d := d.sig) (g := (env m).ctx) (i := 0)
      (b := ⟨m,token⟩) (by simp [env,scope,Scope.add,Scope.bind,item,token,Scope.at_,Yuta.Admission.place])
    have typ : ∀ (r : Scope), Admit d r false token Yuta.Metatheory.zero := by
      intro r
      exact .usePi (fun e => by cases e) .useUniv .useUniv
    refine ⟨Real.amount (field a) (field b),?_,?_,?_⟩
    · simp only [Scope.at_,twice,result,token,Yuta.Admission.place]
      refine .pack (a := token) (e := token) (b := field a) (c := field b)
        (.sigma (l := 2) (r := 2) (.pi (l := 2) (r := 2) .univ .univ)
          (.pi (l := 2) (r := 2) .univ .univ)) (.refl _) (.cons ?_ (.cons ?_ .nil))
      all_goals simpa [env,scope,Scope.add,Scope.bind,item,token,up,Yuta.Term.subst,mapVars,lift] using j
    · refine .usePack (b := field a) (c := field b) (s := result a b) (l := token) (r := token) ?_
        (.useSigma ?_ ?_ (typ _) (typ _))
        (.useVar (by simp [env,scope,Scope.add,item,Scope.bind]))
        (.useVar (by simp [env,scope,Scope.add,item,Scope.bind])) ?_ ?_
      · exact .refl _
      · cases a <;> exact fun h => by cases h
      · cases b <;> exact fun h => by cases h
      · cases a <;> exact fun h => by cases h
      · cases b <;> exact fun h => by cases h
    · exact Closure.Separation.singletonBudget (m := m) (u := Real.amount (field a) (field b)) cap

theorem sameCode (a : Event) (h : a ≠ live) :
    Emits d.sig (env .linear) [true] (twice a live)
      (.pair false true .absent (.slot 0)) := by
  cases a with
  | live => contradiction
  | mention | hidden =>
    exact Generates.pack (a := result _ live) (x := .var 0) (y := .var 0)
      (b := field _) (c := .linear) (A := token) (B := token)
      (by simp [result,token]; exact .refl _) .slot .slot

theorem separation :
    (∃ u, TermOK d (env .linear) (twice mention live) (result mention live) u) ∧
    ¬ (∃ u, TermOK d (env .linear) (twice hidden live) (result hidden live) u) := by
  rw [checked,checked]; decide

-- Supplying an open assumption grants its declared budget. It does not
-- construct a lambda parameter with that permission.
theorem openGhost :
    Built d [item .ghostReuse] ∧
    (∃ u, TermOK d (env .ghostReuse) (twice hidden hidden) (result hidden hidden) u) ∧
    ∀ u, ¬ Admit d {} true (.lam .once .ghostReuse token (twice hidden hidden)) u := by
  refine ⟨formed _, (checked ..).mpr (by decide), ?_⟩
  intro u h
  cases h with
  | useLam a _ _ _ =>
    apply notGhostParameter
    simpa [token,Scope.at_,Yuta.Admission.place] using a

end Kernel

open Usage (Admits)

/-- The full weight witnesses every possible contraction. Discarding a
right is required exactly when the zero bill is admissible. -/
theorem covers_admits (p : Need) (w : D) :
    Covers p (Admits w) ↔
      (Admits w 0 → p.discard) ∧ (w.get 0 = .many → p.logical) ∧
      (w.get 1 = .many → p.runtime) := by
  constructor
  · intro cover
    have full := cover w (fun _ => ⟨Nat.le_refl _,fun _ => rfl⟩)
    exact ⟨fun zero => cover 0 zero .discard rfl,
      fun h => full .repeatLogical (beq_iff_eq.mpr h),
      fun h => full .repeatRuntime (beq_iff_eq.mpr h)⟩
  · rintro ⟨discard,logical,runtime⟩ u ok r
    have many (i : Fin 2) (h : u.get i = .many) : w.get i = .many :=
      ((Usage.small_iff ..).mp (ok i)).elim (fun e => e.symm.trans h) id
    cases r <;> simp only [grants,need,beq_iff_eq]
    · exact fun z => discard (Yuta.Typing.noPaid z ▸ ok)
    · exact fun h => logical (many 0 h)
    · exact fun h => runtime (many 1 h)

theorem ghostContract (p : Need) :
    Covers p (Fits .ghostReuse) ↔ p.discard ∧ p.logical := by
  rw [show Fits .ghostReuse = Admits Grant.ghostReuse.weight from
    funext fun _ => propext Usage.fits_iff, covers_admits]
  have zero : Admits Grant.ghostReuse.weight 0 := Usage.fits_iff.mp (by decide)
  simp only [zero, true_implies]
  simp [Grant.logical_eq,Grant.runtime_eq,Grant.ghostReuse]

theorem admitsMixed (x : D) : Admits mixed x ↔ x.get 1 = .once := by
  refine ⟨fun h => (h 1).2 (by decide), fun h c => ?_⟩
  rw [Usage.small_iff]
  match c with
  | 0 => exact .inr rfl
  | 1 => exact .inl h

theorem mixedRights (p : Need) : Covers p (Admits mixed) ↔ p.logical := by
  rw [covers_admits,admitsMixed]
  change ((Q.none = .once → p.discard) ∧ (Q.many = .many → p.logical) ∧
    (Q.once = .many → p.runtime)) ↔ _
  simp

-- Exactly one live transfer, with an arbitrary number of hidden transfers.
theorem mixedContract (p : Need) :
    Covers p (fun u => u.get 1 = .once) ↔ p.logical := by
  simpa only [Covers,admitsMixed] using mixedRights p

/-- A closure can combine any two allowed bills exactly when its
weight is idempotent. Logical repetition alone does not suffice. -/
theorem repeat_iff (w : D) :
    (∀ x y, Admits w x → Admits w y → Admits w (x+y)) ↔ w+w = w := by
  constructor
  · intro h
    have self : Admits w w := fun _ => ⟨Nat.le_refl _,fun _ => rfl⟩
    exact Usage.absorb_budget.mpr fun y => h w y self
  · intro eq x y a b c
    have z : Usage.Small ((x+y).get c) ((w+w).get c) := Usage.smaller (a c) (b c)
    rwa [eq] at z

/-- Grants allow addition of arbitrary fitting demands
exactly when their binder is unrestricted (including zero-weight binders). -/
theorem unrestricted_iff (m : Grant) :
    unrestricted m = true ↔ ∀ x y, Fits m x → Fits m y → Fits m (x+y) := by
  simp only [Usage.fits_iff]
  refine Iff.trans ?_ (repeat_iff m.weight).symm
  have idem (q : Q) : q+q = q ↔ (q != 1) = true := by cases q <;> decide
  rw [show ∀ w : D, w+w = w ↔ ∀ c, w.get c + w.get c = w.get c from
    fun _ => ⟨fun h c => congrArg (fun d : D => d.get c) h, fun e => Grade.ext e⟩]
  simp [Fin.forall_fin_two,idem,Grant.logical_eq,Grant.runtime_eq,unrestricted]

-- With mentions only, exact linear usage still suffices.
theorem justReferences (t : Trace) (zero : hidden ∉ t) (one : t.count live = 1) :
    Fits .linear (cost t) ∧ need (cost t) = ⟨false,false,false⟩ := by
  have eq : cost t = 1 := by
    apply Grade.ext
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [(counts t).1,List.count_eq_zero.mpr zero,one]; rfl
    · rw [(counts t).2,one]; rfl
  rw [eq]
  exact ⟨by decide,rfl⟩

theorem last (t : Trace) (u : Uses) (i : Nat) (ht : u i = cost t)
    (one : t.count live = 1) : Last u i := by
  apply lastOfOnce
  rw [ht,(counts t).2,one]
  rfl

-- Even when two occurrences are individually safe, identifying their
-- inputs can spend the same erased token twice.
theorem alias : Fits .erased (cost [hidden]) ∧
    ¬ Fits .erased (cost ([hidden] ++ [hidden])) ∧
    Fits .erased (cost ([mention] ++ [hidden])) := by decide

-- A many-call closure cannot capture a live-once right on the basis of
-- the first component alone. The second invocation duplicates live demand.
theorem capture : mixed.get 0 = .many ∧ mixed.get 1 = .once ∧
    (mixed + mixed).get 1 = .many := by decide

/-- Repeating the added demand saturates each nonempty channel.
It suffices to find an idempotent part already absorbed by the budget. -/
theorem absorb_iff_idempotent (w x : D) :
    w + x = w ↔ ∃ p : D, p+p = p ∧ w+p = w ∧ p+x = p := by
  constructor
  · intro h
    have sat : ∀ q : Q, q+q+q = q+q := by intro q; cases q <;> rfl
    have e : x+x+x = x+x := Grade.ext fun c => sat (x.get c)
    exact ⟨x+x,by rw [← Rig.aa,e,e],by rw [← Rig.aa,h,h],e⟩
  · rintro ⟨p,_,a,b⟩
    calc
      w+x = w+p+x := by rw [a]
      _ = w := by rw [Rig.aa,b,a]

/-- A channel can be demanded repeatedly precisely when its allowance
is a nonzero idempotent. Zero itself is idempotent but supplies nothing. -/
theorem channel_repeat (w x : Q) :
    w+x = w ↔ (x ≠ 0 → w ≠ 0 ∧ w+w = w) := by
  cases w <;> cases x <;> decide

theorem capture_iff_idempotent {r u} :
    Capture r u ↔ ∀ i b, r[i]? = some b → (u i).get 0 ≠ 0 →
      b.mode.weight.get 0 ≠ 0 ∧ b.mode.weight.get 0 + b.mode.weight.get 0 = b.mode.weight.get 0 := by
  unfold Capture
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => channel_repeat ..

theorem reuse_iff_idempotent {r u} :
    Yuta.Typing.Reusable r u ↔ ∀ i b, r[i]? = some b →
      ∃ p : D, p+p = p ∧ b.mode.weight+p = b.mode.weight ∧ p+u i = p := by
  unfold Yuta.Typing.Reusable
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => absorb_iff_idempotent ..

/-- A mixed budget permits arbitrary extra hidden uses and no extra
live use. This strengthens the logical-only capture test. -/
theorem mixedExtra (x : D) :
    (∀ y, Admits mixed y → Admits mixed (x+y)) ↔ x.get 1 = 0 := by
  exact Usage.absorb_budget.symm.trans (mixedCapture x)

theorem mixedNotRepeatable :
    ¬ ∀ x y, Admits mixed x → Admits mixed y → Admits mixed (x+y) := by
  rw [repeat_iff]
  intro h
  have eq := capture.2.2
  rw [h,capture.2.1] at eq
  contradiction

-- Cost at the call boundary vs. actual occurrences in one body.
theorem charge (x : D) :
    (Grant.ghostReuse.weight * x).get 1 = .none ∧ (mixed * x).get 1 = x.get 1 ∧
    (mixed * x).get 0 = (Grant.ghostReuse.weight * x).get 0 ∧
    ((Grant.ghostReuse.weight * x).get 0 = .many ↔ x.get 0 ≠ .none) := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem mixedFits (m : Grant) :
    Fits m mixed ↔ m = .reuse ∨ m = .mixed := by
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- For a hidden transfer used exactly once, no contraction is needed.
-- Making the same position an index cannot discharge that obligation.
theorem exactHidden (t : Trace) (z : t.count live = 0) :
    Fits .erased (cost t) ↔ t.count hidden = 1 := by
  simp only [Usage.fits_iff,Fin.forall_fin_two,Usage.small_iff,(counts t).1,(counts t).2,z,Nat.add_zero]
  change ((clip (t.count hidden) = 1 ∨ Q.once = .many) ∧ (clip 0 = 0 ∨ Q.none = .many)) ↔ _
  simp [clip_one,show clip 0 = 0 from rfl]

namespace Permission
/-- Check a complete bill and an additional, freely repeatable charge.
The two may differ, e.g. one live transfer plus a hidden capture. -/
def accepts (p : Grant) (bill extra : D) : Bool :=
  decide (∀ c, Usage.Small (bill.get c) (p.weight.get c)) &&
  decide (∀ c, extra.get c ≠ 0 → p.weight.get c = .many)

theorem accepts_iff (p : Grant) (bill extra : D) :
    accepts p bill extra = true ↔ Fits p bill ∧ p.weight + extra = p.weight := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,Usage.fits_iff,Usage.absorb_channels]

theorem copy_rules (d : Yuta.Typing.Sig) (ctx : Ctx) (m : Grant) (a x : Expr) :
    (Asks d ctx ⟨m,a⟩ ↔ m.weight.get 0 = .many → Copyable d (marks ctx) a) ∧
    (Gives d ctx m x ↔ m.marked = true → Copyable d (marks ctx) x) := by
  simp only [Gives,Grant.marked_iff,Grant.logical_eq,beq_iff_eq,iff_self,and_self,Asks]

theorem split_iff (bill extra : D) :
    accepts .mixed bill extra = true ↔ bill.get 1 = 1 ∧ extra.get 1 = 0 := by
  rw [accepts_iff,Usage.fits_iff]
  exact and_congr (admitsMixed _) (mixedCapture extra)

/-- A complete bill includes the required live transfer of each mixed slot.
This does not constrain an extra erased charge made alongside that bill. -/
theorem reusable_iff_no_mixed {g u} (paid : Yuta.Typing.Budget g u) (cap : Capture g u) :
    Yuta.Typing.Reusable g u ↔ ∀ (i : Nat) (b : Binder), g[i]? = some b → b.mode.weight ≠ Grant.mixed.weight := by
  constructor
  · intro reuse i b e eq
    have one := Usage.fits_iff.mp (paid i b e) 1
    have safe : b.mode.weight + u i = b.mode.weight := reuse i b e
    rw [eq] at one safe
    have z := (mixedCapture _).mp safe
    exact absurd (z.symm.trans (one.2 (by decide))) (by decide)
  · exact fun h i b e => (Usage.capture_general _).mpr (h i b e) _ (cap i b e)
      (Usage.fits_iff.mp (paid i b e))

/-- The live transfer is legal once and passes the logical check. Only
its erased projection can be used repeatedly. -/
theorem mixed_boundary :
    Fits .mixed 1 ∧ mixed.get 0 + (1 : D).get 0 = mixed.get 0 ∧
    mixed + (1 : D) ≠ mixed ∧ mixed + e = mixed := by
  exact ⟨by decide, rfl, fun h => absurd ((mixedCapture 1).mp h) (by decide),
    (mixedCapture e).mpr rfl⟩

#guard accepts .mixed 1 e
#guard accepts .mixed mixed g
#guard !accepts .mixed 1 1
#guard !accepts .mixed e 0

end Permission

-- Sample executions of the classifier.
#guard need (cost [mention,mention]) == ⟨true,false,false⟩
#guard need (cost [mention,hidden]) == ⟨false,false,false⟩
#guard need (cost [hidden,hidden]) == ⟨false,true,false⟩
#guard need (cost [mention,live]) == ⟨false,false,false⟩
#guard need (cost [hidden,live]) == ⟨false,true,false⟩
#guard need (cost [live,live]) == ⟨false,true,true⟩
end Yuta.Origin.Reference
