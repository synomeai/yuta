import research.ResourceOrigin.Six
import research.ResourceOrigin.Witness
import Yuta.Kernel.UseSplit
import Yuta.Kernel.SlotCode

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

-- A right may be absent, used exactly once or need contraction.
-- Weakening (unused input) is separate from contraction.
structure Need where
  discard : Bool
  logical : Bool
  runtime : Bool
  deriving DecidableEq, Repr

def need (u : D) : Need :=
  ⟨u.get 0 == .none, u.get 0 == .many, u.get 1 == .many⟩

def Permits (p : Need) (u : D) : Prop :=
  (u.get 0 = .none → p.discard = true) ∧
  (u.get 0 = .many → p.logical = true) ∧
  (u.get 1 = .many → p.runtime = true)

def Includes (p q : Need) : Prop :=
  (q.discard → p.discard) ∧ (q.logical → p.logical) ∧ (q.runtime → p.runtime)

theorem least (p : Need) (u : D) : Permits p u ↔ Includes p (need u) := by
  simp [Permits,Includes,need]

private theorem next (n : Nat) : clip (n+1) = 1 + clip n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem counts (t : Trace) :
    (cost t).get 0 = clip (t.count hidden + t.count live) ∧
    (cost t).get 1 = clip (t.count live) := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t ih =>
    have h : cost (a::t) = cost [a] + cost t := parallel [a] t
    rw [h]
    change (cost [a]).get 0 + (cost t).get 0 = _ ∧
      (cost [a]).get 1 + (cost t).get 1 = _
    rw [ih.1,ih.2]
    cases a <;> simp [Nat.add_right_comm _ 1, ← Nat.add_assoc]
    all_goals first | exact ⟨Rig.za _,Rig.za _⟩ | rw [next] <;> exact ⟨rfl, Rig.za _⟩ |
      rw [next,next] <;> exact ⟨rfl,rfl⟩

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
    constructor
    · intro h
      have q := (counts t).1
      rw [h] at q
      change Q.none = clip _ at q
      have n : t.count hidden + t.count live = 0 := by
        generalize t.count hidden + t.count live = k at *
        cases k with
        | zero => rfl
        | succ k => cases k <;> contradiction
      intro a ha
      cases a with
      | mention => rfl
      | hidden | live => have := List.count_pos_iff.mpr ha; omega
    · intro h
      have e : paths t = [] := by
        unfold paths
        induction t with
        | nil => rfl
        | cons a t ih =>
          have eq := h a (by simp)
          subst a
          exact ih (fun x hx => h x (by simp [hx]))
      rw [cost,e]; rfl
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
theorem freeBinder (m : Mode) :
    (∀ x : D, m.weight * x = 0) ↔ m = .index ∨ m = .copied := by
  constructor
  · intro h
    have e := congrArg (fun x : D => x.get 0) (h 1)
    cases m with
    | index => exact .inl rfl
    | copied => exact .inr rfl
    | pass p => cases p <;> contradiction
  · rintro (rfl|rfl) x <;> exact Rig.zm x

-- A checked kernel experiment. The value is itself a one-shot function.
-- Its type fails Copyable even after arbitrary reduction.
namespace Kernel
open Closure.Separation (d)
open Surface.Machine
abbrev onceM : Mode := .pass .linear
abbrev ghostM : Mode := .pass .ghostReuse
abbrev erasedM : Mode := .pass .erased
def token : Expr := .pi .once onceM (.univ 1) (.univ 1)
def item (m : Mode) : Item := ⟨m,token,none⟩
abbrev env (m : Mode) := scope [item m]

theorem notCopy : ¬ Copyable d.sig (marks []) token := by
  rintro ⟨n,h,c⟩
  obtain ⟨a,b,rfl,_,_⟩ := h.pi
  simp [copies] at c

theorem notGhostParameter : ¬ Asks d.sig [] ⟨ghostM,token⟩ :=
  fun h => notCopy (h (by decide))

theorem formed (m : Mode) : Built d [item m] := by
  apply BuiltWith.cons .nil
  refine ⟨?_,⟨_,.usePi (fun h => by cases h) .useUniv .useUniv⟩,fun _ h => by cases h⟩
  simp only [item,Scope.at_,token,place]
  exact ⟨2,.pi (l := 2) (r := 2) .univ .univ⟩

def field : Event → Mode
  | mention => .index
  | hidden => erasedM
  | live => onceM

def result (a b : Event) := Expr.sigma (field a) (field b) token token
def twice (a b : Event) := Expr.pack (result a b) (.var 0) (.var 0)

theorem amount (a b : Event) : Real.amount (field a) (field b) 0 = cost [a,b] := by
  cases a <;> cases b <;> apply Grade.ext <;> intro i <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

-- Exact criterion for any pair of positions in any of the six frames.
theorem checked (m : Mode) (a b : Event) :
    (∃ u, TermOK d (env m) (twice a b) (result a b) u) ↔ Fits m (cost [a,b]) := by
  rw [← amount]
  constructor
  · rintro ⟨u,_,p,h⟩
    cases p with
    | usePack j _ x y _ _ =>
      simp only [Scope.at_,result,place] at j
      obtain ⟨rfl,rfl,_,_⟩ := j.sigma
      cases x
      cases y
      exact h 0 ⟨m,.univ 0⟩ rfl
  · intro cap
    have j := Yuta.Typing.Derivation.var (conversion := true) (d := d.sig) (g := (env m).ctx) (i := 0)
      (b := ⟨m,token⟩) (by simp [env,scope,Scope.add,Scope.bind,item,token,Scope.at_,place])
    have typ : ∀ (r : Scope), Admit d r false token Yuta.Metatheory.zero := by
      intro r
      exact .usePi (fun e => by cases e) .useUniv .useUniv
    refine ⟨Real.amount (field a) (field b),?_,?_,?_⟩
    · simp only [Scope.at_,twice,result,token,place]
      refine .pack (a := token) (e := token) (b := field a) (c := field b)
        (.sigma (l := 2) (r := 2) (.pi (l := 2) (r := 2) .univ .univ)
          (.pi (l := 2) (r := 2) .univ .univ)) (.refl _) (.cons ?_ (.cons ?_ .nil))
      all_goals simpa [env,scope,Scope.add,Scope.bind,item,token,up,Yuta.Term.subst,mapVars,lift] using j
    · refine .usePack (b := field a) (c := field b) (s := result a b) (l := token) (r := token) ?_
        (.useSigma ?_ ?_ (typ _) (typ _))
        (.useVar (by simp [env,scope,Scope.add,item,Scope.bind]))
        (.useVar (by simp [env,scope,Scope.add,item,Scope.bind])) ?_ ?_
      · simp only [result,token,Scope.at_,place]; exact .refl _
      · cases a <;> exact fun h => by cases h
      · cases b <;> exact fun h => by cases h
      · cases a <;> exact fun h => by cases h
      · cases b <;> exact fun h => by cases h
    · change Yuta.Typing.Budget [⟨m,.univ 0⟩] _
      rintro (_|i) v h
      · cases h; exact cap
      · simp at h

theorem sameCode (a : Event) (h : a ≠ live) :
    Emits d.sig (env onceM) [true] (twice a live)
      (.pair false true .absent (.slot 0)) := by
  cases a with
  | live => contradiction
  | mention | hidden =>
    exact Generates.pack (a := result _ live) (x := .var 0) (y := .var 0)
      (b := field _) (c := onceM) (A := token) (B := token)
      (by simp [result,token,place]; exact .refl _) .slot .slot

theorem separation :
    (∃ u, TermOK d (env onceM) (twice mention live) (result mention live) u) ∧
    ¬ (∃ u, TermOK d (env onceM) (twice hidden live) (result hidden live) u) := by
  rw [checked,checked]; decide

-- Supplying an open assumption grants its declared budget. It does not
-- construct a lambda parameter with that permission.
theorem openGhost :
    Built d [item ghostM] ∧
    (∃ u, TermOK d (env ghostM) (twice hidden hidden) (result hidden hidden) u) ∧
    ∀ u, ¬ Admit d {} true (.lam .once ghostM token (twice hidden hidden)) u := by
  refine ⟨formed _, (checked ..).mpr (by decide), ?_⟩
  intro u h
  cases h with
  | useLam a _ _ _ =>
    apply notGhostParameter
    simpa [token,Scope.at_,place] using a

end Kernel

-- A contract must cover *all* its possible clients. For an open contract
-- we also require permission to discard an unused, supplied right.
open Kernel (ghostM onceM erasedM)
def Covers (p : Need) (ok : D → Prop) := ∀ u, ok u → Permits p u

theorem ghostContract (p : Need) :
    Covers p (Fits ghostM) ↔ p.discard ∧ p.logical := by
  constructor
  · intro h
    exact ⟨(h 0 (by decide)).1 rfl, (h g (by decide)).2.1 rfl⟩
  · rintro ⟨d,l⟩ u ok
    refine ⟨fun _ => d,fun _ => l,?_⟩
    have h := (ok 1).2
    intro e
    rw [e] at h
    contradiction

-- Exactly one live transfer, with an arbitrary number of hidden transfers.
theorem mixedContract (p : Need) :
    Covers p (fun u => u.get 1 = .once) ↔ p.logical := by
  constructor
  · intro h
    exact (h mixed rfl).2.1 rfl
  · intro h u hu
    refine ⟨?_,fun _ => h,by simp [hu]⟩
    intro z
    have mono := u.ordered 0 1 (by decide)
    rw [z,hu] at mono
    contradiction

-- With mentions only, exact linear usage still suffices.
theorem justReferences (t : Trace) (zero : hidden ∉ t) (one : t.count live = 1) :
    Fits onceM (cost t) ∧ need (cost t) = ⟨false,false,false⟩ := by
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
theorem alias : Fits erasedM (cost [hidden]) ∧
    ¬ Fits erasedM (cost ([hidden] ++ [hidden])) ∧
    Fits erasedM (cost ([mention] ++ [hidden])) := by decide

-- A many-call closure cannot capture a live-once right on the basis of
-- the first component alone. The second invocation duplicates live demand.
theorem capture : mixed.get 0 = .many ∧ mixed.get 1 = .once ∧
    (mixed + mixed).get 1 = .many := by decide

-- Cost at the call boundary vs. actual occurrences in one body.
theorem charge (x : D) :
    (ghostM.weight * x).get 1 = .none ∧ (mixed * x).get 1 = x.get 1 ∧
    (mixed * x).get 0 = (ghostM.weight * x).get 0 ∧
    ((ghostM.weight * x).get 0 = .many ↔ x.get 0 ≠ .none) := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem mixedOnlyReuse (m : Mode) :
    Fits m mixed ↔ m = .pass .reuse := by
  cases m with
  | pass k => cases k <;> decide
  | _ => decide

-- For a hidden transfer used exactly once, no contraction is needed.
-- Making the same position an index cannot discharge that obligation.
theorem exactHidden (t : Trace) (z : t.count live = 0) :
    Fits erasedM (cost t) ↔ t.count hidden = 1 := by
  constructor
  · intro h
    have eq := h.exact rfl
    have c := (counts t).1
    rw [eq,z,Nat.add_zero] at c
    change Q.once = clip _ at c
    generalize t.count hidden = n at *
    cases n with
    | zero => contradiction
    | succ n => cases n <;> first | rfl | contradiction
  · intro o
    have eq : cost t = erasedM.weight := by
      apply Grade.ext
      intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rw [(counts t).1,z,o]; rfl
      · rw [(counts t).2,z]; rfl
    rw [eq]; decide

-- Sample executions of the classifier.
#guard need (cost [mention,mention]) == ⟨true,false,false⟩
#guard need (cost [mention,hidden]) == ⟨false,false,false⟩
#guard need (cost [hidden,hidden]) == ⟨false,true,false⟩
#guard need (cost [mention,live]) == ⟨false,false,false⟩
#guard need (cost [hidden,live]) == ⟨false,true,false⟩
#guard need (cost [live,live]) == ⟨false,true,true⟩
end Yuta.Origin.Reference
