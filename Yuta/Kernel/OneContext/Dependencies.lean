import Yuta.Kernel.OneContext.Strengthening
import Yuta.Kernel.OneContext.Module
import Yuta.Kernel.OneContext.Revision

namespace Param
open UK2 UK3

/-- Original de Bruijn indices in the order used by shrinkCtx. -/
def dependencies : Ctx → Nat → List Nat
  | [], _ => []
  | b :: g, m =>
    if m.testBit 0 then
      0 :: (dependencies g ((m >>> 1) ||| footprint b.ty)).map Nat.succ
    else (dependencies g (m >>> 1)).map Nat.succ

-- Carry the original offset in the executable so that skipping a binder
-- never has to traverse or copy all the retained positions.
private def fromOffset : Ctx → Nat → Nat → List Nat
  | [], _, _ => []
  | b :: g, m, n =>
    if m.testBit 0 then
      n :: fromOffset g ((m >>> 1) ||| footprint b.ty) (n+1)
    else fromOffset g (m >>> 1) (n+1)

private theorem offset_eq (g : Ctx) (m n : Nat) :
    fromOffset g m n = (dependencies g m).map (n + ·) := by
  induction g generalizing m n with
  | nil => rfl
  | cons b g ih =>
    rw [fromOffset, dependencies]
    split <;> simp [ih,List.map_map,Function.comp_def,Nat.add_comm,Nat.add_left_comm]

private def positions (g : Ctx) (m : Nat) := fromOffset g m 0

@[csimp] private theorem dependencies_eq : dependencies = positions := by
  funext g m
  simp [positions,offset_eq]

/-- Cover the requested positions and the annotations of retained binders.
Only positions in this context are candidates. -/
def Covers (g : Ctx) (m : Nat) (p : Nat → Prop) : Prop :=
  (∀ i, i < g.length → m.testBit i = true → p i) ∧
  ∀ i b, g[i]? = some b → p i → ∀ k, i+1+k < g.length →
    (footprint b.ty).testBit k = true → p (i+1+k)

theorem dependencies_least (g : Ctx) (m : Nat) {p} (h : Covers g m p) :
    ∀ i ∈ dependencies g m, p i := by
  induction g generalizing m p with
  | nil => simp [dependencies]
  | cons b g ih =>
    have rest : Covers g (m >>> 1) (fun i => p (i+1)) := by
      constructor
      · intro i l e
        exact h.1 (i+1) (by simp [l]) (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using e)
      · intro i c f a k l e
        have := h.2 (i+1) c (by simpa using f) a k (by simp; omega) e
        rw [show i+1+k+1 = i+1+1+k by omega]; exact this
    rw [dependencies]
    split
    · rename_i bit
      have here := h.1 0 (by simp) bit
      have more : Covers g ((m >>> 1) ||| footprint b.ty) (fun i => p (i+1)) := by
        refine ⟨fun i l e => ?_,rest.2⟩
        rw [Nat.testBit_or,Bool.or_eq_true] at e
        exact e.elim (rest.1 i l) (fun w => by
          simpa [Nat.add_comm] using h.2 0 b rfl here i (by simp [Nat.add_comm,l]) w)
      exact List.forall_mem_cons.mpr ⟨here,List.forall_mem_map.mpr (ih _ more)⟩
    · exact List.forall_mem_map.mpr (ih _ rest)

theorem dependencies_cover (g : Ctx) (m : Nat) :
    Covers g m (fun i => i ∈ dependencies g m) := by
  induction g generalizing m with
  | nil => simp [Covers]
  | cons b g ih =>
    let n := if m.testBit 0 then (m >>> 1) ||| footprint b.ty else m >>> 1
    have tail (i : Nat) : i+1 ∈ dependencies (b::g) m ↔ i ∈ dependencies g n := by
      unfold n
      split <;> rename_i h <;> simp [dependencies,h]
    have head : 0 ∈ dependencies (b::g) m ↔ m.testBit 0 = true := by
      rw [dependencies]; split <;> rename_i h <;> simp [h]
    constructor
    · intro i l e
      cases i with
      | zero => exact head.mpr e
      | succ i =>
        apply (tail i).mpr
        apply (ih n).1 i (by simpa using l)
        have w : (m >>> 1).testBit i = true := by simpa [Nat.testBit_shiftRight,Nat.add_comm] using e
        unfold n; split <;> simp [Nat.testBit_or,w]
    · intro i c f a k l e
      cases i with
      | zero =>
        obtain rfl : b = c := by simpa using f
        rw [show 0+1+k = k+1 by omega,tail]
        apply (ih n).1 k (by simp at l; omega)
        simp [n,head.mp a,Nat.testBit_or,e]
      | succ i =>
        rw [show i.succ+1+k = i+1+k+1 by omega,tail]
        exact (ih n).2 i c (by simpa using f) ((tail i).mp a) k (by simp at l; omega) e

theorem dependencies_length (g : Ctx) (m : Nat) :
    (dependencies g m).length = (shrinkCtx g m).1.length := by
  induction g generalizing m with
  | nil => rfl
  | cons b g ih => simp only [dependencies,shrinkCtx]; split <;> simp [ih]

end Param

namespace OneContext
open UK2 UK3 Param
variable {D : Fams} {S U : Scope} {t a : Expr} {xs ys zs : List Item}

/-- Fixed signature. These are open context positions after substitution,
not a list of definitions that may safely change before substitution. -/
def Scope.roots (s : Scope) (x A : Expr) :=
  footprint (s.at_ x) ||| footprint (s.at_ A)

def CheckedTerm.required (_ : CheckedTerm D S t a) :=
  dependencies S.ctx (S.roots t a)

theorem CheckedTerm.required_iff (j : CheckedTerm D S t a) (i : Nat) :
    i ∈ j.required ↔ ∀ p, Covers S.ctx (S.roots t a) p → p i :=
  ⟨fun h _ c => dependencies_least _ _ c i h,fun h => h _ (dependencies_cover ..)⟩

/-- Compute the projected judgment once and retain the original indices. -/
def CheckedTerm.projectCtx (j : CheckedTerm D S t a) :=
  let (g,s) := shrinkCtx S.ctx (S.roots t a)
  (j.required, g, run s (S.at_ t), run s (S.at_ a))

theorem CheckedTerm.projectCtx_ok (ok : Ready D.sig) (k : Known D S) (j : CheckedTerm D S t a) :
    let (ids,g,x,A) := j.projectCtx
    ids.length = g.length ∧ Formed D.sig g ∧ Types D.sig g x A ∧ TypeOf D.sig g A :=
  ⟨dependencies_length ..,j.strengthen ok k⟩

theorem Filling.trans (f : Filling D xs ys) (g : Filling D ys zs) : Filling D xs zs := by
  induction g with
  | refl => exact f
  | step h _ ih => exact .step h ih

theorem Follows.checked (ok : Ready D.sig) (f : Follows D S U)
    (j : CheckedTerm D S t a) : CheckedTerm D U t a := by
  obtain ⟨ty,⟨v,b⟩,u,h⟩ := j
  refine ⟨?_,?_,u,f.term ok h⟩
  · cases f with
    | mk r => rw [atMap]; exact moveType ok r ty
  · cases f with
    | mk r => exact ⟨v,b.move ok ⟨_,ty.choose_spec⟩ r⟩

/-- Preserve the annotation as well as the checked body and its budget. -/
theorem Filling.checked (T : Table D) (built : Built D xs) (f : Filling D xs ys)
    (j : CheckedTerm D (scope xs) t a) : Built D ys ∧ CheckedTerm D (scope ys) t a := by
  induction f with
  | refl => exact ⟨built,j⟩
  | step body _ ih =>
    obtain ⟨next,moved⟩ := ih.1.fill T body
    exact ⟨next,moved.checked T.ready ih.2⟩

/-- Both branches start at the same checked open judgment. No claim about
equality of results or about judgments obtained only after the old fill. -/
theorem Filling.exchangeChecked (T : Table D) (built : Built D xs)
    (old : Filling D xs ys) (new : Filling D xs zs) (j : CheckedTerm D (scope xs) t a) :
    CheckedTerm D (scope ys) t a ∧ CheckedTerm D (scope zs) t a :=
  ⟨(old.checked T built j).2,(new.checked T built j).2⟩

private theorem Filling.underItem (i : Item) (f : Filling D xs ys) :
    Filling D (i::xs) (i::ys) := by
  induction f with
  | refl => exact .refl _
  | @step late _ _ _ _ h _ ih => exact .step (late := i::late) h ih

/-- Read the executable revision as successive fillings of the same
renamed interface. Later entries stay in place at every step. -/
theorem revised_filling (r : Ren) (late base : List Item) (bs : List (Option Expr))
    (h : Built D (revised r late bs ++ base)) :
    Filling D (revised r late [] ++ base) (revised r late bs ++ base) := by
  induction late generalizing bs with
  | nil => exact .refl _
  | cons i is ih =>
    simp only [revised,List.head?_nil,List.tail_nil,List.cons_append] at h ⊢
    cases h with
    | cons prev ok =>
      have f := ih bs.tail prev
      cases i with
      | mk mode ty body =>
        cases body with
        | some _ => exact f.underItem _
        | none =>
          cases e : bs.head? with
          | none => exact f.underItem _
          | some b =>
            cases b with
            | none => exact f.underItem _
            | some t =>
              rw [e] at ok
              exact .step (late := []) ok (f.underItem _)

theorem Linked.revise_filling (T : Table D) (start : Linked D xs)
    (late : List Item) (h : Built D (late ++ xs)) (bs : List (Option Expr))
    {l} (hit : start.revise T late h bs = some l) :
    Filling D (revised start.ren late [] ++ start.out.items) l.out.items := by
  have eq := start.revise_exact T late h bs
  rw [hit] at eq
  have built := l.out.built
  rw [eq.2] at built ⊢
  exact revised_filling _ _ _ _ built

/-- Reuse one open judgment across two successful calls to the real reviser. -/
theorem Linked.exchange (T : Table D) (start : Linked D xs)
    (late : List Item) (h : Built D (late ++ xs))
    (openBuilt : Built D (revised start.ren late [] ++ start.out.items))
    (j : CheckedTerm D (scope (revised start.ren late [] ++ start.out.items)) t a)
    {bs cs l l'} (old : start.revise T late h bs = some l)
    (new : start.revise T late h cs = some l') :
    CheckedTerm D (scope l.out.items) t a ∧ CheckedTerm D (scope l'.out.items) t a :=
  Filling.exchangeChecked T openBuilt (start.revise_filling T late h bs old)
    (start.revise_filling T late h cs new) j

end OneContext
