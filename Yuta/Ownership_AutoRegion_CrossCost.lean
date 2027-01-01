import Yuta.Ownership_AutoRegion_Cross

/-! Construction bound for the nonrecursive fragment accepted by spec.
Count every child of a constructor but only one alternative of a case.
This is an upper bound on syntax paths, not the allocator's event count. -/
namespace AutoRegion.Cross
open Surface.Machine

def peakArm (ns : List Nat) := ns.foldr max 0

def cost : Code → Nat
  | .slot _ | .absent => 0
  | .fn b => cost b
  | .node _ _ xs => (xs.map cost).sum + 1
  | .pair _ _ x y => cost x + cost y + 1
  | .split x b | .call x b => cost x + cost b
  | .elim _ arms x => cost x + peakArm (arms.map cost)

theorem armBound {a : Code} {xs : List Code} (h : a ∈ xs) :
    cost a ≤ peakArm (xs.map cost) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change cost a ≤ max (cost x) (peakArm (xs.map cost))
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

theorem mapBound {f : Code → Option Code} {xs ys : List Code} {k : Nat}
    (m : xs.mapM f = some ys) (h : ∀ x y, f x = some y → cost y ≤ cost x + k) :
    peakArm (ys.map cost) ≤ peakArm (xs.map cost) + k ∧
    (k = 0 → (ys.map cost).sum ≤ (xs.map cost).sum) := by
  induction xs generalizing ys with
  | nil => simp at m; subst ys; simp
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at m
    obtain ⟨y,a,z,b,rfl⟩ := m
    have := h _ _ a
    have aux := ih b
    simp only [peakArm,List.map_cons,List.foldr_cons,List.sum_cons] at *
    omega

def Small (es : List Code) := ∀ x ∈ es, eligible x = true

theorem peelBound {xs es a env b} (h : peel xs es a = some (env,b))
    (s : Small es) (u : Small xs) : Small env ∧ cost b = cost a := by
  induction xs generalizing es a with
  | nil => simp [peel] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨s,rfl⟩
  | cons x xs ih =>
    cases a <;> try contradiction
    rename_i body
    simp [Small] at u
    simpa only [cost] using ih (es := x::es) (a := body) (by simpa [peel] using h)
      (by simp [Small,u.1]; exact s) u.2

theorem leafCost {x} (h : leaf x = true) : cost x = 0 ∧ eligible x = true := by
  cases x <;> simp_all [leaf,cost,eligible]

theorem smallCost {x} (h : eligible x = true) : cost x ≤ 1 := by
  cases x with
  | node k j xs =>
    simp [eligible] at h
    have zero : xs.map cost = xs.map (fun _ => 0) :=
      List.map_congr_left fun x m => (leafCost (h _ m)).1
    simp [cost,zero]; clear h zero; induction xs <;> simp_all
  | pair l r x y =>
    simp [eligible] at h
    simp [cost,(leafCost h.1).1,(leafCost h.2).1]
  | _ => simp_all [eligible,leaf,cost]

-- An actual box can contribute at most once, and only at a return.
theorem specBound {t ret es c out} (p : spec t ret es c = some out) (s : Small es) :
    cost out ≤ cost c + ret.toNat := by
  induction t generalizing es c out ret with
  | zero => contradiction
  | succ t ih =>
    cases c with
    | slot i =>
      simp [spec,Option.bind_eq_some_iff] at p
      rcases p.2 with rfl|h
      · simpa [cost] using smallCost (s out (List.mem_of_getElem? p.1))
      · simp [(leafCost h).1]
    | absent => simp [spec] at p; subst out; simp
    | node k j xs =>
      simp [spec,Option.bind_eq_some_iff] at p
      obtain ⟨ys,m,rfl⟩ := p
      have h := (mapBound (k := 0) m (fun _ _ eq => ih eq s)).2 rfl
      simp only [cost]; omega
    | pair l r x y =>
      simp [spec,Option.bind_eq_some_iff] at p
      obtain ⟨a,ha,b,hb,rfl⟩ := p
      have h := ih ha s
      have k := ih hb s
      simp only [cost,Bool.toNat_false] at *
      omega
    | split x b =>
      cases x <;> try contradiction
      simp [spec,Option.bind_eq_some_iff] at p
      obtain ⟨e,he,p⟩ := p
      cases e <;> try contradiction
      have h := s _ (List.mem_of_getElem? he)
      simp [eligible] at h
      simp only [cost,Nat.zero_add]
      apply ih p
      simp [Small,(leafCost h.1).2,(leafCost h.2).2]
      exact s
    | elim rs arms x =>
      cases x <;> try contradiction
      simp [spec,Option.bind_eq_some_iff] at p
      obtain ⟨e,he,p⟩ := p
      have h := s _ (List.mem_of_getElem? he)
      split at p
      · simp only [Option.bind_eq_some_iff] at p
        obtain ⟨row,_,a,ha,p⟩ := p
        split at p <;> try contradiction
        obtain ⟨⟨env,b⟩,hp,hb⟩ := Option.bind_eq_some_iff.mp p
        simp [eligible] at h
        obtain ⟨sm,eq⟩ := peelBound hp s (fun x m => (leafCost (h x m)).2)
        have := ih hb sm
        have m := armBound (List.mem_of_getElem? ha)
        change cost out ≤ cost b + ret.toNat at this
        simp only [cost,Nat.zero_add]; omega
      · split at p <;> try contradiction
        rename_i cond
        simp [Option.bind_eq_some_iff] at p
        obtain ⟨bs,m,rfl⟩ := p
        simpa only [cost,(leafCost cond.1).1,Nat.zero_add] using
          (mapBound (k := ret.toNat) m (fun _ _ eq => ih eq s)).1
    | _ => contradiction

def headSlot : Code → Option Nat
  | .call f _ => headSlot f
  | .slot i => some i
  | _ => none

theorem positive {xs : List Code} (sm : Small xs) (h : ∃ x ∈ xs, leaf x = false) :
    1 ≤ (xs.map cost).sum := by
  obtain ⟨x,m,e⟩ := h
  have a := sm x m
  have b : 1 ≤ cost x := by cases x <;> simp_all [eligible,leaf,cost]
  clear sm a e
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl|hm
    · omega
    · have := ih hm; omega

-- At least one newly constructed argument is required by resolve.
-- Even if a branch returns it intact, the worst branch uses no more
-- constructions than the callee plus this single wrapper.
theorem resolveBound {t tab c xs out} (ok : resolve t tab c xs = some out) :
    ∃ (i : Nat) (b : Code), headSlot c = some i ∧ tab[i]? = some (some (.fn b)) ∧
      cost out ≤ cost b + 1 ∧ 1 ≤ cost c + (xs.map cost).sum := by
  induction c using Code.rec (motive_2 := fun _ => True) generalizing xs with
  | call u x ih _ =>
    simpa only [headSlot,cost,List.map_cons,List.sum_cons,Nat.add_assoc] using
      ih (xs := x::xs) (by simpa [resolve] using ok)
  | slot i =>
    simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨sm,_,w⟩,entry,h,p⟩ := ok
    cases entry <;> try contradiction
    rename_i fn
    cases fn <;> try contradiction
    rename_i b
    obtain ⟨⟨env,a⟩,hp,ha⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨s,e⟩ := peelBound hp (by simp [Small]) sm
    refine ⟨i,b,rfl,h,?_,by simpa [cost] using positive sm w⟩
    have bound : cost out ≤ cost a + 1 := specBound ha s
    simpa only [e,cost] using bound
  | _ => first | trivial | contradiction

-- The callee can consume a wrapper without constructing anything.
private def takeBox : Code := .fn (.elim [[false]] [.fn (.slot 0)] (.slot 0))
private def sendBox : Code := .call (.slot 1) (.node "K" 0 [.slot 0])

attribute [local simp] sendBox resolve localArg localArg.matchesLocal eligible leaf takeBox peel spec
example : resolve 2 [none,some takeBox] sendBox [] = some (.slot 0) := by simp
example : resolve 2 [some (.node "G" 0 []),some takeBox] sendBox [] = none := by simp
example : resolve 2 [none,some (.fn (.slot 1))] sendBox [] = none := by simp
example : resolve 2 [none,some (.fn (.fn (.slot 0)))] sendBox [] = none := by simp
example : resolve 2 [none,some (.fn (.elim [[true]] [.fn (.slot 0)] (.slot 0)))]
    sendBox [] = none := by simp

#print axioms specBound
#print axioms resolveBound
end AutoRegion.Cross
