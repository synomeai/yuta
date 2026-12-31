import InlineRelease
import UseSplit

/-! Cumulative usage at every logical return. The existential witnesses
may depend on the boundary. With reuse their supports need not be disjoint.
No runtime usage vectors or ownership tables are added. -/
namespace Audit
open UK2 UK3 Yuta.Memory
open RecursiveRelease (term args arms Plan)
open ReadSub (both bind keeps fixed)
open InlineRelease (Guard)
abbrev Row := ReadSub.Mask

def Subset (m n : Row) := ∀ i, m i = true → n i = true

def Bounds (p : Plan) := ∀ m ∈ p.all, Subset m p.result.use

theorem finish {p : Plan} (last : Subset (p.result.ask true) p.result.use)
    (h : ∀ m ∈ p.rows, Subset m p.result.use) : Bounds p := by
  intro m hm
  rcases List.mem_append.mp hm with a|a
  · exact h m a
  · obtain rfl := List.mem_singleton.mp a
    exact last

theorem last {p : Plan} (h : Bounds p) : Subset (p.result.ask true) p.result.use :=
  h _ (by simp [RecursiveRelease.Plan.all])

theorem serial {x y : Plan} (l : Bounds x) (r : Bounds y) :
    ∀ m ∈ RecursiveRelease.serial x y, Subset m (both y.result.use x.result.use) := by
  intro m hit
  rcases List.mem_append.mp hit with a|a <;>
    obtain ⟨n,mem,rfl⟩ := List.mem_map.mp a <;> intro i <;> simp only [both,Bool.or_eq_true]
  · exact fun h => (h.imp (l n mem i) id).symm
  · exact fun h => h.imp (r n mem i) (last l i)

theorem split {x y : Plan} (l : Bounds x) (r : Bounds y) :
    ∀ m ∈ RecursiveRelease.splitRows x y, Subset m (both x.result.use (bind y.result.use 2)) := by
  intro m hit
  rcases List.mem_append.mp hit with a|a <;>
    obtain ⟨n,mem,rfl⟩ := List.mem_map.mp a <;> intro i <;> simp only [both,Bool.or_eq_true]
  · exact fun h => h.imp (l n mem i) id
  · exact fun h => h.imp (last l i) (r n mem (i+2))

theorem ret (z : Tree) : Subset ((term z).result.ask true) (term z).result.use := by
  rw [RecursiveRelease.project]; exact ResultSub.reads z true

def Branches (bs : Methods) := ∀ p ∈ (arms bs).branches, Bounds p

theorem bound {d g t z u} (p : Paid d g t z u) : Bounds (term z) := by
  induction p using Paid.rec
    (motive_2 := fun _ _ _ es _ _ => Bounds (args es))
    (motive_3 := fun _ _ _ _ bs _ _ => Branches bs) with
  | var | imm | lam => exact finish (ret _) (fun _ h => by cases h)
  | app _ _ _ _ l r => exact finish (ret _) (serial r l)
  | pack _ _ h | intro _ _ _ h => exact finish (ret _) h
  | split _ _ _ _ _ _ l r => exact finish (ret _) (split l r)
  | elim _ _ _ _ _ _ l r =>
    apply finish (ret _)
    intro m hit
    obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hit
    intro i
    change both _ _ i = true → both _ _ i = true
    simp only [both,Bool.or_eq_true]
    exact fun h => h.imp (l n mem i) id
  | nil => exact finish (fun _ h => h) (fun _ h => by cases h)
  | skip _ _ h => exact h
  | keep _ _ _ l r =>
    apply finish _ (serial r l)
    intro i
    change both _ _ i = true → both _ _ i = true
    simp only [both,Bool.or_eq_true]
    exact fun h => h.imp (last l i) (last r i)
  | empty => intro x h; cases h
  | cons _ _ _ x y =>
    intro p h
    rcases List.mem_cons.mp h with a|a
    · subst p; exact x
    · exact y p a

open ResultSub (supp)

def gate (g test : Guard) : Guard × Guard :=
  (fun path => !test path && g path, fun path => test path && g path)

theorem old (g : Guard) (n : ReadSub.Need) :
    gate g (ContextRelease.touches n.use) =
    (InlineRelease.beforeNext g n, InlineRelease.inNext g n) := rfl

theorem one (m : Row) (t : InlineRelease.Link.Test) (g sc sink) :
    (InlineRelease.Link.one m).carry t g = (gate g (t m)).1 ∧
    (InlineRelease.Link.one m).put t g sc sink =
      sink (InlineRelease.emit sc (gate g (t m)).2) := ⟨rfl,rfl⟩

def obs (u k : Uses) := keeps (fixed (supp u) (supp k))

-- Only guards excluding the result may be redistributed.
def Unified (u : Uses) (p : Plan) :=
  ∀ m ∈ p.all, ∃ k n c z : Uses,
    let mid := plus k n
    let total := plus mid c
    u = plus total z ∧ supp k = p.result.ask true ∧
    supp mid = both (p.result.ask true) m ∧ supp total = p.result.use ∧
    ∀ g : Guard, (∀ path, g path = true → keeps p.result path = false) →
      gate g (keeps (fixed p.result.use m)) = gate g (obs total mid)

theorem combine {p : Plan} {u} (b : Bounds p) (track : Mask u p.result.use) :
    Unified u p := by
  intro m h
  obtain ⟨total,z,e,hz⟩ := UseSplit.ofMask track
  have sub : Subset (both (p.result.ask true) m) (supp total) := by
    rw [hz]
    intro i hit
    exact (Bool.or_eq_true_iff.mp hit).elim (last b i) (b m h i)
  obtain ⟨mid,c,f,hc⟩ := UseSplit.ofSubset sub
  have sub' : Subset (p.result.ask true) (supp mid) := by
    rw [hc]
    intro i a; simp [both,a]
  obtain ⟨k,n,j,hk⟩ := UseSplit.ofSubset sub'
  subst total; subst mid
  refine ⟨k,n,c,z,e,hk,hc,hz,?_⟩
  intro g safe
  unfold obs
  rw [hz,hc]
  have same (path : ReadSub.Route) (a : g path = true) :
      keeps (fixed p.result.use m) path =
      keeps (fixed p.result.use (both (p.result.ask true) m)) path := by
    have no := List.any_eq_false.mp (safe path a)
    apply Bool.eq_iff_iff.mpr
    unfold keeps ReadSub.query
    rw [List.any_eq_true,List.any_eq_true]
    constructor <;> rintro ⟨⟨i,v⟩,mem,hit⟩ <;> refine ⟨_,mem,?_⟩ <;>
      have miss := no _ mem <;> cases v <;> simp [fixed,both] at miss hit ⊢ <;> grind
  apply Prod.ext <;> funext path <;> cases e : g path <;> simp [gate,e,same]

theorem unify (p : ReadSub.Need) (m : Row) (g : Guard)
    (bounded : Subset m p.use) (safe : ∀ path, g path = true → keeps p path = false) :
    gate g (ContextRelease.touches m) = gate g (keeps (fixed p.use m)) := by
  have same (path : ReadSub.Route) (a : g path = true) :
      ContextRelease.touches m path = keeps (fixed p.use m) path := by
    have no := List.any_eq_false.mp (safe path a)
    apply Bool.eq_iff_iff.mpr
    unfold keeps ReadSub.query ContextRelease.touches
    rw [List.any_eq_true,List.any_eq_true]
    constructor <;> rintro ⟨⟨i,v⟩,mem,hit⟩ <;> refine ⟨_,mem,?_⟩ <;>
      have sub := bounded i <;> have miss := no _ mem <;> cases v <;> simp [fixed] at miss hit ⊢ <;> grind
  apply Prod.ext <;> funext path <;> cases e : g path <;> simp [gate,e,same]

-- Even the empty intermediate mask cannot justify dropping the guard premise.
theorem noBoundFree :
    let g : Guard := fun _ => true
    let p := ReadSub.need (.var 0)
    (gate g (ContextRelease.touches ReadSub.zero)).1 [(0,true)] ≠
    (gate g (keeps (fixed p.use ReadSub.zero))).1 [(0,true)] := by
  intro g p e; cases e
#print axioms unify
#print axioms noBoundFree

theorem argBound {d g ms ts es u} (p : PaidArgs d g ms ts es u) : Bounds (args es) := by
  induction p using PaidArgs.rec (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True) with
  | nil => exact finish (fun _ h => h) (fun _ h => by cases h)
  | skip _ _ h => exact h
  | keep _ x _ _ r =>
    have l := bound x
    apply finish _ (serial r l)
    intro i
    change both _ _ i = true → both _ _ i = true
    simp only [both,Bool.or_eq_true]
    exact fun h => h.imp (last l i) (last r i)
  | _ => trivial

theorem paid {d g t z u} (p : Paid d g t z u) : Unified u (term z) := by
  apply combine (bound p)
  rw [RecursiveRelease.project,ReadSub.usage]
  exact p.tracks

theorem arguments {d g ms ts es u} (p : PaidArgs d g ms ts es u) : Unified u (args es) := by
  apply combine (argBound p)
  rw [RecursiveRelease.projectArgs,ReadSub.usesArgs]
  exact p.tracks

-- Each branch is checked against its own bill, even when not selected.
def CasesOK (ps : Bills) (bs : Methods) :=
  ∀ (j : Nat) (x : Plan), (arms bs).branches[j]? = some x →
    ∃ b : List YutaUsage.Grant × Uses, ps[j]? = some b ∧ Unified b.2 x

theorem casesOK {d g n k cs bs ps} (p : PaidArms d g n k cs bs ps) : CasesOK ps bs := by
  induction p using PaidArms.rec (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True) with
  | empty => intro j x h; cases j <;> cases h
  | cons _ t _ _ ih =>
    intro j x h
    cases j with
    | zero => cases h; exact ⟨_,rfl,paid t⟩
    | succ j => exact ih j x h
  | _ => trivial

mutual

def Subterms : Tree → Prop
  | .var _ | .imm => True
  | .fn _ _ _ _ t => (∃ u, Unified u (term t)) ∧ Subterms t
  | .pair _ _ xs | .node _ _ _ xs => (∃ u, Unified u (args xs)) ∧ SubArgs xs
  | .call f xs => ((∃ u, Unified u (term f)) ∧ Subterms f) ∧ (∃ u, Unified u (args xs)) ∧ SubArgs xs
  | .split _ _ x t => ((∃ u, Unified u (term x)) ∧ Subterms x) ∧ (∃ u, Unified u (term t)) ∧ Subterms t
  | .dispatch _ x bs => ((∃ u, Unified u (term x)) ∧ Subterms x) ∧ (∃ ps, CasesOK ps bs) ∧ SubArms bs

def SubArgs : Trees → Prop
  | .nil => True
  | .cons x xs => ((∃ u, Unified u (term x)) ∧ Subterms x) ∧ (∃ u, Unified u (args xs)) ∧ SubArgs xs

def SubArms : Methods → Prop
  | .nil => True
  | .cons _ _ x xs => ((∃ u, Unified u (term x)) ∧ Subterms x) ∧ SubArms xs
end

theorem every {d g t z u} (p : Paid d g t z u) : Unified u (term z) ∧ Subterms z := by
  refine ⟨paid p,?_⟩
  induction p using Paid.rec
    (motive_2 := fun _ _ _ es _ _ => SubArgs es)
    (motive_3 := fun _ _ _ _ bs _ _ => SubArms bs) with
  | var | imm | nil | empty => trivial
  | lam x _ _ ih => exact ⟨⟨_,paid x⟩,ih⟩
  | pack _ x ih | intro _ _ x ih => exact ⟨⟨_,arguments x⟩,ih⟩
  | app _ _ x xs l r | keep _ x xs l r => exact ⟨⟨⟨_,paid x⟩,l⟩,⟨_,arguments xs⟩,r⟩
  | split _ _ x t _ _ l r => exact ⟨⟨⟨_,paid x⟩,l⟩,⟨_,paid t⟩,r⟩
  | elim _ _ _ x bs _ l r => exact ⟨⟨⟨_,paid x⟩,l⟩,⟨_,casesOK bs⟩,r⟩
  | skip _ _ h => exact h
  | cons _ x _ l r => exact ⟨⟨⟨_,paid x⟩,l⟩,r⟩

#print axioms every
#print axioms old
#print axioms one
#print axioms casesOK
end Audit
