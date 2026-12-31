import Routing

/-! Exclusive *storage* for a region implemented by a list of distinct
physical addresses. A Ref is a copyable position, never a raw pointer. -/
namespace Indexed
open Research.Ownership LinearMemory
abbrev Layout := List Addr

structure Owns (h : Heap) (a f : Rights) (xs : Layout) : Prop where
  valid : Valid h a f
  unique : xs.Nodup
  exactSlots : ∀ p, p ∈ xs ↔ a p ≠ none

variable {h h' : Heap} {a a' f : Rights} {xs : Layout} {p v : Nat}

theorem beginRegion (frame : Valid h noneHeld f) : Owns h noneHeld f [] :=
  ⟨frame,by simp,by simp [noneHeld]⟩

theorem Owns.slot (s : Owns h a f xs) (mem : p ∈ xs) :
    ∃ g, a p = some g ∧ f p = none ∧ (h p).gen = g ∧ ∃ x, (h p).value = some x := by
  have nz := (s.exactSlots p).mp mem
  cases e : a p with
  | none => contradiction
  | some g => exact ⟨g,rfl,(Join.exclusive s.valid e).1,current s.valid e⟩

theorem grow (s : Owns h a f xs) (ok : alloc h a p v = some (h',a')) :
    Owns h' a' f (p::xs) ∧ (h' p).value = some v ∧
    ∀ q ∈ xs, h' q = h q := by
  obtain ⟨valid,issued,val,rest⟩ := allocValid s.valid ok
  have fresh : p ∉ xs := by
    intro mem
    obtain ⟨_,_,_,_,x,hx⟩ := s.slot mem
    simp [alloc,hx] at ok
  refine ⟨⟨valid,List.nodup_cons.mpr ⟨fresh,s.unique⟩,?_⟩,val,?_⟩
  · intro q
    by_cases e : q = p
    · subst q; simp [issued]
    · simp [e,(rest q e).2,s.exactSlots q]
  · intro q mem
    exact (rest q (by intro e; subst q; contradiction)).1

theorem injectiveSlots (unique : xs.Nodup) (i j : Fin xs.length)
    (eq : xs.get i = xs.get j) : i = j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change x = xs.get j at eq
        exact False.elim (fresh (eq.symm ▸ xs.get_mem j))
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change xs.get i = x at eq
        exact False.elim (fresh (eq ▸ xs.get_mem i))
      | succ j => exact congrArg Fin.succ (ih tail i j eq)

def peek (h : Heap) (xs : Layout) (i : Fin xs.length) := (h (xs.get i)).value

theorem readable (s : Owns h a f xs) (i : Fin xs.length) :
    ∃ x, peek h xs i = some x := by
  obtain ⟨_,_,_,_,live⟩ := s.slot (xs.get_mem i)
  exact live

theorem update (s : Owns h a f xs) (i : Fin xs.length) (x : Nat) :
    let t := write h (xs.get i) x
    Owns t a f xs ∧ (∀ j, peek t xs j = if j = i then some x else peek h xs j) ∧
    ∀ q k, f q = some k → t q = h q := by
  obtain ⟨g,ticket,_⟩ := s.slot (xs.get_mem i)
  refine ⟨⟨writeValid s.valid ticket x,s.unique,s.exactSlots⟩,?_,?_⟩
  · intro j
    by_cases e : j = i
    · subst j; simp [peek,write,put]
    · have ne : xs.get j ≠ xs.get i := fun eq => e (injectiveSlots s.unique j i eq)
      simp only [peek,write,put,ite_eq_right e,ite_eq_right ne]
  · exact (preserves (Step.store (h := h) (v := x) ticket) s.valid).2.1

-- The ticket is obtained from the layout, not a postulate per store.
theorem lowerStore {D S k ty body u}
    (checked : Yuta.Admission.Admit D S true (.lam k Yuta.Term.lin ty body) u)
    (s : Owns h a f xs) (i : Fin xs.length) (x : Nat) :
    ∃ demand, Yuta.Admission.Admit D (S.bind ⟨Yuta.Term.lin,S.at_ ty⟩) true body demand ∧
      Yuta.Metatheory.tail demand = u ∧ emit (demand 0) true (.replace x) = .store x ∧
      Owns (write h (xs.get i) x) a f xs ∧
      ∀ j, peek (write h (xs.get i) x) xs j = if j = i then some x else peek h xs j := by
  obtain ⟨g,ticket,_⟩ := s.slot (xs.get_mem i)
  obtain ⟨d,b,t,op,_⟩ := lambdaStore checked s.valid ticket x
  exact ⟨d,b,t,op,(update s i x).1,(update s i x).2.1⟩

def close (h : Heap) : Layout → Heap
  | [] => h
  | p::ps => close (free h p) ps

theorem dispose (s : Owns h a f xs) :
    Trace h a (close h xs) noneHeld ∧
    ∀ q, (close h xs) q = if q ∈ xs then ⟨(h q).gen + 1,none⟩ else h q := by
  induction xs generalizing h a with
  | nil =>
    have zero : a = noneHeld := by
      funext p
      simpa [noneHeld] using (s.exactSlots p).symm
    subst a
    exact ⟨.done,by simp [close]⟩
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp s.unique
    obtain ⟨g,ticket,_⟩ := s.slot (List.mem_cons_self ..)
    have rest : Owns (free h p) (put a p none) f ps := by
      refine ⟨release s.valid ticket,tail,?_⟩
      intro q
      by_cases e : q = p
      · subst q; simp [fresh,put]
      · simpa [put,e] using s.exactSlots q
    obtain ⟨trace,effect⟩ := ih rest
    refine ⟨.more (.dispose ticket) trace,?_⟩
    intro q
    rw [close,effect]
    by_cases e : q = p
    · subst q; simp [fresh,free,put]
    · simp [free,put,e]

theorem finished (s : Owns h a f xs) :
    Valid (close h xs) noneHeld f ∧ ∀ q k, f q = some k → close h xs q = h q := by
  have inv := traceValid (dispose s).1 s.valid
  exact ⟨inv.1,inv.2.1⟩

#print axioms grow
#print axioms lowerStore
#print axioms dispose
#print axioms finished
end Indexed

namespace Indexed
open Research.Ownership

-- Allocation sites are supplied by the allocator. Programs cannot see
-- addresses. The read continuation may depend on the value just observed.
inductive Plan : Nat → Type where
  | done (result : Nat) : Plan n
  | push (x : Nat) (next : Plan (n+1)) : Plan n
  | set (i : Fin n) (x : Nat) (next : Plan n) : Plan n
  | get (i : Fin n) (next : Nat → Plan n) : Plan n

def model : {n : Nat} → Plan n → (Fin n → Nat) → Nat
  | _, .done y, _ => y
  | _, .push x next, vals => model next (Fin.cases x vals)
  | _, .set i x next, vals => model next (fun j => if j = i then x else vals j)
  | _, .get i next, vals => model (next (vals i)) vals

-- No rights appear in the operational semantics; they are reconstructed.
inductive Executes : (xs : Layout) → Heap → Plan xs.length → Heap → Nat → Prop where
  | done : Executes xs h (.done y) (close h xs) y
  | push : (h p).value = none →
      Executes (p::xs) (write h p x) next last y →
      Executes xs h (.push x next) last y
  | set : Executes xs (write h (xs.get i) x) next last y →
      Executes xs h (.set i x next) last y
  | get : peek h xs i = some x → Executes xs h (next x) last y →
      Executes xs h (.get i next) last y

theorem simulation {xs : Layout} {h last a f y} {prog : Plan xs.length}
    (exec : Executes xs h prog last y) (s : Owns h a f xs)
    (vals : Fin xs.length → Nat) (rep : ∀ i, peek h xs i = some (vals i)) :
    Trace h a last noneHeld ∧ y = model prog vals := by
  induction exec generalizing a with
  | done => exact ⟨(dispose s).1,rfl⟩
  | @push h p xs x next last y vacant _ ih =>
    have ok : alloc h a p x = some (write h p x,put a p (some (h p).gen)) := by
      simp [alloc,vacant,write]
    obtain ⟨own,new,old⟩ := grow s ok
    have extended : ∀ i : Fin (p::xs).length,
        peek (write h p x) (p::xs) i = some (Fin.cases x vals i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact new
      | succ j =>
        change (write h p x (xs.get j)).value = some (vals j)
        rw [old _ (xs.get_mem j)]
        exact rep j
    obtain ⟨trace,answer⟩ := ih own _ extended
    exact ⟨.more (.issue ok) trace,answer⟩
  | @set xs h i x next last y _ ih =>
    obtain ⟨own,effect,_⟩ := update s i x
    obtain ⟨g,hg,_⟩ := s.slot (xs.get_mem i)
    obtain ⟨trace,answer⟩ := ih own (fun j => if j = i then x else vals j)
      (by intro j; rw [effect,rep]; split <;> rfl)
    exact ⟨.more (.store hg) trace,answer⟩
  | get read _ ih =>
    rw [rep] at read
    cases Option.some.inj read
    exact ih s vals rep

theorem whole {h last f y} {prog : Plan 0}
    (exec : Executes [] h prog last y) (frame : Valid h noneHeld f) :
    Valid last noneHeld f ∧ (∀ p g, f p = some g → last p = h p) ∧
    y = model prog Fin.elim0 := by
  obtain ⟨trace,result⟩ := simulation exec (beginRegion frame) Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨valid,same,_⟩ := traceValid trace frame
  exact ⟨valid,same,result⟩
#print axioms whole
end Indexed

namespace Indexed
open Research.Ownership
-- Idealized unbounded addresses. A finite initial heap has a free suffix.
def Bounded (h : Heap) := ∃ bound, ∀ p, bound ≤ p → (h p).value = none

theorem writeBound {h} (b : Bounded h) (q x : Nat) : Bounded (write h q x) := by
  obtain ⟨n,empty⟩ := b
  refine ⟨max n (q+1),fun p le => ?_⟩
  have ne : p ≠ q := Nat.ne_of_gt (Nat.le_trans (Nat.le_max_right n (q+1)) le)
  simp [write,put,ne,empty p (Nat.le_trans (Nat.le_max_left n (q+1)) le)]

theorem progress {n} (prog : Plan n) (xs : Layout) (e : n = xs.length)
    (h a f) (s : Owns h a f xs) (finite : Bounded h) :
    ∃ last y, Executes xs h (e ▸ prog) last y := by
  induction prog generalizing xs h a with
  | done =>
    subst_vars
    exact ⟨_,_,.done⟩
  | push x next ih =>
    subst_vars
    obtain ⟨p,empty⟩ := finite
    have vacant := empty p (Nat.le_refl _)
    have ok : alloc h a p x = some (write h p x,put a p (some (h p).gen)) := by
      simp [alloc,vacant,write]
    obtain ⟨last,y,run⟩ := ih (p::xs) rfl _ _ (grow s ok).1 (writeBound ⟨p,empty⟩ p x)
    exact ⟨last,y,.push vacant run⟩
  | set i x next ih =>
    subst_vars
    obtain ⟨last,y,run⟩ := ih xs rfl _ _ (update s i x).1 (writeBound finite _ _)
    exact ⟨last,y,.set run⟩
  | get i next ih =>
    subst_vars
    obtain ⟨x,read⟩ := readable s i
    obtain ⟨last,y,run⟩ := ih x xs rfl h a s finite
    exact ⟨last,y,.get read run⟩

theorem realize (prog : Plan 0) {h f} (frame : Valid h noneHeld f) (finite : Bounded h) :
    ∃ last, Executes [] h prog last (model prog Fin.elim0) ∧ Valid last noneHeld f ∧
      ∀ p g, f p = some g → last p = h p := by
  obtain ⟨last,y,run⟩ := progress prog [] rfl h noneHeld f (beginRegion frame) finite
  obtain ⟨valid,same,rfl⟩ := whole run frame
  exact ⟨last,run,valid,same⟩
#print axioms realize
end Indexed
