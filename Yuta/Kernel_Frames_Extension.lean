import Yuta.Kernel_Recovery_Authority

/-! Resources that several parts own at once. Families of extensions that
commute, including in when they fail, are the same as partial commutative
monoids; `Local` is the frame property of a step, and `deterministicExtension`
says when elementary rules extend to a local deterministic operation.
From K97/Frame.lean, K11/H/Authority.lean and K11/H/Principles.lean (tag
archive/before-proof-cleanup). -/
namespace Frames.Heap

abbrev Heap (I S : Type) := I → Option S
variable {I S : Type}

def Apart (a b : Heap I S) := ∀ i, a i = none ∨ b i = none
def union (a b : Heap I S) : Heap I S := fun i => (a i).or (b i)
def Join (a b c : Heap I S) := Apart a b ∧ c = union a b

theorem unit (a : Heap I S) : Join (fun _ => none) a a :=
  ⟨fun _ => .inl rfl,rfl⟩

theorem comm {a b c : Heap I S} (h : Join a b c) : Join b a c := by
  refine ⟨fun i => (h.1 i).symm,?_⟩
  rw [h.2]
  funext i
  rcases h.1 i with u|u <;> simp [union,u]

theorem regroup {a b c d e : Heap I S} (h : Join a b d) (g : Join d c e) :
    Join b c (union b c) ∧ Join a (union b c) e := by
  obtain ⟨ab,rfl⟩ := h
  obtain ⟨dc,rfl⟩ := g
  refine ⟨⟨?_,rfl⟩,?_,?_⟩
  · intro i
    specialize dc i
    cases x : a i <;> simp [union,x] at dc <;> first | exact dc | exact .inr dc
  · intro i
    specialize dc i
    specialize ab i
    cases x : a i <;> simp [union,x] at ab dc ⊢
    exact ⟨ab,dc⟩
  · funext i; cases x : a i <;> simp [union,x]

variable [DecidableEq I]

def writeAt (h : Heap I S) (i : I) (x : S) : Heap I S :=
  fun j => if j = i then some x else h j

omit [DecidableEq I] in
theorem exclusive {a b : Heap I S} {i : I} {x y : S}
    (u : a i = some x) (v : b i = some y) : ¬ Apart a b := by
  intro h
  simpa [u,v] using h i

open Recovery.Authority Recovery.Boundary

-- General frame rule for local transformations of an existing authority.

def localUpdate (h : Heap I S) (i : I) (f : S → Option S) : Option (Heap I S) := do
  let x ← h i
  let y ← f x
  return writeAt h i y

theorem updated {h u : Heap I S} {i : I} {f : S → Option S} :
    localUpdate h i f = some u ↔ ∃ x, h i = some x ∧ ∃ y, f x = some y ∧ writeAt h i y = u := by
  simp [localUpdate,Option.bind_eq_some_iff]

theorem frame {h g u : Heap I S} {i : I} {f : S → Option S}
    (ok : localUpdate h i f = some u) (sep : Apart h g) :
    localUpdate (union h g) i f = some (union u g) ∧ Apart u g := by
  obtain ⟨x,a,y,b,rfl⟩ := updated.mp ok
  refine ⟨updated.mpr ⟨x,by simp [union,a],y,b,?_⟩,?_⟩
  · funext j
    by_cases e : j = i <;> simp [writeAt,union,e]
  · intro j
    by_cases e : j = i
    · subst j; exact .inr ((sep i).resolve_left (by simp [a]))
    · simpa [writeAt,e] using sep j

-- Changing generation or kind of right cannot make overlapping allocations disjoint.
def Has (h : Heap I Cell) (i : I) (t : Ticket) (a : Action) :=
  ∃ s, h i = some s ∧ May s t a

omit [DecidableEq I] in
theorem conflict {h g : Heap I Cell} {i : I} {t u : Ticket} {a b : Action}
    (l : Has h i t a) (r : Has g i u b) : ¬ Apart h g := by
  obtain ⟨_,x,_⟩ := l
  obtain ⟨_,y,_⟩ := r
  exact exclusive x y

theorem frameTrace {h g : Heap I Cell} {i : I} {s : Cell}
    (atKey : h i = some s) (sep : Apart h g) (rs : List Request) :
    let u := writeAt h i (exec s rs)
    localUpdate (union h g) i (fun x => some (exec x rs)) = some (union u g) ∧ Apart u g :=
  frame (updated.mpr ⟨_,atKey,_,rfl,rfl⟩) sep

end Frames.Heap

namespace Frames
variable {R L : Type}

-- Plugging a passive resource into a state is a partial transition.
-- The two orders must agree even about *failure*.
structure Extension (R : Type) where
  empty : R
  add : R → R → Option R
  seed : ∀ r, add r empty = some r
  swap : ∀ f g x, (add f x).bind (add g) = (add g x).bind (add f)

namespace Extension
variable (e : Extension R)

theorem comm (a b : R) : e.add a b = e.add b a := by
  simpa [e.seed] using e.swap b a e.empty

theorem assoc (a b c : R) :
    (e.add a b).bind (fun x => e.add x c) = (e.add b c).bind (e.add a) := by
  rw [show (fun x => e.add x c) = e.add c from funext (fun x => e.comm x c),
    e.swap,e.comm c b]

end Extension

-- For a fixed operation with a right unit, swapping frames is precisely
-- the pair of partial commutative monoid laws, including failure.
theorem swap_iff {empty : R} {add : R → R → Option R} (seed : ∀ x, add x empty = some x) :
    (∀ f g x, (add f x).bind (add g) = (add g x).bind (add f)) ↔
    (∀ a b, add a b = add b a) ∧
      ∀ a b c, (add a b).bind (fun x => add x c) = (add b c).bind (add a) := by
  constructor
  · intro swap
    let e : Extension R := ⟨empty,add,seed,swap⟩
    exact ⟨e.comm,e.assoc⟩
  · rintro ⟨comm,assoc⟩ f g x
    have h := assoc g x f
    rw [comm x f,comm g x] at h
    rw [← h,comm x g,show (fun y => add y f) = add f from funext (fun y => comm y f)]

-- External extension names need not be states. A commuting family
-- reaching every state from the empty state fixes the addition uniquely.
structure Basis (R L : Type) where
  empty : R
  plug : L → R → Option R
  cover : ∀ x, ∃ a, plug a empty = some x
  swap : ∀ a b x, (plug a x).bind (plug b) = (plug b x).bind (plug a)

namespace Basis
variable (b : Basis R L)

def Commutes (f : R → Option R) :=
  ∀ a x, (b.plug a x).bind f = (f x).bind (b.plug a)

/-- Two operations commuting with every plug agree wherever the basis reaches,
provided they agree on empty. This includes failure at the empty state. -/
theorem determined {f g : R → Option R}
    (l : b.Commutes f) (r : b.Commutes g) (same : f b.empty = g b.empty) (x : R) :
    f x = g x := by
  obtain ⟨a,h⟩ := b.cover x
  have eq : (b.plug a b.empty).bind f = (b.plug a b.empty).bind g := by
    rw [l a b.empty,r a b.empty,same]
  simpa only [h,Option.bind_some] using eq

theorem unique {a c : L} (same : b.plug a b.empty = b.plug c b.empty) :
    b.plug a = b.plug c :=
  funext (b.determined (fun d => b.swap d a) (fun d => b.swap d c) same)

noncomputable def extensions : Extension R where
  empty := b.empty
  add x := b.plug (b.cover x).choose
  seed x := (b.cover x).choose_spec
  swap _ _ _ := b.swap _ _ _

theorem forced {a : L} {x : R} (h : b.plug a b.empty = some x) :
    b.plug a = b.extensions.add x :=
  b.unique (h.trans (b.cover x).choose_spec.symm)

-- Every operation commuting strictly with all extensions is determined
-- by its action on empty. A read requiring ownership cannot be such an operation.
theorem strict (f : R → Option R) (law : b.Commutes f)
    (h : f b.empty = none) (x : R) : f x = none :=
  b.determined (g := fun _ => none) law
    (fun a y => by cases b.plug a y <;> rfl) h x
end Basis

-- A label may include both command and public reply.
abbrev Step (R L : Type) := R → L → R → Prop
def Local (e : Extension R) (p : Step R L) :=
  ∀ ⦃x a y f z⦄, p x a y → e.add f x = some z →
    ∃ w, e.add f y = some w ∧ p z a w

-- Maximal possible change of state preserving compatibility with every frame.
def Safe (e : Extension R) (x y : R) :=
  ∀ ⦃f z⦄, e.add f x = some z → ∃ w, e.add f y = some w

theorem necessary {e : Extension R} {p : Step R L} (h : Local e p)
    {x a y} (ok : p x a y) : Safe e x y := by
  intro f z j
  obtain ⟨w,r,_⟩ := h ok j
  exact ⟨w,r⟩

-- Lift a pair of successive extensions into one frame, and back.
theorem regroup (e : Extension R) (g f x v : R) :
    (∃ z, e.add f x = some z ∧ e.add g z = some v) ↔
    (∃ k, e.add g f = some k ∧ e.add k x = some v) := by
  simpa only [Option.bind_eq_some_iff,eq_iff_iff] using
    (congrArg (fun q => q = some v) (e.assoc g f x).symm)

-- Smallest local relation containing a given set of elementary rules.
def lift (e : Extension R) (p : Step R L) : Step R L := fun z a w =>
  ∃ x y f, p x a y ∧ e.add f x = some z ∧ e.add f y = some w

theorem contains (e : Extension R) (p : Step R L) {x a y} (h : p x a y) :
    lift e p x a y := by
  exact ⟨x,y,e.empty,h,by rw [e.comm,e.seed],by rw [e.comm,e.seed]⟩

theorem least {e : Extension R} {p q : Step R L}
    (h : Local e q) (inc : ∀ ⦃x a y⦄, p x a y → q x a y)
    {z a w} (ok : lift e p z a w) : q z a w := by
  obtain ⟨x,y,f,b,j,k⟩ := ok
  obtain ⟨w',k',v⟩ := h (inc b) j
  rw [k] at k'
  cases k'
  exact v

theorem liftLocal {e : Extension R} {p : Step R L}
    (safe : ∀ ⦃x a y⦄, p x a y → Safe e x y) : Local e (lift e p) := by
  intro z a w g v ok l
  obtain ⟨x,y,f,b,j,k⟩ := ok
  obtain ⟨u,d,i⟩ := (regroup e g f x v).mp ⟨z,j,l⟩
  obtain ⟨r,m⟩ := safe b i
  obtain ⟨w',k',l'⟩ := (regroup e g f y r).mpr ⟨u,d,m⟩
  rw [k] at k'
  cases k'
  exact ⟨r,l',x,y,u,b,i,m⟩

/-- Locality separates availability of the result under each frame from
closure under applying the same frame on both sides of a step. -/
theorem local_iff {e : Extension R} {p : Step R L} :
    Local e p ↔ (∀ ⦃x a y⦄, p x a y → Safe e x y) ∧
      ∀ ⦃x a y⦄, lift e p x a y → p x a y := by
  refine ⟨fun h => ⟨fun _ _ _ b => necessary h b,fun _ _ _ b => least h (fun _ _ _ => id) b⟩,?_⟩
  rintro ⟨safe,closed⟩ x a y f z b j
  obtain ⟨w,k⟩ := safe b j
  exact ⟨w,k,closed ⟨x,y,f,b,j,k⟩⟩

theorem greatest (e : Extension R) : Local e (fun x (_ : L) y => Safe e x y) := by
  refine local_iff.mpr ⟨fun _ _ _ h => h,?_⟩
  intro _ _ _ h
  exact necessary (liftLocal (fun _ _ _ s => s)) h

-- Reply-labelled transitions on disjoint parts commute, with the same
-- local replies. Their two global event sequences need not be equal.
theorem square {e : Extension R} {p : Step R L} (h : Local e p)
    {x a y u b v z} (l : p x a y) (r : p u b v) (j : e.add u x = some z) :
    ∃ i k w, p z a i ∧ p i b w ∧ p z b k ∧ p k a w ∧ e.add v y = some w := by
  obtain ⟨i,ji,li⟩ := h l j
  rw [e.comm] at j ji
  obtain ⟨k,jk,rk⟩ := h r j
  obtain ⟨w,jw,rw'⟩ := h r ji
  rw [e.comm] at jk jw
  exact ⟨i,k,w,li,rw',rk,(local_iff.mp h).2 ⟨x,y,v,l,jk,jw⟩,jw⟩

def Determinate (p : Step R L) := ∀ ⦃x a y z⦄, p x a y → p x a z → y = z

theorem deterministicExtension (e : Extension R) (p : Step R L) :
    (∃ q, Local e q ∧ Determinate q ∧ ∀ ⦃x a y⦄, p x a y → q x a y) ↔
    (∀ ⦃x a y⦄, p x a y → Safe e x y) ∧ Determinate (lift e p) := by
  constructor
  · rintro ⟨q,h,d,i⟩
    exact ⟨fun _ _ _ b => necessary h (i b),fun _ _ _ _ b c => d (least h i b) (least h i c)⟩
  · rintro ⟨s,d⟩
    exact ⟨_,liftLocal s,d,fun _ _ _ b => contains e p b⟩

section Heap
open Frames.Heap
variable {I S : Type}

noncomputable def merge (a b : Heap I S) : Option (Heap I S) := by
  classical
  exact if Apart a b then some (union a b) else none

theorem merged {a b c : Heap I S} : merge a b = some c ↔ Join a b c := by
  classical
  by_cases h : Apart a b <;> simp [merge,Join,h,eq_comm]

noncomputable def heaps (I S : Type) : Extension (Heap I S) := by
  have seed : ∀ x : Heap I S, merge x (fun _ => none) = some x :=
    fun x => merged.mpr (comm (Heap.unit x))
  refine ⟨_,merge,seed,(swap_iff seed).mpr ⟨?_,?_⟩⟩
  · intro a b
    apply Option.ext
    intro c
    simp only [merged]
    exact ⟨comm,comm⟩
  · intro a b c
    apply Option.ext
    intro z
    simp only [Option.bind_eq_some_iff,merged]
    constructor
    · rintro ⟨u,h,j⟩
      obtain ⟨k,m⟩ := Heap.regroup h j
      exact ⟨_,k,m⟩
    · rintro ⟨u,h,j⟩
      obtain ⟨k,m⟩ := Heap.regroup (comm h) (comm j)
      exact ⟨_,comm k,comm m⟩

theorem existing [DecidableEq I] (f : S → L → Option S) (i : I) :
    Local (heaps I S) (fun x a y =>
      localUpdate x i (fun s => f s a) = some y) := by
  intro x a y g z ok j
  obtain ⟨d,rfl⟩ := comm (merged.mp j)
  obtain ⟨b,k⟩ := Heap.frame ok d
  exact ⟨_,merged.mpr (comm ⟨k,rfl⟩),b⟩

variable [DecidableEq I]

def single (i : I) (x : S) : Heap I S := writeAt (fun _ => none) i x

theorem updateSingle {i : I} {f : S → Option S} {x y} (ok : f x = some y) :
    localUpdate (single i x) i f = some (single i y) := by
  refine updated.mpr ⟨x,by simp [single,writeAt],y,ok,?_⟩
  funext j
  by_cases e : j = i <;> simp [single,writeAt,e]

def rule (f : S → L → Option S) (i : I) : Step (Heap I S) L :=
  fun h a k => ∃ x y, h = single i x ∧ k = single i y ∧ f x a = some y

-- Recover the existing implementation *exactly* from one-cell rules,
-- even with an infinite key space. The frame can be arbitrary.
theorem reconstruct (f : S → L → Option S) (i : I) (h : Heap I S) (a : L) (k : Heap I S) :
    lift (heaps I S) (rule f i) h a k ↔
    localUpdate h i (fun s => f s a) = some k := by
  constructor
  · apply least (existing f i)
    rintro _ l _ ⟨x,y,rfl,rfl,b⟩
    exact updateSingle b
  · intro ok
    obtain ⟨s,x,t,y,rfl⟩ := updated.mp ok
    let g : Heap I S := fun j => if j = i then none else h j
    have split (v : S) : Join g (single i v) (writeAt h i v) := by
      constructor
      · intro j; by_cases e : j = i <;> simp [g,single,writeAt,e]
      · funext j; by_cases e : j = i <;> simp [union,g,single,writeAt,e]
    refine ⟨_,_,g,⟨s,t,rfl,rfl,y⟩,merged.mpr ?_,merged.mpr (split t)⟩
    have same : writeAt h i s = h := by
      funext j; by_cases e : j = i <;> simp [writeAt,e,x]
    exact same ▸ split s

end Heap
end Frames
