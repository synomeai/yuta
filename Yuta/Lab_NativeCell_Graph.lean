import Yuta.Ownership_IssuedRun

namespace AutoRegion.Joint.Closure.Native
open Research.Ownership (Addr Rights Trace Valid put free alloc noneHeld empty initial traceValid
  write ticket writeValid transfer allocValid alloc_iff)
open Yuta.Term Yuta.Admission
abbrev Memory := Research.Ownership.Heap

/-- Real addresses, in slot order. The payload of a native ticket is its
slot index. Distinct fields may name the same slot. -/
def Resident (xs : List Addr) (m : Memory) (a : Rights) :=
  ∀ i p, xs[i]? = some p → (m p).value = some i ∧ a p = some (m p).gen

/-- Snapshot of the observed slots. Indices below n are live. During
shrink, indices from n to top have been retired. Outside addresses stay
empty because idxOf returns the length on a miss. -/
noncomputable def cells (xs : List Addr) (n top : Nat) : Memory := fun p =>
  let i := xs.idxOf p
  if i < n then ⟨0,some i⟩ else ⟨if i < top then 1 else 0,none⟩

noncomputable def tickets (xs : List Addr) (n : Nat) : Rights := fun p =>
  if xs.idxOf p < n then some 0 else none

/-- The very same slot is acquired going up and disposed going down. -/
theorem boundary {xs : List Addr} (nd : xs.Nodup) (i : Nat) (lt : i < xs.length) :
    alloc (cells xs i 0) (tickets xs i) xs[i] i =
      some (cells xs (i+1) 0,tickets xs (i+1)) ∧
    tickets xs (i+1) xs[i] = some 0 ∧
    free (cells xs (i+1) xs.length) xs[i] = cells xs i xs.length ∧
    put (tickets xs (i+1)) xs[i] none = tickets xs i := by
  have hit := nd.idxOf_getElem i lt
  have away (p : Addr) (ne : p ≠ xs[i]) : xs.idxOf p < i+1 ↔ xs.idxOf p < i := by
    have diff : xs.idxOf p ≠ i := by
      intro e
      have eq := List.getElem_idxOf (xs := xs) (x := p) (by omega)
      exact ne (by simpa [e] using eq.symm)
    omega
  simp [alloc,free,cells,tickets,hit]
  repeat' apply And.intro
  all_goals
    funext p
    by_cases e : p = xs[i]
    · subst p; simp_all [put,cells,tickets]
    · simp_all [put,cells,tickets,away p e]

/-- Validity at both endpoints follows from traceValid and initial. -/
structure Lifetime (xs : List Addr) (m : Memory) (a : Rights) : Prop where
  issued : Trace empty noneHeld m a
  stored : ∀ i p, xs[i]? = some p → (m p).value = some i
  dispose : ∃ z b, Trace m a z b ∧ ∀ p ∈ xs, z p = ⟨1,none⟩

/-- A retired cell has no ticket, even in the presence of a frame. -/
private theorem retiredAt {m : Memory} {a f : Rights} {p : Addr}
    (ok : Valid m a f) (dead : m p = ⟨1,none⟩) :
    m p = ⟨1,none⟩ ∧ a p = none :=
  ⟨dead,ok.absent (by simp [Research.Ownership.active,dead])⟩

theorem Lifetime.release {xs m a} (life : Lifetime xs m a) :
    ∃ z b, Trace m a z b ∧ ∀ p ∈ xs, z p = ⟨1,none⟩ ∧ b p = none := by
  obtain ⟨z,b,run,dead⟩ := life.dispose
  have ok := (traceValid (appendTrace life.issued run) initial).1
  exact ⟨z,b,run,fun p hp => retiredAt ok (dead p hp)⟩

/-- With no outside frame, every stored slot carries its current ticket. -/
theorem Lifetime.resident {xs m a} (life : Lifetime xs m a) : Resident xs m a := by
  intro i p hit
  have value := life.stored i p hit
  exact ⟨value, ((traceValid life.issued initial).1.comm.remaining (p := p) rfl).trans
    (by simp [Research.Ownership.active,value])⟩

/-- One induction over an interval covers both directions. -/
theorem interval {xs : List Addr} (nd : xs.Nodup) {lo hi : Nat}
    (le : lo ≤ hi) (bound : hi ≤ xs.length) :
    Trace (cells xs lo 0) (tickets xs lo) (cells xs hi 0) (tickets xs hi) ∧
    Trace (cells xs hi xs.length) (tickets xs hi) (cells xs lo xs.length) (tickets xs lo) := by
  induction le with
  | refl => exact ⟨.done,.done⟩
  | @step i _ ih =>
    obtain ⟨up,down⟩ := ih (by omega)
    obtain ⟨issue,tk,h,a⟩ := boundary nd i bound
    exact ⟨appendTrace up (.more (.issue issue) .done),
      .more (.dispose tk) (by rw [h,a]; exact down)⟩

/-- Before a tag change the producer owns the existing shell. Writing
the index and handing its ticket to the array yields the same view as
a fresh logical slot. No physical allocation or generation bump is needed. -/
theorem retag {h s : Memory} {a b : Rights} {p i : Nat}
    (ok : Valid h a noneHeld) (step : alloc h a p i = some (s,b)) (old : Nat) :
    let before := write s p old
    Valid before a (ticket p (h p).gen) ∧ write before p i = s ∧
      (before p).gen = (s p).gen ∧ Valid s b noneHeld := by
  obtain ⟨valid,tk,val,away⟩ := allocValid ok step
  have vacant := (alloc_iff.mp step).1
  have back : put b p none = a := by
    funext q
    by_cases e : q = p
    · subst q; simpa [put] using (ok.absent (p := p) (by simp [Research.Ownership.active,vacant])).symm
    · simpa [put,e] using (away q e).2
  have moved := transfer (writeValid valid tk old) tk
  rw [back] at moved
  refine ⟨moved,?_,by simp [write,put],valid⟩
  funext q; by_cases e : q = p <;> simp [write,put,e,← val]

/-- Every cut through the measured peak gives a valid returned prefix,
including the cases where the entire array or no cells are discarded. -/
structure History (xs : List Addr) (n : Nat) : Prop where
  distinct : xs.Nodup
  bound : n ≤ xs.length

namespace History
variable {xs : List Addr} {n : Nat} (h : History xs n)
include h

theorem grow : Trace empty noneHeld (cells xs xs.length xs.length) (tickets xs xs.length) := by
  have peak : cells xs xs.length 0 = cells xs xs.length xs.length := by
    funext p; simp [cells]; split <;> simp_all
  rw [← peak]
  exact (interval h.distinct (Nat.zero_le _) (Nat.le_refl _)).1

theorem trim : Trace (cells xs xs.length xs.length) (tickets xs xs.length)
    (cells xs n xs.length) (tickets xs n) :=
  (interval h.distinct h.bound (Nat.le_refl _)).2

theorem kept : Lifetime (xs.take n) (cells xs n xs.length) (tickets xs n) := by
  have finish := (interval h.distinct (Nat.zero_le _) h.bound).2
  refine ⟨appendTrace h.grow h.trim,?_,_,_,finish,?_⟩
  · intro i p hit
    rw [List.getElem?_take] at hit
    split at hit <;> try contradiction
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    simp_all [cells,h.distinct.idxOf_getElem]
  · intro p hp
    simp [cells,List.idxOf_lt_length_iff.mpr (List.mem_of_mem_take hp)]

theorem retired (i : Nat) (lt : i < xs.length) (ge : n ≤ i) :
    cells xs n xs.length xs[i] = ⟨1,none⟩ ∧ tickets xs n xs[i] = none :=
  retiredAt (traceValid (appendTrace h.grow h.trim) initial).1
    (by simp [cells,h.distinct.idxOf_getElem,lt,Nat.not_lt.mpr ge])

end History

/-- The slot index stored as the payload forces distinct addresses.
Conversely, shrinking to the full length constructs a lifetime. -/
theorem lifetime_iff (xs : List Addr) : (∃ m a, Lifetime xs m a) ↔ xs.Nodup := by
  constructor
  · rintro ⟨m,a,life⟩
    refine List.nodup_iff_eq_of_getElem_eq.mpr ?_
    intro i j hi hj e
    have left := life.stored i _ (List.getElem?_eq_getElem hi)
    rw [e] at left
    exact Option.some.inj (left.symm.trans (life.stored j _ (List.getElem?_eq_getElem hj)))
  · exact fun nd => ⟨_,_,by simpa using (History.mk nd (Nat.le_refl xs.length)).kept⟩

/-- Fields may alias a slot, but two different slots cannot share its
address. Both ownership witnesses follow from these snapshot conditions. -/
def Corresponds (h : Heap) (xs : List Addr) : Prop :=
  ClosedHeap h ∧ xs.Nodup ∧ xs.length = h.size

/-- The logical indices form a contiguous range. The native addresses
need only be distinct. Closure gives the index bound for each field. -/
theorem Corresponds.tickets {h : Heap} {xs : List Addr} (ok : Corresponds h xs) :
    ∃ m a s u, Lifetime xs m a ∧ Trace empty noneHeld s u ∧ Valid s u noneHeld ∧
    ∀ i, i < h.size →
      (∃ k, u i = some k) ∧
      (∃ p, xs[i]? = some p ∧ (m p).value = some i ∧ a p = some (m p).gen) ∧
      ∀ box, h[i]? = some box → ∀ j, some j ∈ box.children →
        ∃ q, xs[j]? = some q ∧ (m q).value = some j ∧ a q = some (m q).gen := by
  obtain ⟨closed,nd,size⟩ := ok
  obtain ⟨m,a,life⟩ := (lifetime_iff xs).mpr nd
  obtain ⟨s,u,trace,_,own,_⟩ :=
    allocateRange (Nat.zero_le h.size) (by simp [BackedSize,empty]) initial
  have atSlot (i : Nat) (lt : i < h.size) :
      ∃ q, xs[i]? = some q ∧ (m q).value = some i ∧ a q = some (m q).gen := by
    have e := List.getElem?_eq_getElem (l := xs) (i := i) (by omega)
    exact ⟨_,e,life.resident i _ e⟩
  refine ⟨m,a,s,u,life,trace,(traceValid trace initial).1,?_⟩
  intro i lt
  refine ⟨own i ⟨Nat.zero_le _,lt⟩,atSlot i lt,?_⟩
  intro box hit j edge
  exact atSlot j (closed hit _ edge)

/-- Repeated references are allowed. Repeated addresses for distinct
slots would assign two different payload handles to the same live cell. -/
theorem bridge_iff {D : Fams} {t : Expr} (T : Table D) (p : IssuedRun.Runnable D t)
    (xs : List Addr) :
    Corresponds (IssuedRun.execute T.ready p).2 xs ↔
      xs.Nodup ∧ xs.length = (IssuedRun.execute T.ready p).2.size := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,closed,_⟩ := IssuedRun.physical T p
  exact and_iff_right closed

#print axioms Corresponds.tickets
#print axioms bridge_iff

variable {D : Fams} {t : Expr} (T : Table D) (p : IssuedRun.Runnable D t)

def raw := (Worker.direct [] p.val.emit #[] (IssuedRun.live T.ready p)).val

/-- Each observed position admits an exclusive producer before insertion.
This also covers boxes subsequently removed by shrink. -/
theorem handoff {xs : List Addr} (nd : xs.Nodup) (i : Nat) (lt : i < xs.length) (old : Nat) :
    let s := cells xs (i+1) 0
    Valid (write s xs[i] old) (tickets xs i) (ticket xs[i] 0) ∧
      write (write s xs[i] old) xs[i] i = s := by
  have ok := (traceValid (interval nd (Nat.zero_le i) (Nat.le_of_lt lt)).1 initial).1
  obtain ⟨before,same,_⟩ := retag ok (boundary nd i lt).1 old
  exact ⟨by simpa [cells,nd.idxOf_getElem] using before,same⟩

/-- The addresses are in insertion order. The checker supplies the peak
size from the same worker call whose result is consumed by the observer. -/
theorem observed {xs : List Addr} (nd : xs.Nodup) (count : xs.length = (raw T p).2.size) :
    let h := (IssuedRun.execute T.ready p).2
    History xs h.size ∧ Corresponds h (xs.take h.size) := by
  have le : (IssuedRun.execute T.ready p).2.size ≤ xs.length := by
    rw [count]
    unfold IssuedRun.execute Closure.run executeIn raw
    exact Array.size_shrink ▸ Nat.min_le_right _ _
  exact ⟨⟨nd,le⟩,(bridge_iff T p _).mpr ⟨nd.take,by simp [Nat.min_eq_left le]⟩⟩

#print axioms handoff
#print axioms observed
end AutoRegion.Joint.Closure.Native
