import research.Memory.Acceptance
namespace Yuta.Memory.Complete
open Model
def Stops (s : State) := ∃ n h v, run n s = .done h v
inductive Next : State → State → Prop where
  | act (f : Frame) : Next (step (.active f)) (.active f)

theorem finite {s} (stop : Stops s) : Acc Next s := by
  obtain ⟨n,h,v,eq⟩ := stop
  induction n generalizing s with
  | zero => change s = _ at eq; subst s; exact .intro _ (by intros _ e; cases e)
  | succ n ih =>
    constructor
    intro t e
    cases e
    exact ih eq

theorem less {f} (a : Acc Next (.active f)) : Acc Next (step (.active f)) := a.inv (.act f)

abbrev Ready := {s // Acc Next s}
local instance : WellFoundedRelation Ready where
  rel x y := Next x.val y.val
  wf := by
    constructor
    rintro ⟨s,a⟩
    induction a with
    | intro s w ih =>
      constructor
      rintro ⟨t,b⟩ e
      exact ih t e

def collect (s : State) (a : Acc Next s) : List Heap :=
  match s with
  | .active f => f.heap :: collect (step (.active f)) (less a)
  | .done h _ => [h]
  | .failed _ => [[]]
termination_by (⟨s,a⟩ : Ready)
decreasing_by exact Next.act _

theorem mem_collect (s : State) (a : Acc Next s) (h : Heap) :
    h ∈ collect s a ↔ ∃ n, heapOf (run n s) = h := by
  induction a with
  | intro s _ ih =>
    cases s with
    | active f =>
      rw [collect,List.mem_cons,ih _ (.act f)]
      constructor
      · rintro (rfl|⟨n,e⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨n+1,e⟩
      · rintro ⟨n,e⟩
        cases n with
        | zero => exact .inl e.symm
        | succ n => exact .inr ⟨n,e⟩
    | done k v =>
      simp [collect,runDone,heapOf,eq_comm]
    | failed e =>
      have q (n : Nat) : run n (.failed e) = .failed e := by
        induction n with
        | zero => rfl
        | succ _ ih => exact ih
      simp [collect,q,heapOf,eq_comm]

def ids (tr : List Heap) : List Nat :=
  List.range (tr.foldr (fun h n => max h.length n) 0)

def live (h : Heap) (i : Nat) := (cell h i).isSome = true
def size (h : Heap) (i : Nat) := ((cell h i).map (·.fields.length)).getD 0
def width (tr : List Heap) (i : Nat) := tr.foldr (fun h n => max (size h i) n) 0
def seen (tr : List Heap) (i : Nat) := ∃ h ∈ tr, live h i
def unique (h : Heap) (pos : Nat → Nat) :=
  ∀ a b, live h a → live h b → pos a = pos b → a = b
def merge (i j k : Nat) := if k = j then i else k
theorem unique_merge {h i j} (dis : ¬ (live h i ∧ live h j)) : unique h (merge i j) := by
  intro a b ha hb e
  unfold merge at e
  split at e <;> split at e <;> subst_vars <;> first | rfl | exact (dis ⟨ha,hb⟩).elim | exact (dis ⟨hb,ha⟩).elim

theorem included {tr i} (e : seen tr i) : i ∈ ids tr := by
  obtain ⟨h,m,l⟩ := e
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp l
  apply List.mem_range.mpr
  apply Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (getCell hb)).choose
  clear l hb
  induction tr with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

def candidates (tr : List Heap) : List (Nat × Nat) :=
  let keys := ids tr
  keys.flatMap fun i =>
    let cap := width tr i
    ((keys.filter fun j => decide (i < j) &&
      tr.any (fun h => (cell h i).isSome) && tr.any (fun h => (cell h j).isSome) &&
      tr.all (fun h => decide (size h j ≤ cap) &&
        !((cell h i).isSome && (cell h j).isSome))).map (i,·))

theorem criterion (tr : List Heap) (i j : Nat) :
    (i,j) ∈ candidates tr ↔ i < j ∧ seen tr i ∧ seen tr j ∧
      ∀ h ∈ tr, size h j ≤ width tr i ∧ ¬ (live h i ∧ live h j) := by
  simp only [candidates,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,
    Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff]
  simp only [and_assoc,ne_eq,Bool.and_eq_true]
  unfold seen live
  constructor
  · rintro ⟨a,_,b,_,lt,l,r,q,rfl,rfl⟩
    exact ⟨lt,l,r,q⟩
  · rintro ⟨lt,l,r,q⟩
    exact ⟨i,included l,j,included r,lt,l,r,q,rfl,rfl⟩

def atStep (p : Program) (n : Nat) := heapOf (run n (init p))
def Feasible (p : Program) (i j : Nat) :=
  i < j ∧ (∃ n, live (atStep p n) i) ∧ (∃ n, live (atStep p n) j) ∧
  ∃ pos : Nat → Nat, pos i = pos j ∧ ∀ n, unique (atStep p n) pos ∧
    ∃ m, size (atStep p n) j ≤ size (atStep p m) i

theorem width_iff (tr : List Heap) (i k : Nat) :
    k ≤ width tr i ↔ k = 0 ∨ ∃ h ∈ tr, k ≤ size h i := by
  induction tr with
  | nil => simp [width]
  | cons h t ih =>
    change k ≤ max (size h i) (width t i) ↔ _
    rw [show (k ≤ max (size h i) (width t i)) ↔ k ≤ size h i ∨ k ≤ width t i by omega,ih]
    simp [or_left_comm]

def trace (p : Program) (ok : Stops (init p)) := collect _ (finite ok)
def analyze (p : Program) (ok : Stops (init p)) := candidates (trace p ok)

theorem complete (p : Program) (ok : Stops (init p)) (i j : Nat) :
    (i,j) ∈ analyze p ok ↔ Feasible p i j := by
  have all (n) : atStep p n ∈ trace p ok := (mem_collect _ _ _).mpr ⟨n,rfl⟩
  have fromTrace {h} (m : h ∈ trace p ok) : ∃ n, atStep p n = h := (mem_collect _ _ _).mp m
  have obs (a) : seen (trace p ok) a ↔ ∃ n, live (atStep p n) a := by
    constructor
    · rintro ⟨h,m,l⟩
      obtain ⟨n,rfl⟩ := fromTrace m
      exact ⟨n,l⟩
    · rintro ⟨n,l⟩
      exact ⟨_,all n,l⟩
  rw [analyze,criterion,obs,obs]
  constructor
  · rintro ⟨lt,l,r,q⟩
    refine ⟨lt,l,r,merge i j,by simp [merge,Nat.ne_of_lt lt],fun n => ?_⟩
    obtain ⟨sz,d⟩ := q _ (all n)
    refine ⟨unique_merge d,?_⟩
    rcases (width_iff _ _ _).mp sz with z|⟨h,m,b⟩
    · exact ⟨0,by rw [z]; exact Nat.zero_le _⟩
    obtain ⟨k,rfl⟩ := fromTrace m
    exact ⟨k,b⟩
  · rintro ⟨lt,l,r,pos,e,q⟩
    refine ⟨lt,l,r,fun h m => ?_⟩
    obtain ⟨n,rfl⟩ := fromTrace m
    obtain ⟨u,k,b⟩ := q n
    exact ⟨(width_iff _ _ _).mpr (.inr ⟨_,all k,b⟩),fun x => Nat.ne_of_lt lt (u i j x.1 x.2 e)⟩

def slot (h : Heap) (i j s : Nat) : Option (Nat × Box) :=
  if s = i then
    ((cell h i).map (i,·)).or ((cell h j).map (j,·))
  else if s = j then none else (cell h s).map (s,·)
def decode (i j k : Nat) (bins : Nat → Option (Nat × Box)) :=
  (bins (merge i j k)).bind fun (id,b) => if id = k then some b else none

theorem read_slot {h i j} (d : ¬ (live h i ∧ live h j)) (k : Nat) :
    decode i j k (slot h i j) = cell h k := by
  by_cases kj : k = j
  · subst k
    cases a : cell h i <;> cases b : cell h j <;>
      simp_all [live,decode,merge,slot,Option.or]
    intro e
    subst j
    simp_all
  by_cases ki : k = i
  · subst k
    cases a : cell h i <;> cases b : cell h j <;>
      simp [decode,merge,slot,Option.or,a,b,Ne.symm kj]
  cases a : cell h k <;> simp [decode,merge,slot,kj,ki,a]

def restore (i j len : Nat) (bins : Nat → Option (Nat × Box)) : Heap :=
  List.ofFn fun k : Fin len => decode i j k.val bins

/-- Snapshot recovery does not need a typing, ordering, capacity or termination premise. -/
theorem recover {h i j} (d : ¬ (live h i ∧ live h j)) :
    restore i j h.length (slot h i j) = h := by
  apply List.ext_getElem
  · simp [restore]
  intro k _ _
  simp [restore,read_slot d,cell]

/-- For distinct IDs, a collision actually destroys the second cell. -/
theorem recover_iff {h : Heap} {i j : Nat} (ne : i ≠ j) :
    restore i j h.length (slot h i j) = h ↔ ¬ (live h i ∧ live h j) := by
  refine ⟨?_, recover⟩
  rintro eq ⟨x,y⟩
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp x
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp y
  have lt := (List.getElem?_eq_some_iff.mp (getCell hb)).choose
  have bad := congrArg (fun xs : Heap => xs[j]?) eq
  change (restore i j h.length (slot h i j))[j]? = h[j]? at bad
  rw [getCell hb] at bad
  simp [restore,lt,decode,merge,slot,ha,Option.or,ne] at bad

theorem lossless {p ok i j} (hit : (i,j) ∈ analyze p ok) (n : Nat) :
    let h := atStep p n
    restore i j h.length (slot h i j) = h := by
  obtain ⟨_,_,_,q⟩ := (criterion _ _ _).mp hit
  exact recover (q (atStep p n) ((mem_collect _ _ _).mpr ⟨n,rfl⟩)).2

/-- Characterization using actual reconstruction, independent of placement witnesses. -/
theorem exact_layout (p : Program) (ok : Stops (init p)) (i j : Nat) :
    (i,j) ∈ analyze p ok ↔ i < j ∧ seen (trace p ok) i ∧ seen (trace p ok) j ∧
      ∀ h ∈ trace p ok, size h j ≤ width (trace p ok) i ∧
        restore i j h.length (slot h i j) = h := by
  rw [analyze,criterion]
  constructor
  · rintro ⟨lt,a,b,q⟩
    exact ⟨lt,a,b,fun h m => ⟨(q h m).1,recover (q h m).2⟩⟩
  · rintro ⟨lt,a,b,q⟩
    exact ⟨lt,a,b,fun h m => ⟨(q h m).1,(recover_iff (Nat.ne_of_lt lt)).mp (q h m).2⟩⟩

open Yuta.Term Yuta.Admission
open Surface (Kernel)
def Certified (sig : _root_.Yuta.Typing.Sig) (t : Expr) (p : Program) :=
  Guarantees sig t p ∧ ∃ ok : Stops (init p), ∀ i j,
    ((i,j) ∈ analyze p ok ↔ Feasible p i j) ∧
    ((i,j) ∈ analyze p ok → ∀ n, let h := atStep p n
      restore i j h.length (slot h i j) = h)
theorem certify {sig t p} (g : Guarantees sig t p) : Certified sig t p := by
  obtain ⟨n,h,v,_,_,e,_⟩ := g.2.2.1
  exact ⟨g,⟨n,h,v,e⟩,fun i j => ⟨complete _ _ i j,fun hit => lossless hit⟩⟩
def ResultFor (d : Kernel) (t : Expr) :=
  AllResults d.fams.sig ((scope d.module.items).at_ t)
    (Certified d.fams.sig ((scope d.module.items).at_ t))

theorem program {d : Kernel} {t A : Expr} (check : d.accepts t A = true)
    (whole : Whole d.module.items) : ResultFor d (d.entry t) :=
  (Surface.Kernel.memory check whole).map fun _ g => certify g

#print axioms exact_layout
#print axioms recover_iff
#print axioms complete
#print axioms lossless
#print axioms program

end Yuta.Memory.Complete
