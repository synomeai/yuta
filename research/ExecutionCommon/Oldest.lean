import OwnedOrder
import Boundary
import Std.Data.TreeMap

/-! The oldest dependency of a value. Immutable and insensitive to borrowing. -/
namespace Arena.Oldest
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live
variable {c d : Config} {s t : Store} {i j k n : Nat} {xs ys : Stack} {f g : Nat → Nat}

-- n is a sentinel for "no pointer" and caps the answer.
def minimum (f : Nat → Nat) (xs : Stack) (n : Nat) : Nat :=
  xs.foldr (fun x acc => match x.val with
    | .ptr i => min (f i) acc
    | _ => acc) n

theorem lower : k ≤ minimum f xs n ↔ k ≤ n ∧ ∀ i, Value.ptr i ∈ vals xs → k ≤ f i := by
  induction xs with
  | nil => simp [minimum,vals]
  | cons x xs ih =>
    simp only [minimum,List.foldr_cons] at *
    cases eq : x.val <;> simp [eq,ih,vals,Nat.le_min,or_imp,forall_and] <;> grind

theorem same (eq : ∀ i, Value.ptr i ∈ vals xs → f i = g i) :
    minimum f xs n = minimum g xs n := by
  apply Nat.le_antisymm <;> rw [lower] <;>
    exact ⟨(lower.mp (Nat.le_refl _)).1,fun i m => by
      first | rw [← eq i m]; exact (lower.mp (Nat.le_refl _)).2 i m
            | rw [eq i m]; exact (lower.mp (Nat.le_refl _)).2 i m⟩

-- Only the reachable portion has to satisfy the local constructor equation.
def Law (c : Config) (f : Nat → Nat) :=
  ∀ i kind fs, Visible c i → c.history[i]? = some (kind,fs) → f i = minimum f fs i

theorem exact (law : Law c f) (valid : Arena.Valid c) :
    k ≤ minimum f c.stack n ↔ k ≤ n ∧ ∀ i, Visible c i → k ≤ i := by
  rw [lower]
  apply and_congr_right
  intro _
  constructor
  · intro roots
    have propagate : ∀ i, Visible c i → k ≤ f i := by
      intro i path
      obtain ⟨a,xs,ops⟩ := c
      change Flow.ReadsAt a xs i at path
      induction path with
      | root m => exact roots _ m
      | field p hit mem ih =>
        rw [law _ _ _ p hit] at ih
        exact (lower.mp (ih law valid roots)).2 _ mem
    intro i read
    have lt := Live.below valid.1 valid.2 read
    obtain ⟨⟨_,_⟩,hit⟩ : ∃ x, c.history[i]? = some x :=
      ⟨_,List.getElem?_eq_getElem lt⟩
    have keep := propagate i read
    rw [law _ _ _ read hit] at keep
    exact (lower.mp keep).1
  · intro keep
    suffices ∀ i, Visible c i → k ≤ f i from fun i m => this i (.root m)
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro read
      have lt := Live.below valid.1 valid.2 read
      obtain ⟨⟨_,_⟩,hit⟩ : ∃ x, c.history[i]? = some x :=
        ⟨_,List.getElem?_eq_getElem lt⟩
      rw [law _ _ _ read hit,lower]
      exact ⟨keep i read,fun j m => ih j (valid.1 _ _ _ hit _ m) (.field read hit m)⟩


-- The remaining jobs are identified by the SAME PaidArgs/Stock split as
-- evaluation. Already produced results and the caller are the other roots.
open Schedule in
theorem pending {D : Fams} {b : Book} {σ : UK3.Sub} {r : Rho} {g : Ctx}
    {js done todo : List Job} {outputs caller : Stack}
    (order : js.Perm (done ++ todo)) (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (trees js).reads)
    (stack : c.stack = Lifetime.inputs (trees todo).reads (burn (trees done).reads r)
      ++ (outputs ++ caller))
    (law : Law c f) (valid : Arena.Valid c) (bound : k ≤ c.history.length) :
    k ≤ minimum f c.stack c.history.length ↔
      (∀ j i, Lifetime.Via c.history b σ (burn (trees done).reads r)
        (trees todo).reads j i → k ≤ i) ∧
      (∀ i, Flow.ReadsAt c.history outputs i → k ≤ i) ∧
      (∀ i, Flow.ReadsAt c.history caller i → k ≤ i) := by
  rw [Oldest.exact law valid,and_iff_right bound]
  exact Fused.Owned.pendingRoots (fun i => k ≤ i) order all st stack

theorem releaseIff (ok : Live.Sound c s) (law : Law c f) (valid : Arena.Valid c)
    (bound : k ≤ s.next) :
    Live.Sound c ((List.range k).foldl Live.release s) ↔ k ≤ minimum f c.stack s.next := by
  rw [Uniqueness.region _ ok,Oldest.exact law valid,and_iff_right bound]
  simp only [List.mem_range]
  exact ⟨fun no i read => Nat.le_of_not_gt (fun lt => no i lt read),
    fun keep i lt read => Nat.not_lt_of_ge (keep i read) lt⟩

-- The cache is updated only at allocation and region return.
abbrev Table := Std.TreeMap Nat Nat
def age (m : Table) (i : Nat) := m[i]?.getD i

def extend (m : Table) (n : Nat) (s : Store) :=
  if s.next = n then m else
    match s.rows with
    | (_,_,fields)::_ => m.insert n (minimum (age m) fields n)
    | [] => m

variable {m : Table} {bs : Blocks}

theorem preserved (law : Law c f) (eq : ∀ i, Visible c i → f i = g i) : Law c g := by
  intro i k fs read hit
  rw [← eq i read,law i k fs read hit]
  exact same fun j mem => eq j (.field read hit mem)

theorem before (r : Rule bs c d) (ok : Sound c s)
    (read : Visible d i) (lt : i < s.next) : Visible c i :=
  Classical.byContradiction fun no => Uniqueness.lifetime ok
    ((exactGuard ok).size ▸ lt) no (.cons r .nil) read

theorem oldAge (change : t = s ∨ ∃ x, t = push s x) (lt : i < s.next) :
    age (extend m s.next t) i = age m i := by
  rcases change with rfl|⟨x,rfl⟩
  · simp [extend]
  · simp [extend,Pop.push,age,Std.TreeMap.getElem?_insert,Nat.ne_of_gt lt]


theorem stepLaw (r : Rule bs c d) (law : Law c (age m)) (ok : Sound c s)
    (change : t = s ∨ ∃ x, t = Pop.push s x) (post : Sound d t) (good : Arena.Valid d) :
    Law d (age (extend m s.next t)) := by
  intro i kind fs read hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [← (exactGuard post).size] at lt
  have fields : minimum (age m) fs i = minimum (age (extend m s.next t)) fs i := by
    apply same
    intro j mem
    have earlier := good.1 _ _ _ hit _ mem
    apply Eq.symm
    apply oldAge change
    have gap : t.next ≤ s.next + 1 := by
      rcases change with rfl|⟨_,rfl⟩ <;> simp [Pop.push]
    omega
  rw [← fields]
  by_cases early : i < s.next
  · rw [oldAge change early]
    have pre : c.history <+: d.history := by
      cases r <;> first | exact List.prefix_refl _ | exact ⟨_,rfl⟩
    obtain ⟨z,e⟩ := pre
    rw [(exactGuard ok).size] at early
    rw [← e,List.getElem?_append_left early] at hit
    exact law _ _ _ (before r ok read (by rwa [(exactGuard ok).size])) hit
  · rcases change with rfl|⟨x,rfl⟩
    · contradiction
    change i < s.next + 1 at lt
    have eq : i = s.next := by omega
    subst i
    obtain ⟨z,get,eq,_⟩ := (exactGuard post).lookup _ read
    cases Option.some.inj (eq.symm.trans hit)
    simp [Pop.push,Pop.get] at get
    subst x
    simp [extend,Pop.push,age]

-- Release the newly expired interval only. No examination of the fields
-- of a released row or search for borrowers.
def retire (ids : List Nat) (s : Store) (m : Table) :=
  (ids.foldl Live.release s,ids.foldl Std.TreeMap.erase m)

theorem retired {ids : List Nat} (ord : Sorted s.next s.rows) :
    Has (Oldest.retire ids s m).1 i ↔ i ∉ ids ∧ Has s i := by
  induction ids generalizing s with
  | nil => simp [retire]
  | cons j js ih =>
    change Has (Oldest.retire js (Live.release s j) m).1 i ↔ _
    rw [ih (Live.removeSorted ord j),Live.hasAfter ord]
    simp [and_assoc,and_left_comm]

theorem retained {ids : List Nat} (keep : i ∉ ids) :
    age (Oldest.retire ids s m).2 i = age m i := by
  change age (ids.foldl Std.TreeMap.erase m) i = _
  induction ids generalizing m with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at keep
    rw [List.foldl_cons,ih keep.2]
    simp [age,Std.TreeMap.getElem?_erase,Ne.symm keep.1]


-- Newly dead newest rows are a contiguous prefix of this sparse list.
def newest (k : Nat) : List (Nat × Row) → List Nat
  | [] => []
  | (i,_)::rs => if i < k then [] else i :: newest k rs

theorem young {rows : List (Nat × Row)} (mem : i ∈ newest k rows) : k ≤ i := by
  induction rows with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨j,y⟩ := x
    rw [newest] at mem
    split at mem
    · contradiction
    · rcases List.mem_cons.mp mem with rfl|m
      · omega
      · exact ih m

theorem newestMem {rows : List (Nat × Row)} {x : Row} (ord : Sorted n rows)
    (hit : Pop.get rows i = some x) (hi : k ≤ i) : i ∈ newest k rows := by
  induction ord with
  | nil => contradiction
  | @cons j n y ys lt rest ih =>
    simp only [Pop.get] at hit
    split at hit
    · subst j; simp [newest,Nat.not_lt.mpr hi]
    · have low := rest.bound hit
      simp [newest,show ¬j < k by omega,ih hit]

def discard (s : Store) (old lo hi : Nat) :=
  newest hi s.rows ++ List.range' old (lo - old)

theorem range {old lo : Nat} :
    i ∈ List.range' old (lo - old) ↔ old ≤ i ∧ i < lo := by
  simp only [List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,lt,eq⟩; omega
  · intro h; exact ⟨i-old,by omega,by omega⟩

-- The previous lower boundary is just a cursor. Its history is not
-- needed to decide when an individual loan ends.
def Above (s : Store) (old : Nat) := ∀ i, Has s i → old ≤ i

theorem pushed {old : Nat} (prior : Above s old) (le : old ≤ s.next)
    (change : t = s ∨ ∃ x, t = Pop.push s x) : Above t old := by
  rcases change with rfl|⟨x,rfl⟩
  · exact prior
  · rintro i ⟨y,hit⟩
    simp only [Pop.push,Pop.insertAt,Pop.get] at hit
    split at hit
    · omega
    · exact prior i ⟨_,hit⟩

theorem close {old : Nat} (ok : Sound c s) (valid : Arena.Valid c)
    (own : OwnedStore s) (law : Law c (age m)) (prior : Above s old) :
    let lo := minimum (age m) c.stack s.next
    let hi := Boundary.endOf c.stack
    let ids := discard s old lo hi
    let result := Oldest.retire ids s m
    Sound c result.1 ∧ OwnedStore result.1 ∧ Law c (age result.2) ∧
      (∀ i, Visible c i → age m i = age result.2 i) ∧
      Above result.1 lo ∧ lo ≤ result.1.next ∧
      ∀ i, Has result.1 i ↔ Has s i ∧ lo ≤ i ∧ i < hi := by
  intro lo hi ids result
  have ord := (exactGuard ok).sorted
  have limits := (Oldest.exact law valid).mp (Nat.le_refl lo)
  have high := (Boundary.exactPrefix valid.1).mp (Nat.le_refl hi)
  have dead : ∀ i ∈ ids, ¬Visible c i := by
    intro i mem seen
    rcases List.mem_append.mp mem with upper|below
    · exact Nat.not_lt_of_ge (young upper) (high i seen)
    · exact Nat.not_lt_of_ge (limits.2 i seen) (range.mp below).2
  have safe : Sound c result.1 := (Uniqueness.region ids ok).mpr dead
  have sameAge : ∀ i, Visible c i → age m i = age result.2 i :=
    fun i v => (retained (s := s) (m := m) (ids := ids) (fun mem => dead i mem v)).symm
  have keep (i) : Has result.1 i ↔ Has s i ∧ lo ≤ i ∧ i < hi := by
    rw [show result = Oldest.retire ids s m from rfl,retired ord]
    simp only [ids,discard,List.mem_append,range]
    constructor
    · rintro ⟨no,mem⟩
      have start := prior i mem
      refine ⟨mem,by omega,?_⟩
      obtain ⟨_,hit⟩ := mem
      exact Nat.lt_of_not_ge fun e => no (.inl (newestMem ord hit e))
    · rintro ⟨mem,l,h⟩
      exact ⟨fun z => z.elim (fun e => Nat.not_lt_of_ge (young e) h) (fun e => by omega),mem⟩
  refine ⟨safe,returnRegion own (fun i mem => ((keep i).mp mem).1),
    preserved law sameAge,sameAge,fun i mem => ((keep i).mp mem).2.1,?_,keep⟩
  rw [(exactGuard safe).size,← (exactGuard ok).size]
  exact limits.1


-- The boundary can only advance, even when all current results are immediate.
theorem monotone {old : Nat} (ok : Sound c s) (valid : Arena.Valid c)
    (law : Law c f) (prior : Above s old) (le : old ≤ s.next) :
    old ≤ minimum f c.stack s.next := by
  rw [Oldest.exact law valid]
  refine ⟨le,fun i read => ?_⟩
  obtain ⟨_,get,_⟩ := (exactGuard ok).lookup i read
  exact prior i ⟨_,get⟩

theorem reuse (x : Slot) :
    minimum f (⟨linear,x.val⟩::x::xs) n = minimum f (x::xs) n := by
  cases h : x.val <;> simp [minimum,h]

#print axioms pending
#print axioms releaseIff
#print axioms stepLaw
#print axioms close
end Arena.Oldest
