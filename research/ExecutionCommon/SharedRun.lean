import Weave

/-! One shared sparse input store. New rows occupy disjoint extensions.
A lane's pointer below base.next always denotes the same physical row. -/
namespace SharedHeap
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Schedule
open Arena.Live (Visible)
abbrev Local := Arena.Frame Store

def mount (base delta : Store) : Store := ⟨delta.next,delta.rows ++ base.rows⟩
def view (base : Store) (x : Local) : Local := {x with store := mount base x.store}
def fresh (base : Store) (s : Store) :=
  base.next ≤ s.next ∧ ∀ row ∈ s.rows, base.next ≤ row.1

def startAt (base : Store) (xs : Stack) (ops : List Op) : Local :=
  ⟨⟨base.next,[]⟩,xs,ops⟩

-- A persistent list shares its entire suffix. Keep just the new prefix.
def detach (base : Store) (s : Store) : Store :=
  ⟨s.next,s.rows.takeWhile (fun row => decide (base.next ≤ row.1))⟩

def step (base : Store) (bs : Blocks) (x : Local) : Option Local := do
  if x.code.isEmpty then none else
    let y ← CommonStep.Machine.step sparse bs (view base x)
    return {y with store := detach base y.store}

variable {base s : Store} {bs : Blocks} {x y : Local} {c d e : Config}
  {i n : Nat}

theorem detach_mount (ord : Sorted base.next base.rows) (h : fresh base s) :
    detach base (mount base s) = s := by
  rcases base with ⟨b,list⟩
  rcases s with ⟨k,rs⟩
  unfold detach mount
  simp only [Store.mk.injEq,true_and]
  obtain ⟨le,h⟩ := h
  induction rs with
  | nil =>
    cases ord with
    | nil => rfl
    | cons lt _ => simp [Nat.not_le.mpr lt]
  | cons r rs ih =>
    rw [List.cons_append,List.takeWhile_cons]
    simp [h r (.head _),ih le (fun t m => h t (.tail _ m))]

def Fits (base : Store) (c : Config) (x : Local) :=
  fresh base x.store ∧ x.stack = c.stack ∧ x.code = c.code ∧ Live.Sound c (mount base x.store)

theorem single (ord : Sorted base.next base.rows) (fit : Fits base c x) (r : Rule bs c d) :
    ∃ y, step base bs x = some y ∧ Fits base d y := by
  obtain ⟨fr,stk,ops,ok⟩ := fit
  obtain ⟨t,change,go,cov⟩ := Live.advance r ok
  have nz : c.code.isEmpty = false := by cases r <;> rfl
  have v : view base x = Pop.frame (mount base x.store) c := by simp [view,Pop.frame,stk,ops]
  obtain ⟨z,hz,eq⟩ : ∃ z, fresh base z ∧ t = mount base z := by
    rcases change with rfl|⟨row,rfl⟩
    · exact ⟨_,fr,rfl⟩
    · refine ⟨push x.store row,⟨Nat.le.step fr.1,?_⟩,rfl⟩
      intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact fr.1
      · exact fr.2 _ m
  subst t
  refine ⟨Pop.frame z d,?_,hz,rfl,rfl,cov⟩
  simp only [step,ops,nz,v,CommonStep.Machine.step_eq,go]
  simp [Pop.frame,detach_mount ord hz]

inductive Chain (bs : Blocks) : Config → Config → Nat → Prop where
  | done {c : Config} : c.code = [] → Chain bs c c 0
  | next {c d e : Config} {n : Nat} : Rule bs c d → Chain bs d e n → Chain bs c e (n+1)

theorem chain {sh} (p : Path sh bs c e) (stop : e.code = []) : ∃ n, Chain bs c e n := by
  induction p with
  | nil => exact ⟨0,.done stop⟩
  | cons r _ _ ih =>
    obtain ⟨_,k⟩ := ih stop
    exact ⟨_,.next r k⟩


def after (base : Store) (bs : Blocks) (x : Local) : Nat → Option Local
  | 0 => some x
  | n+1 => (after base bs x n).bind (step base bs)

theorem progress (ord : Sorted base.next base.rows) (fit : Fits base c x)
    (run : Chain bs c e n) :
    ∀ k ≤ n, ∃ d y, after base bs x k = some y ∧ Fits base d y ∧
      Trace bs c d ∧ Chain bs d e (n-k) ∧ (k = n → d = e) := by
  induction run generalizing x with
  | done stop =>
    intro k le
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨_,_,rfl,fit,.nil,.done stop,fun _ => rfl⟩
  | @next c d e n r rest ih =>
    rintro (_|k) le
    · exact ⟨_,_,rfl,fit,.nil,.next r rest,by simp⟩
    obtain ⟨y,go,safe⟩ := single ord fit r
    have shift (m : Nat) : after base bs x (m+1) = after base bs y m := by
      induction m with
      | zero => exact go
      | succ m h => rw [after,h,← after]
    obtain ⟨_,_,eq,h,path,chain',last⟩ := ih safe k (by omega)
    rw [shift,Nat.succ_sub_succ_eq_sub]
    exact ⟨_,_,eq,h,.cons r path,chain',fun a => last (Nat.succ.inj a)⟩

theorem release_mount (fr : fresh base s) (lt : i < base.next) :
    mount (Live.release base i) s = Live.release (mount base s) i := by
  unfold mount Live.release
  simp only [Store.mk.injEq,true_and]
  obtain ⟨le,h⟩ := fr
  rcases s with ⟨k,rs⟩
  change ∀ row ∈ rs, base.next ≤ row.1 at h
  change rs ++ _ = Live.remove i (rs ++ _)
  induction rs with
  | nil => rfl
  | cons row rs ih =>
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (h row (.head _)))
    simp [Live.remove,ne,ih le (fun t m => h t (.tail _ m))]

theorem unmap (fit : Fits base c x) (lt : i < base.next) :
    Fits (Live.release base i) c x ↔ ¬ Visible c i := by
  unfold Fits
  rw [release_mount fit.1 lt,Live.releaseIff fit.2.2.2]
  exact ⟨fun h => h.2.2.2,fun h => ⟨fit.1,fit.2.1,fit.2.2.1,h⟩⟩

variable {I : Type} [DecidableEq I] {len : I → Nat}

def turn (base : Store) (code : I → Blocks) (pool : I → Option Local) (j : I) :=
  Weave.setLane pool j ((pool j).bind (step base (code j)))

def drive (base : Store) (code : I → Blocks) (init : I → Local) (ids : List I) :=
  ids.foldl (turn base code) (fun j => some (init j))

def play (base : Store) (code : I → Blocks) (init : I → Local) (w : List (Weave.Event len)) :=
  drive base code init (w.map Sigma.fst)

theorem clock (code : I → Blocks) (init : I → Local) (w : List (Weave.Event len)) (j : I) :
    play base code init w j =
      after base (code j) (init j) (Weave.project j w).length := by
  suffices ∀ l : List (Weave.Event len), play base code init l.reverse j =
      after base (code j) (init j) (Weave.project j l).length by
    simpa [Weave.project,List.filterMap_reverse] using this w.reverse
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold play drive Weave.project at *
    simp [turn] at ih
    by_cases eq : a.1 = j <;>
      simp [List.foldl_append,turn,Weave.setLane,eq,ih,after]

structure Running (base : Store) (code : I → Blocks) (init : I → Local)
    (first last : I → Config) (len : I → Nat) : Prop where
  sorted : Sorted base.next base.rows
  fit : ∀ j, Fits base (first j) (init j)
  steps : ∀ j, Chain (code j) (first j) (last j) (len j)

variable {code : I → Blocks} {init : I → Local} {first last : I → Config}

theorem interleave (r : Running base code init first last len)
    {u v : List (Weave.Event len)} (ok : Weave.Linear (u ++ v)) :
    ∃ mid pool, play base code init u = (fun j => some (pool j)) ∧
      Running base code pool mid last (fun j => (Weave.project j v).length) ∧
      ∀ j, Trace (code j) (first j) (mid j) ∧ (Weave.project j v = [] → mid j = last j) := by
  have each (j : I) := by
    have eq := congrArg List.length (ok j)
    rw [show Weave.project j (u ++ v) = Weave.project j u ++ Weave.project j v from
      List.filterMap_append,List.length_append,List.length_range] at eq
    have p := progress r.sorted (r.fit j) (r.steps j) (Weave.project j u).length (by omega)
    rw [show len j - (Weave.project j u).length = (Weave.project j v).length by omega,
        ← clock] at p
    exact p
  obtain ⟨mid,h⟩ := Classical.axiomOfChoice each
  obtain ⟨pool,cert⟩ := Classical.axiomOfChoice h
  refine ⟨mid,pool,funext (fun j => (cert j).1),⟨r.sorted,fun j => (cert j).2.1,
    fun j => (cert j).2.2.2.1⟩,fun j => ⟨(cert j).2.2.1,fun done => (cert j).2.2.2.2 ?_⟩⟩
  have eq := ok j
  unfold Weave.project at eq done
  rw [List.filterMap_append,done,List.append_nil] at eq
  unfold Weave.project
  rw [eq,List.length_range]

theorem finish (r : Running base code init first last len) :
    ∃ pool : I → Local, (∀ w : List (Weave.Event len), Weave.Linear w →
      play base code init w = fun j => some (pool j)) ∧ ∀ j, Fits base (last j) (pool j) := by
  have each (j : I) : ∃ y, after base (code j) (init j) (len j) = some y ∧ Fits base (last j) y := by
    obtain ⟨_,y,h,fit,_,_,eq⟩ := progress r.sorted (r.fit j) (r.steps j) _ (Nat.le_refl _)
    exact ⟨y,h,eq rfl ▸ fit⟩
  obtain ⟨pool,ok⟩ := Classical.axiomOfChoice each
  refine ⟨pool,?_,fun j => (ok j).2⟩
  intro w linear
  funext j
  rw [clock,linear j,List.length_range]
  exact (ok j).1

-- A prefix can be resumed after a real deletion from the common store.
omit [DecidableEq I]
theorem detachIff (r : Running base code init first last len) (lt : i < base.next) :
    Running (Live.release base i) code init first last len ↔ ∀ j, ¬ Visible (first j) i :=
  ⟨fun q j => (unmap (r.fit j) lt).mp (q.fit j),
    fun no => ⟨Live.removeSorted r.sorted _,fun j => (unmap (r.fit j) lt).mpr (no j),r.steps⟩⟩

-- Retain the caller's residual rights as an additional component.
def Separated (bound : Nat) (share : Nat → Prop) (own : I → List Nat)
    (first : I → Config) :=
  (∀ j k, j ≠ k → ∀ i ∈ own j, i ∉ own k) ∧
  (∀ j i, i < bound → ¬share i → Visible (first j) i → i ∈ own j)

variable {share : Nat → Prop} {own : I → List Nat}

theorem stays (r : Running base code init first last len)
    (sep : Separated base.next share own first)
    {mid} (paths : ∀ j, Trace (code j) (first j) (mid j)) :
    Separated base.next share own mid := by
  refine ⟨sep.1,fun j a lt priv read => sep.2 j a lt priv ?_⟩
  have fit := r.fit j
  have bound := (Live.exactGuard fit.2.2.2).size
  have low : a < (first j).history.length :=
    bound ▸ (Nat.lt_of_lt_of_le lt fit.1.1 : a < (mount base (init j).store).next)
  exact Classical.byContradiction fun no => Uniqueness.lifetime fit.2.2.2 low no (paths j) read

theorem overlap (sep : Separated base.next share own first)
    {j k : I} (ne : j ≠ k) (lt : i < base.next)
    (x : Visible (first j) i) (y : Visible (first k) i) : share i :=
  Classical.byContradiction fun priv =>
    sep.1 j k ne i (sep.2 j i lt priv x) (sep.2 k i lt priv y)

theorem releaseLocal (r : Running base code init first last len)
    (sep : Separated base.next share own first)
    {j : I} (mine : i ∈ own j) (lt : i < base.next) (priv : ¬share i) :
    Running (Live.release base i) code init first last len ↔ ¬Visible (first j) i := by
  rw [detachIff r lt]
  refine ⟨fun h => h j,fun done k read => ?_⟩
  by_cases eq : j = k
  · exact done (eq.symm ▸ read)
  · exact sep.1 j k eq i mine (sep.2 k i lt priv read)

-- Lookup in a joined heap. The address is a base offset or a
-- lane-qualified allocation. No pointer rewriting or copying of rows.
abbrev Address (I : Type) := Option I × Nat

def address (bound : Nat) (j : I) (k : Nat) : Address I :=
  (if k < bound then none else some j,k)

def lookup (base : Store) (pool : I → Local) : Address I → Option Arena.Row
  | (none,k) => Pop.get base.rows k
  | (some j,k) => Pop.get (pool j).store.rows k

theorem apart {j k : I} (ne : j ≠ k) {m n t} :
    address t j m = address t k n ↔ m = n ∧ m < t := by
  simp [address]; split <;> split <;> simp_all <;> omega

theorem getJoined {pool : I → Local} {j : I} (ord : Sorted base.next base.rows)
    (fr : fresh base (pool j).store) (k : Nat) :
    lookup base pool (address base.next j k) = Pop.get (mount base (pool j).store).rows k := by
  unfold address mount
  simp only
  have h := fr.2
  generalize he : (pool j).store.rows = rs at h ⊢
  by_cases low : k < base.next
  · rw [ite_eq_left low,lookup]
    clear he
    induction rs with
    | nil => rfl
    | cons z rs ih =>
      have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le low (h z (.head _)))
      simp [Pop.get,Ne.symm ne,ih (fun t m => h t (.tail _ m))]
  · rw [ite_eq_right low,lookup,he]
    have absent : Pop.get base.rows k = none := by
      cases e : Pop.get base.rows k with
      | none => rfl
      | some => exact (low (ord.bound e)).elim
    clear h he
    induction rs with
    | nil => exact absent.symm
    | cons z rs ih => simp [Pop.get,ih]

theorem readable {pool : I → Local} {j : I} (ord : Sorted base.next base.rows)
    (ok : Fits base c (pool j)) (read : Visible c i) :
    ∃ row, lookup base pool (address base.next j i) = some row ∧ c.history[i]? = some row ∧
      ∀ k, Value.ptr k ∈ vals row.2 → Visible c k := by
  rw [getJoined ord ok.1]
  exact (Live.exactGuard ok.2.2.2).lookup i read

-- A common row's fields have the same physical meaning from either side.
theorem commonChild {a : History} {j k : I} {t fs kind} (ord : Ordered a) (old : i < t)
    (hit : a[i]? = some (kind,fs)) {m} (field : Value.ptr m ∈ vals fs) :
    address t j m = address t k m := by
  simp [address,Nat.lt_trans (ord _ _ _ hit _ field) old]

variable [DecidableEq I]

-- Suffix labels need not be renumbered when execution resumes.
theorem resume {w : List (Weave.Event len)}
    (run : Running base code init first last (fun j => (Weave.project j w).length)) :
    ∃ out : I → Local, play base code init w = (fun j => some (out j)) ∧
      ∀ j, Fits base (last j) (out j) := by
  have each (j : I) : ∃ y, play base code init w j = some y ∧ Fits base (last j) y := by
    obtain ⟨_,y,h,fit,_,_,eq⟩ := progress run.sorted (run.fit j) (run.steps j) _ (Nat.le_refl _)
    exact ⟨y,(clock _ _ _ _).trans h,eq rfl ▸ fit⟩
  obtain ⟨pool,h⟩ := Classical.axiomOfChoice each
  exact ⟨pool,funext (fun j => (h j).1),fun j => (h j).2⟩

-- Proof for an actual mid-execution free, including generation change.
theorem interrupt {u v : List (Weave.Event len)} {h : Owner.Memory} {L : Owner.Tickets}
    (run : Running base code init first last len)
    (sep : Separated base.next share own first) (order : Weave.Linear (u ++ v))
    (track : Owner.Tracks base h L) :
    ∃ mid : I → Config, ∃ pool : I → Local, play base code init u = (fun j => some (pool j)) ∧
      (∀ j, Trace (code j) (first j) (mid j)) ∧
      (∀ j, Fits base (mid j) (pool j)) ∧
      ∀ j i, i ∈ own j → ¬ share i → Has base i →
        (¬Visible (mid j) i ↔
          Owner.Tracks (Live.release base i) (Research.Ownership.free h i)
            (Research.Ownership.put L i none) ∧
          (∀ k, Fits (Live.release base i) (mid k) (pool k)) ∧
          ∃ out : I → Local, play (Live.release base i) code pool v = (fun k => some (out k)) ∧
            ∀ k, Fits (Live.release base i) (last k) (out k)) := by
  obtain ⟨mid,pool,eq,rem,paths⟩ := interleave run order
  have trace := fun j => (paths j).1
  have safe := stays run sep trace
  refine ⟨mid,pool,eq,trace,rem.fit,?_⟩
  intro j i mine priv present
  have lt := run.sorted.bound present.choose_spec
  constructor
  · intro done
    have post := (releaseLocal rem safe mine lt priv).mpr done
    obtain ⟨_,_,_,tracked,_⟩ := Uniqueness.freeOne run.sorted track present
    exact ⟨tracked,post.fit,resume post⟩
  · exact fun q => (unmap (rem.fit j) lt).mp (q.2.1 j)

end SharedHeap
