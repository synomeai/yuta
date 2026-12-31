import Oldest
import ContextRun
import Std.Data.TreeMap.Slice

/-! Execute one Fused output using immutable dependency boundaries. -/
namespace Arena.DependencyRun
open Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live Arena.Oldest

abbrev Spine := List (Slot × Option Nat × Nat)
def early (xs : Spine) (n : Nat) : Nat :=
  match xs with
  | (_,some k,_)::_ => min n k
  | _ => n

def late : Spine → Nat
  | [] => 0
  | (_,_,k)::_ => k

def add (m : Table) (x : Slot) (xs : Spine) : Spine :=
  match x.val with
  | .ptr i => (x,some (early xs (age m i)),max (i+1) (late xs))::xs
  | _ => (x,(xs.head?.bind fun y => y.2.1),late xs)::xs

def prepend (m : Table) (xs : Stack) (tail : Spine) := xs.foldr (add m) tail
noncomputable def encode (m : Table) (xs : Stack) := prepend m xs []

theorem earlyAdd (m : Table) (x : Slot) (st : Spine) (n : Nat) :
    early (add m x st) n = (match x.val with
      | .ptr i => min (age m i) (early st n)
      | _ => early st n) := by
  cases st with
  | nil => cases h : x.val <;> simp [add,h,early,Nat.min_comm]
  | cons y ys =>
    obtain ⟨_,_|k,_⟩ := y <;> cases h : x.val <;> simp [add,h,early] <;> omega

theorem bounds (xs : Stack) (m : Table) (n : Nat) :
    early (encode m xs) n = minimum (age m) xs n ∧ late (encode m xs) = Boundary.endOf xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    change early (add m x (encode m xs)) n = _ ∧ late (add m x (encode m xs)) = _
    rw [earlyAdd,ih.1]
    cases h : x.val <;> simp [minimum,h,add,Boundary.endOf,limit,← ih.2,late]

theorem agree {m z : Table} {xs : Stack} (eq : ∀ i, Value.ptr i ∈ vals xs → age m i = age z i) :
    encode m xs = encode z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change add m x (encode m xs) = add z x (encode z xs)
    rw [ih (fun i mem => eq i (.tail _ mem))]
    cases h : x.val with
    | ptr i => simp [add,h,eq i (by simp [vals,h])]
    | _ => simp [add,h]

def expose : Nat → Spine → Stack × Spine
  | 0,st => ([],st)
  | _+1,[] => ([],[])
  | n+1,(x,_)::xs =>
    let (ys,tail) := expose n xs
    (x::ys,tail)

theorem expose_eq (n : Nat) (m : Table) (xs : Stack) :
    expose n (encode m xs) = (xs.take n,encode m (xs.drop n)) := by
  induction n generalizing xs with
  | zero => simp [expose]
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change expose _ (add m x (encode m xs)) = _
      cases h : x.val <;> simp [add,h,expose,ih]

-- Split the stack at a result boundary. A gap between the result's
-- dependencies and the continuation is dead regardless of sharing.
def between (m : Table) (k n : Nat) := m[k...<n].toList.map Prod.fst

theorem betweenBounds {m : Table} {k n i : Nat} (h : i ∈ between m k n) :
    k ≤ i ∧ i < n := by
  obtain ⟨⟨j,v⟩,u,rfl⟩ := List.mem_map.mp h
  simp [Std.TreeMap.toList_rco,Ordering.isGE_iff_ne_lt,Nat.compare_eq_lt] at u
  exact u.2

-- Only request interior ranges. Empty sides were handled by the outer cut.
def gap (m : Table) : Spine → List Nat
  | (x,_)::tail =>
    match x.val with
    | .ptr i =>
      let h := late tail
      if h = 0 then [] else if h < age m i then between m h (age m i)
      else if i+1 < early tail h then between m (i+1) (early tail h) else []
    | _ => []
  | [] => []

theorem substack {c : Config} {m : Table} {xs : Stack}
    (q : Oldest.Law c (age m)) (v : Arena.Valid c) (sub : ∀ x ∈ xs, x ∈ c.stack) :
    Oldest.Law ⟨c.history,xs,c.code⟩ (age m) ∧ Arena.Valid ⟨c.history,xs,c.code⟩ := by
  refine ⟨fun i k fs read => q i k fs (Lifetime.widen sub read),v.1,?_⟩
  intro i mem
  obtain ⟨x,h,eq⟩ := List.mem_map.mp mem
  exact v.2 _ (List.mem_map.mpr ⟨x,sub x h,eq⟩)

theorem gapDead {c : Config} {m : Table} (q : Oldest.Law c (age m)) (v : Arena.Valid c) :
    ∀ i ∈ gap m (encode m c.stack), ¬ Visible c i := by
  intro i mem read
  cases layout : c.stack with
  | nil => rw [layout] at mem; contradiction
  | cons x xs =>
    rw [layout] at mem
    change i ∈ gap m (add m x (encode m xs)) at mem
    cases eq : x.val with
    | ptr j =>
      obtain ⟨law1,v1⟩ := substack (xs := [x]) q v (by simp [layout])
      obtain ⟨law2,v2⟩ := substack (xs := xs) q v (by simp [layout]; grind)
      have top : Flow.ReadsAt c.history [x] i ∨ Flow.ReadsAt c.history xs i :=
        Lifetime.readsAppend.mp (by simpa [layout,Visible] using read)
      simp only [add,eq,gap] at mem
      split at mem
      · contradiction
      · split at mem
        · obtain ⟨a,b⟩ := betweenBounds mem
          rcases top with left|right
          · have low := (Oldest.exact (n := age m j) (k := age m j) law1 v1).mp
              (by simp [minimum,eq])
            exact Nat.not_lt_of_ge (low.2 i left) b
          · rw [(bounds xs m 0).2] at a
            exact Nat.not_lt_of_ge a ((Boundary.exactPrefix v2.1).mp (Nat.le_refl _) i right)
        · split at mem
          · obtain ⟨a,b⟩ := betweenBounds mem
            rcases top with left|right
            · have high := (Boundary.exactPrefix (xs := [x]) (k := j+1) v1.1).mp
                (by simp [Boundary.endOf,eq,limit])
              exact Nat.not_lt_of_ge a (high i left)
            · rw [(bounds xs m _).1] at b
              exact Nat.not_lt_of_ge (((Oldest.exact law2 v2).mp (Nat.le_refl _)).2 i right) b
          · contradiction
    | _ => simp [add,eq,gap] at mem

structure State where
  store : Store
  table : Table
  cursor : Nat
  stack : Spine
  code : List Op

noncomputable def atState (s : Store) (m : Table) (old : Nat) (c : Config) : State :=
  ⟨s,m,old,encode m c.stack,c.code⟩

def finishStep (st : State) : State :=
  let (s,m) := Oldest.retire (gap st.table st.stack) st.store st.table
  ⟨s,m,st.cursor,st.stack,st.code⟩

def step (bs : Blocks) (st : State) : Option State := do
  let (xs,tail) := expose (ContextRun.width st.code) st.stack
  let g ← CommonStep.Machine.step sparse bs ⟨st.store,xs,st.code⟩
  let m := Oldest.extend st.table st.store.next g.store
  let out := prepend m g.stack tail
  let lo := early out g.store.next
  let ids := discard g.store st.cursor lo (late out)
  let (s,z) := Oldest.retire ids g.store m
  return finishStep ⟨s,z,lo,out,g.code⟩


def loop (bs : Blocks) (st : State) : Nat → Option State
  | 0 => some st
  | n+1 => if st.code.isEmpty then some st else do loop bs (← step bs st) n

-- At publication, the returned shell is owned separately from its fields.
-- Look at that one row only. Even grandchildren are bounded by the fields.
def childEnd : Stack → Nat
  | [] => 0
  | x::xs => max (limit x.val) (childEnd xs)

theorem childEnd_eq (xs : Stack) : childEnd xs = Boundary.endOf xs := by
  induction xs <;> simp [childEnd,Boundary.endOf, *]

def finalGap (s : Store) (m : Table) (v : Value) : List Nat :=
  match v,s.rows with
  | .ptr i,(j,_,fs)::_ => if i = j then between m (childEnd fs) i else []
  | _,_ => []

def publish (s : Store) (m : Table) (v : Value) :=
  (Oldest.retire (finalGap s m v) s m).1

def answer : Option State → Option (Store × Value)
  | some ⟨s,m,_,[(x,_)],[]⟩ => some (publish s m x.val,x.val)
  | _ => none

def evaluate (p : Program) (fuel : Nat) : Option (Store × Value) :=
  answer (loop p.blocks ⟨⟨0,[]⟩,∅,0,[],p.entry⟩ fuel)

variable {c d e : Config} {s t : Store} {m : Table} {old : Nat} {bs : Blocks}

-- All retained cells are between actual dependencies. A hole inside
-- this interval is allowed, as is an unreachable cell between two roots.
structure Ready (c : Config) (s : Store) (m : Table) (old : Nat) : Prop where
  safe : Sound c s
  valid : Arena.Valid c
  own : OwnedStore s
  law : Oldest.Law c (age m)
  cursor : old = minimum (age m) c.stack s.next
  inside : ∀ i, Has s i → old ≤ i ∧ i < Boundary.endOf c.stack

-- A dependency cut determines exactly the prefix already absent from
-- the actual sparse store, including holes and all hidden captures.
theorem expired (q : Ready c s m old) {k : Nat} (le : k ≤ s.next) :
    (∀ i, i < k → ¬ Has s i) ↔ k ≤ old := by
  constructor
  · intro gone
    rw [q.cursor,Oldest.exact q.law q.valid]
    refine ⟨le,fun i read => ?_⟩
    obtain ⟨_,get,_⟩ := (exactGuard q.safe).lookup i read
    exact Nat.le_of_not_gt fun lt => gone i lt ⟨_,get⟩
  · exact fun h i lt mem => Nat.not_lt_of_ge (Nat.le_trans h (q.inside i mem).1) lt

theorem neverAgain (q : Ready c s m old) {i : Nat} (earlier : i < old)
    (tr : Trace bs c d) : ¬Visible d i := by
  have le : old ≤ s.next := by rw [q.cursor]; exact (lower.mp (Nat.le_refl _)).1
  have lt := Nat.lt_of_lt_of_le earlier le
  rw [(exactGuard q.safe).size] at lt
  apply Uniqueness.lifetime q.safe lt _ tr
  intro read
  obtain ⟨_,get,_⟩ := (exactGuard q.safe).lookup i read
  exact Nat.not_lt_of_ge (q.inside i ⟨_,get⟩).1 earlier

open UK2 UK3 OneContext Schedule in
theorem lifetime {D : Fams} {b : Book} {σ : UK3.Sub} {r : Rho} {g : UK2.Ctx}
    {js done todo : List Job} {outputs caller : Stack} {k : Nat}
    (order : js.Perm (done ++ todo)) (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (trees js).reads)
    (stack : c.stack = Lifetime.inputs (trees todo).reads (burn (trees done).reads r)
      ++ (outputs ++ caller))
    (q : Ready c s m old) (le : k ≤ s.next) :
    (∀ i, i < k → ¬Has s i) ↔
      (∀ j i, Lifetime.Via c.history b σ (burn (trees done).reads r)
        (trees todo).reads j i → k ≤ i) ∧
      (∀ i, Flow.ReadsAt c.history outputs i → k ≤ i) ∧
      (∀ i, Flow.ReadsAt c.history caller i → k ≤ i) := by
  rw [expired q le,q.cursor,(exactGuard q.safe).size]
  exact Oldest.pending order all st stack q.law q.valid ((exactGuard q.safe).size ▸ le)

theorem shell {a : History} {j i : Nat} {kind fs xs}
    (ord : Ordered a) (hit : a[i]? = some (kind,fs))
    (root : ∀ n, Value.ptr n ∈ vals xs → n = i) (read : Flow.ReadsAt a xs j) :
    j = i ∨ j < childEnd fs := by
  induction read with
  | root m => exact .inl (root _ m)
  | field _ get mem ih =>
    rcases ih root with rfl|lt
    · cases Option.some.inj (get.symm.trans hit)
      rw [childEnd_eq]
      exact .inr (Boundary.bound.mp (Nat.le_refl _) _ mem)
    · exact .inr (Nat.lt_trans (ord _ _ _ get _ mem) lt)

theorem publishSafe {hist v} (q : Ready ⟨hist,[⟨linear,v⟩],[]⟩ s m old) :
    let t := publish s m v
    Sound ⟨hist,[⟨linear,v⟩],[]⟩ t ∧ OwnedStore t ∧ ∀ i, Has t i → Has s i := by
  have sub : ∀ i, Has (publish s m v) i → Has s i :=
    fun i mem => ((retired (m := m) (ids := finalGap s m v) (exactGuard q.safe).sorted).mp mem).2
  refine ⟨(Uniqueness.region _ q.safe).mpr ?_,returnRegion q.own sub,sub⟩
  intro j mem read
  unfold finalGap at mem
  split at mem
  · rename_i n i kind fs rest rows
    split at mem
    · rename_i eq
      subst n
      obtain ⟨x,get,hit,_⟩ := (exactGuard q.safe).lookup i (.root (by simp [vals]))
      simp [rows,Pop.get] at get
      subst x
      have limits := betweenBounds mem
      rcases shell q.valid.1 hit (fun _ h => by simp [vals] at h; exact h) read with rfl|lt
      · omega
      · exact Nat.not_lt_of_ge limits.1 lt
    · contradiction
  · contradiction

theorem closeGap (q : Ready c s m old) :
    ∃ t z, finishStep (atState s m old c) = atState t z old c ∧ Ready c t z old := by
  let ids := gap m (encode m c.stack)
  let res := Oldest.retire ids s m
  have dead := gapDead q.law q.valid
  have safe : Sound c res.1 := (Uniqueness.region ids q.safe).mpr dead
  have sub : ∀ i, Has res.1 i → Has s i := fun i hit =>
    ((retired (ids := ids) (m := m) (exactGuard q.safe).sorted).mp hit).2
  have eq : ∀ i, Visible c i → age m i = age res.2 i :=
    fun i v => (retained (s := s) (m := m) (ids := ids) (fun mem => dead i mem v)).symm
  have roots : ∀ i, Value.ptr i ∈ vals c.stack → age m i = age res.2 i :=
    fun i mem => eq i (.root mem)
  refine ⟨res.1,res.2,?_,safe,q.valid,returnRegion q.own sub,preserved q.law eq,?_,
    fun i mem => q.inside i (sub i mem)⟩
  · unfold atState
    rw [← agree roots]
    rfl
  · rw [q.cursor,(exactGuard safe).size,(exactGuard q.safe).size]
    exact same roots

theorem progress (r : Rule bs c d) (q : Ready c s m old) :
    ∃ u z low, step bs (atState s m old c) = some (atState u z low d) ∧
      Ready d u z low ∧ old ≤ low := by
  obtain ⟨t,change,hit,post⟩ := Live.advance r q.safe
  have valid := preserve r q.valid
  have law := stepLaw r q.law q.safe change post valid
  have own := q.own.advance (exactGuard q.safe).sorted change
  let a := Oldest.extend m s.next t
  let lo := minimum (age a) d.stack t.next
  let ids := discard t old lo (Boundary.endOf d.stack)
  let res := Oldest.retire ids t a
  have le : old ≤ s.next := q.cursor ▸ (lower.mp (Nat.le_refl (minimum (age m) c.stack s.next))).1
  have prior := pushed (fun i mem => (q.inside i mem).1) le change
  have mono : old ≤ lo := monotone post valid law prior (Nat.le_trans le (by
    rcases change with rfl|⟨_,rfl⟩ <;> simp [Pop.push]))
  obtain ⟨safe,owned,good,eq,_,_,kept⟩ := Oldest.close post valid own law prior
  have ages : ∀ i, Value.ptr i ∈ vals d.stack → age a i = age res.2 i :=
    fun i mem => eq i (.root mem)
  have size : res.1.next = t.next := (exactGuard safe).size.trans (exactGuard post).size.symm
  have ready : Ready d res.1 res.2 lo :=
    ⟨safe,valid,owned,good,by rw [size]; exact same ages,fun i mem => ((kept i).mp mem).2⟩
  obtain ⟨u,z,finish,q'⟩ := closeGap ready
  refine ⟨u,z,lo,?_,q',mono⟩
  · obtain ⟨ys,localHit,layout⟩ := ContextRun.localStep r q.safe hit
    let tail := c.stack.drop (ContextRun.width c.code)
    have stable : encode m tail = encode a tail := by
      apply agree
      intro i mem
      obtain ⟨x,h,ptr⟩ := List.mem_map.mp mem
      have lt := q.valid.2 i (List.mem_map.mpr ⟨x,List.mem_of_mem_drop h,ptr⟩)
      rw [← (exactGuard q.safe).size] at lt
      exact (oldAge change lt).symm
    have out : prepend a ys (encode m tail) = encode a d.stack := by
      rw [stable,← layout]
      simp [encode,prepend,tail]
    have pair := bounds d.stack a t.next
    rw [← finish]
    simp only [step,atState,expose_eq,CommonStep.Machine.step_eq,localHit]
    simp only [Option.bind_eq_bind, Option.bind, pure, Pure.pure]
    rw [out,pair.1,pair.2,← agree ages]

theorem run {share} (path : Path share bs c e) (stop : e.code = [])
    (q : Ready c s m old) :
    ∃ t z low n, Ready e t z low ∧ old ≤ low ∧
      ∀ fuel : Nat, answer (loop bs (atState s m old c) fuel) =
        if n ≤ fuel then answer (some (atState t z low e)) else none := by
  induction path generalizing s m old with
  | nil =>
    refine ⟨s,m,old,0,q,Nat.le_refl _,fun fuel => ?_⟩
    cases fuel <;> simp [loop,atState,stop]
  | @cons c d e r _ _ ih =>
    obtain ⟨u,cache,k,stepEq,next,mono⟩ := progress r q
    obtain ⟨t,z,low,n,fin,le,done⟩ := ih stop next
    refine ⟨t,z,low,n+1,fin,Nat.le_trans mono le,fun fuel => ?_⟩
    have more : c.code.isEmpty = false := by cases r <;> rfl
    cases fuel with
    | zero =>
      have non : c.code ≠ [] := by intro e; simp [e] at more
      simp [loop,answer,atState,non]
    | succ j =>
      rw [loop,show (atState s m old c).code.isEmpty = false from more]
      simpa [stepEq] using done j

theorem init (p : Program) : Ready (start p) ⟨0,[]⟩ ∅ 0 := by
  refine ⟨⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Holds,start,vals]⟩,
    by simp [Arena.Valid,start,Ordered,Arena.Below,vals],
    Pop.OwnedStore.empty,
    ?_,rfl,by simp [Has,Pop.get]⟩
  intro i kind fs _ hit
  simp [start] at hit

theorem full {share p hist v}
    (path : Path share p.blocks (start p) ⟨hist,[⟨linear,v⟩],[]⟩) :
    ∃ s m lo n, Ready ⟨hist,[⟨linear,v⟩],[]⟩ s m lo ∧
      ∀ fuel : Nat, evaluate p fuel = if n ≤ fuel then some (publish s m v,v) else none := by
  obtain ⟨s,m,lo,n,good,_,done⟩ := run path rfl (init p)
  refine ⟨s,m,lo,n,good,fun fuel => ?_⟩
  have eq := done fuel
  have val : answer (some (atState s m lo ⟨hist,[⟨linear,v⟩],[]⟩)) = some (publish s m v,v) := by
    cases v <;> rfl
  rw [val] at eq
  exact eq

#print axioms lifetime
#print axioms neverAgain
#print axioms progress
#print axioms full
end Arena.DependencyRun


namespace Fused
open UK2 UK3 CommonStep Yuta.Memory Yuta.Memory.Model Arena Arena.Pop

def Output.runRegions (o : Output) (fuel : Nat) :=
  DependencyRun.evaluate o.program fuel

-- Every surviving physical row belongs to the smallest logical interval
-- containing all readable cells. This does not assert that every row is read.
def Bounded (c : Config) (s : Store) :=
  ∀ i, Has s i → ∀ l h, (∀ j, Live.Visible c j → l ≤ j ∧ j < h) → l ≤ i ∧ i < h

theorem bounded {c s m old} (q : DependencyRun.Ready c s m old) : Bounded c s := by
  intro i mem l h all
  obtain ⟨lo,hi⟩ := q.inside i mem
  obtain ⟨x,hit⟩ := mem
  have lt := (Live.exactGuard q.safe).sorted.bound hit
  have top := (Boundary.exactPrefix q.valid.1).mpr (fun j read => (all j read).2)
  refine ⟨?_,Nat.lt_of_lt_of_le hi top⟩
  have lb : min l s.next ≤ old := by
    rw [q.cursor,Oldest.exact q.law q.valid]
    exact ⟨Nat.min_le_right _ _,fun j read => Nat.le_trans (Nat.min_le_left _ _) (all j read).1⟩
  omega

theorem regions {d x a o} (hit : compile d x a = some o) :
    ∃ s v w hist b f n, ∀ fuel : Nat,
      o.runRegions fuel = (if n ≤ fuel then some (s,v) else none) ∧
      Conserve.Scoped s v ∧ Live.ResultOf d.fams.sig o.program s v w ∧
      Star (Generate.Entry d x) w ∧ Star w (o.normalize ()) ∧
      Live.Sound ⟨hist,[⟨linear,v⟩],[]⟩ s ∧ Bounded ⟨hist,[⟨linear,v⟩],[]⟩ s ∧
      Conserve.Conserved o.program hist (shareAt d.fams.sig b.ty) f ∧
      Origins b hist (shareAt d.fams.sig b.ty) f := by
  obtain ⟨_,_,hist,v,b,f,w,nf,_,_,_,_,_,red,last,⟨k,hk⟩,rep,_,path,law,orig⟩ :=
    CommonStep.checked hit
  obtain ⟨s,m,lo,n,good,done⟩ := DependencyRun.full path
  have normal := normalOfCompute hit hk
  obtain ⟨safe,own,sub⟩ := DependencyRun.publishSafe good
  have res : Live.ResultOf d.fams.sig o.program (DependencyRun.publish s m v) v w := ⟨hist,safe,rep⟩
  exact ⟨_,v,w,hist,b,f,n,fun fuel => ⟨done fuel,Conserve.scopedOf own res,
    res,red,normal ▸ last,safe,fun i h => bounded good i (sub i h),law,orig⟩⟩

#print axioms regions
end Fused
