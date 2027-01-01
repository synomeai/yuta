import Yuta.Ownership_ExecutionArena

/-! Early returns inside an execution. Stable logical identifiers need not be
physical offsets. The actual arena is a newest-first stack of live rows. -/
namespace Arena.Pop
open Yuta.Memory Yuta.Memory.Model

structure Store where
  next : Nat
  rows : List (Nat × Row)

def get : List (Nat × Row) → Nat → Option Row
  | [],_ => none
  | (i,x)::xs,j => if i = j then some x else get xs j

-- Physical insertion need not preserve Sorted. Only push uses the next logical id.
@[simp] def insertAt (s : Store) (p : Nat) (x : Row) : Store := ⟨s.next+1,(p,x)::s.rows⟩
def push (s : Store) (x : Row) : Store := insertAt s s.next x
def sparse : Storage Store := ⟨Store.next,push,fun s => get s.rows⟩

def pop (k : Nat) : List (Nat × Row) → List (Nat × Row)
  | [] => []
  | (i,x)::xs => if i < k then (i,x)::xs else pop k xs

-- With a sole fieldless result even older rows can be returned.
def leaf (v : Value) (s : Store) : Store :=
  match v,s.rows with
  | .ptr i,(j,(k,[]))::_ =>
    if i = j then ⟨s.next,[(i,(k,[]))]⟩ else s
  | _,_ => s

-- A singleton stack includes the whole continuation, not just the top frame.
def reclaim (s : Store) : List Slot → Store
  | [] => ⟨s.next,[]⟩
  | [x] => leaf x.val ⟨s.next,pop (limit x.val) s.rows⟩
  | _ => s

abbrev Cut := List Op → List Slot → Store → Store

def advanceWith (cut : Cut) (bs : Blocks) (f : Arena.Frame Store) : Option (Arena.Frame Store) := do
  let g ← dispatch sparse bs f
  return {g with store := reclaim (cut f.code f.stack g.store) g.stack}

def loopWith (cut : Cut) (bs : Blocks) (f : Arena.Frame Store) : Nat → Option (Arena.Frame Store)
  | 0 => some f
  | n+1 => if f.code.isEmpty then some f else do loopWith cut bs (← advanceWith cut bs f) n

def evaluateWith (cut : Cut) (p : Program) (n : Nat) : Option (Store × Value) := do
  let ⟨s,[x],[]⟩ ← loopWith cut p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ n | none
  return (reclaim s [x],x.val)

def idle : Cut := fun _ _ s => s
abbrev evaluate := evaluateWith idle
abbrev loop := loopWith idle
abbrev advance := advanceWith idle

variable {s : Store} {a : History} {bs : Blocks} {c d : Config} {v : Value}
  {xs : List Slot} {i k : Nat} {x : Row}

def Has (s : Store) (i : Nat) := ∃ x, get s.rows i = some x
def Held (s : Store) (xs : List Slot) := ∀ i, Value.ptr i ∈ vals xs → Has s i

inductive Sorted : Nat → List (Nat × Row) → Prop where
  | nil : Sorted n []
  | cons {i n : Nat} {x : Row} {rows} : i < n → Sorted i rows → Sorted n ((i,x)::rows)

structure Matches (a : History) (s : Store) : Prop where
  sorted : Sorted s.next s.rows
  size : s.next = a.length
  agrees : ∀ i x, get s.rows i = some x → a[i]? = some x
  closed : ∀ i x, get s.rows i = some x → Held s x.2

def Covers (c : Config) (s : Store) := Matches c.history s ∧ Held s c.stack

theorem low {rows : List (Nat × Row)} (lt : i < k) :
    get (pop k rows) i = get rows i := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨j,y⟩ := hd
    by_cases h : j < k
    · simp [pop,h]
    · have ne : j ≠ i := by omega
      simp [pop,get,h,ne,ih]

theorem Sorted.weaken {n rows} (h : Sorted n rows) (le : n ≤ k) : Sorted k rows := by
  cases h with
  | nil => exact .nil
  | cons lt tail => exact .cons (by omega) tail

theorem Sorted.bound {n rows} (h : Sorted n rows) (hit : get rows i = some x) : i < n := by
  induction h with
  | nil => contradiction
  | cons lt _ ih =>
    simp only [get] at hit
    split at hit
    · omega
    · exact Nat.lt_trans (ih hit) lt

theorem Sorted.cut {n rows} (h : Sorted n rows) (k : Nat) : Sorted k (pop k rows) := by
  induction h with
  | nil => exact .nil
  | cons lt tail ih =>
    rw [pop]
    split
    · exact .cons (by assumption) tail
    · exact ih

theorem Sorted.stays {n rows} (h : Sorted n rows) (k : Nat) : Sorted n (pop k rows) := by
  induction h with
  | nil => exact .nil
  | cons lt tail ih =>
    rw [pop]
    split
    · exact .cons lt tail
    · exact ih.weaken (Nat.le_of_lt lt)

theorem clipped (m : Matches a s) (ord : Ordered a) (k : Nat) :
    Matches a ⟨s.next,pop k s.rows⟩ := by
  refine ⟨m.sorted.stays _,m.size,?_,?_⟩
  · intro i x e
    have lt := (m.sorted.cut k).bound e
    exact m.agrees _ _ ((low lt).symm.trans e)
  · intro i x e j mem
    have lt := (m.sorted.cut k).bound e
    have hit := (low lt).symm.trans e
    obtain ⟨y,g⟩ := m.closed i x hit j mem
    exact ⟨y,(low (Nat.lt_trans (ord i _ _ (m.agrees _ _ hit) j mem) lt)).trans g⟩

theorem leafSorted (h : Sorted k s.rows) (v : Value) : Sorted k (leaf v s).rows := by
  unfold leaf
  split
  · rename_i i j t tail eq
    rw [eq] at h
    cases h with
    | cons lt =>
      split
      · exact .cons (by omega) .nil
      · rw [eq]; exact .cons lt (by assumption)
  · exact h

theorem leafOk {x : Slot} (m : Matches a s) (h : Held s [x]) :
    Matches a (leaf x.val s) ∧ Held (leaf x.val s) [x] := by
  unfold leaf
  split
  · rename_i i j t tail val eq
    split
    · rename_i same
      subst j
      have hit : get s.rows i = some (t,[]) := by simp [eq,get]
      refine ⟨⟨.cons (m.sorted.bound hit) .nil,m.size,?_,?_⟩,?_⟩
      · intro l y e
        simp [get] at e
        obtain ⟨rfl,rfl⟩ := e
        exact m.agrees _ _ hit
      · intro l y e
        simp only [get] at e
        split at e
        · cases e; simp [Held,vals]
        · contradiction
      · simp [Held,vals,val,Has,get]
    · exact ⟨m,h⟩
  · exact ⟨m,h⟩

theorem safePop (cov : Covers c s) (ok : Valid c) : Covers c (reclaim s c.stack) := by
  obtain ⟨a,xs,ops⟩ := c
  obtain ⟨m,held⟩ := cov
  cases xs with
  | nil => exact ⟨⟨.nil,m.size,by intros; contradiction,by intros; contradiction⟩,by simp [Held,vals]⟩
  | cons x xs =>
    cases xs with
    | cons => exact ⟨m,held⟩
    | nil =>
      apply leafOk (clipped m ok.1 (limit x.val)) (x := x)
      intro i mem
      obtain ⟨y,g⟩ := held i mem
      simp [vals] at mem
      exact ⟨y,(low (k := limit x.val) (by rw [← mem]; exact Nat.lt_succ_self _)).trans g⟩

theorem keep (m : Matches a s) (h : Held s xs) (x : Row) : Held (push s x) xs := by
  intro i mem
  obtain ⟨y,g⟩ := h i mem
  exact ⟨y,by simp [push,get,Nat.ne_of_gt (m.sorted.bound g),g]⟩

theorem allocate (m : Matches a s) (h : Held s x.2) : Matches (a ++ [x]) (push s x) := by
  refine ⟨.cons (Nat.lt_succ_self _) m.sorted,by simp [push,m.size],?_,?_⟩
  · intro i y g
    simp only [push,insertAt,get] at g
    split at g
    · rename_i eq; cases g; rw [← eq,m.size]; simp
    · have lt := m.sorted.bound g
      rw [m.size] at lt
      rw [List.getElem?_append_left lt]; exact m.agrees _ _ g
  · intro i y g
    simp only [push,insertAt,get] at g
    split at g
    · cases g; exact keep m h _
    · exact keep m (m.closed _ _ g) _

@[simp] theorem heldCons {m x xs} :
    Held s (⟨m,x⟩::xs) ↔ (∀ j, x = .ptr j → Has s j) ∧ Held s xs := by
  simp [Held,vals,or_imp,forall_and]; grind

@[simp] theorem heldAppend {xs ys} :
    Held s (xs ++ ys) ↔ Held s xs ∧ Held s ys := by
  simp [Held,vals,or_imp,forall_and]

def frame (s : Store) (c : Config) : Arena.Frame Store := ⟨s,c.stack,c.code⟩
-- Permission accounting is proof-only. Use the existing generation ledger
-- and carry it through each push and each region return.
namespace Owner
open Research.Ownership AutoRegion.Authority.Ledger
abbrev Memory := Research.Ownership.Heap
abbrev Tickets := Research.Ownership.Rights

def Tracks (s : Store) (h : Memory) (l : Tickets) :=
  Research.Ownership.Valid h l noneHeld ∧ ∀ i, Has s i ↔ ∃ g, l i = some g

variable {h : Memory} {l : Tickets}

theorem same (ok : Tracks s h l) : l = active h := by
  funext i
  rcases ok.1 i with ⟨e,f⟩|⟨_,e⟩
  · exact e.trans f
  · exact e

-- One allocation law for the canonical next id and arbitrary empty holes.
theorem allocateAt {p : Nat} (ok : Tracks s h l) (empty : get s.rows p = none) (x : Row) :
    ∃ h' l', Research.Ownership.alloc h l p s.next = some (h',l') ∧
      Tracks (insertAt s p x) h' l' ∧ l' p = some (h p).gen ∧
      ∀ j, j ≠ p → h' j = h j ∧ l' j = l j := by
  have free : (h p).value = none := by
    cases e : (h p).value with
    | none => rfl
    | some n =>
      obtain ⟨_,hit⟩ := (ok.2 p).mpr ⟨(h p).gen,by rw [same ok]; simp [active,e]⟩
      rw [empty] at hit
      contradiction
  obtain ⟨h',l',eq⟩ : ∃ h' l', Research.Ownership.alloc h l p s.next = some (h',l') := by
    simp [Research.Ownership.alloc,free]
  obtain ⟨valid,own,_,keep⟩ := allocValid ok.1 eq
  refine ⟨h',l',eq,⟨valid,fun j => ?_⟩,own,keep⟩
  by_cases z : j = p
  · subst j; simp [Has,insertAt,get,own]
  · rw [(keep j z).2,← ok.2]
    simp [Has,insertAt,get,Ne.symm z]

-- Both ordered deletion and filtering an unsorted heap implement this
-- same domain change. Read safety is a separate obligation of the caller.
theorem releaseAt {p : Nat} {t : Store} (ok : Tracks s h l) (mem : Has s p)
    (domain : ∀ i, Has t i ↔ i ≠ p ∧ Has s i) :
    Tracks t (Research.Ownership.free h p) (put l p none) := by
  obtain ⟨_,ticket⟩ := (ok.2 p).mp mem
  refine ⟨Research.Ownership.release ok.1 ticket,fun i => ?_⟩
  by_cases e : i = p <;> simp [domain,put,e,ok.2]

theorem fresh (sorted : Sorted s.next s.rows) (ok : Tracks s h l) (x : Row) :
    ∃ h' l', Research.Ownership.alloc h l s.next s.next = some (h',l') ∧
      Tracks (push s x) h' l' := by
  have empty : get s.rows s.next = none := by
    cases e : get s.rows s.next with
    | none => rfl
    | some => exact (Nat.lt_irrefl _ (sorted.bound e)).elim
  obtain ⟨_,_,eq,post,_⟩ := allocateAt ok empty x
  exact ⟨_,_,eq,post⟩

theorem subset (sorted : Sorted s.next s.rows) (xs : List Slot) :
    ∀ i, Has (reclaim s xs) i → Has s i := by
  rintro i ⟨x,e⟩
  cases xs with
  | nil => contradiction
  | cons y ys =>
    cases ys with
    | cons => exact ⟨x,e⟩
    | nil =>
      have old : get (pop (limit y.val) s.rows) i = some x := by
        simp only [reclaim,leaf] at e
        split at e
        · rename_i j k t tail v eq
          split at e
          · rename_i z; subst k
            simp [get] at e
            obtain ⟨rfl,rfl⟩ := e
            rw [eq]; simp [get]
          · exact e
        · exact e
      exact ⟨x,(low ((sorted.cut _).bound old)).symm.trans old⟩

theorem release {t : Store} (sub : ∀ i, Has t i → Has s i) (ok : Tracks s h l) :
    let B := fun i => Has s i ∧ ¬ Has t i
    ∀ dec : DecidablePred B, Tracks t (@retire h B dec) (@returnAll l B dec) := by
  intro B dec
  have own : HoldsAll l B := fun i b => (ok.2 i).mp b.1
  have occ : ∀ i, B i → ∃ g, active h i = some g := by rw [← same ok]; exact own
  refine ⟨(retireIff ok.1 occ).mpr own,fun i => ?_⟩
  by_cases b : B i
  · simp [returnAll,b,b.2]
  · rw [show returnAll l B i = l i by simp [returnAll,b],← ok.2]
    exact ⟨sub i,fun h => Classical.byContradiction (fun n => b ⟨h,n⟩)⟩

theorem close (ok : Tracks s h l) :
    ∀ dec : DecidablePred (Has s),
    Research.Ownership.Valid (@retire h (Has s) dec) noneHeld noneHeld := by
  intro dec
  have own : HoldsAll l (Has s) := fun i hit => (ok.2 i).mp hit
  have occ : ∀ i, Has s i → ∃ g, active h i = some g := by rw [← same ok]; exact own
  have eq : returnAll l (Has s) = noneHeld := by
    funext i
    by_cases b : Has s i
    · simp [returnAll,noneHeld,b]
    · have n := mt (ok.2 i).mpr b
      cases e : l i with
      | none => simp [returnAll,noneHeld,b,e]
      | some => exact (n ⟨_,e⟩).elim
  simpa only [eq] using (retireIff ok.1 occ).mpr own
end Owner

open scoped CommonStep.Machine.Rules in
theorem step (r : Rule bs c d) (cov : Covers c s) :
    ∃ t, (t = s ∨ ∃ x, t = push s x) ∧ dispatch sparse bs (frame s c) = some (frame t d) ∧ Covers d t := by
  obtain ⟨m,h⟩ := cov
  cases r with
  | @new op kind ms args hist tail ops b len _ =>
    obtain ⟨left,right⟩ := heldAppend.mp h
    let x : Row := (kind,paint (ms.filter YutaUsage.Grant.live) args)
    have eq : s.next = hist.length := m.size
    refine ⟨push s x,.inr ⟨x,rfl⟩,?_,allocate (x := x) m ?_,heldCons.mpr ⟨?_,keep m right _⟩⟩
    · cases b <;> simp [dispatch,frame,sparse,build,x,eq,← len,paint_append len]
    · unfold Held; simp only [x,paint_vals len]; exact left
    · intro j e; cases e; exact ⟨x,by simp [push,get,eq]⟩
  | openBox getBox use =>
    obtain ⟨x,g⟩ := h _ (List.mem_cons_self ..)
    cases Option.some.inj ((m.agrees _ _ g).symm.trans getBox)
    have fs := m.closed _ _ g
    cases use <;> refine ⟨s,.inl rfl,?_,m,?_⟩
    all_goals first | (simp [dispatch,frame,sparse, *]; done) | (simp at h ⊢; grind)
  | move once =>
    refine ⟨s,.inl rfl,by simp [dispatch,frame,linear,reuse,move_ne_reuse once],m,?_⟩
    simp at h ⊢
    refine ⟨h.2.1,h.1,?_,h.2.2⟩
    intro j eq; cases ‹Value› <;> contradiction
  | swap => refine ⟨s,.inl rfl,rfl,m,?_⟩; simp [Held,vals] at h ⊢; grind
  | copy => refine ⟨s,.inl rfl,by simp [dispatch,frame],m,?_⟩; simp at h ⊢; grind
  | drop => refine ⟨s,.inl rfl,by simp [dispatch,frame,List.eraseIdx_append],m,?_⟩; simp at h ⊢; grind
  | _ => refine ⟨s,.inl rfl,rfl,m,?_⟩; simp at h ⊢ <;> grind

def OwnedStore (s : Store) := ∃ h l, Owner.Tracks s h l

theorem OwnedStore.empty : OwnedStore ⟨0,[]⟩ :=
  ⟨_,_,Research.Ownership.initial,by simp [Has,get,Research.Ownership.noneHeld]⟩

-- Every machine rule either preserves the store or creates one fresh row.
theorem OwnedStore.advance {t : Store} (owned : OwnedStore s) (ord : Sorted s.next s.rows)
    (change : t = s ∨ ∃ x, t = push s x) : OwnedStore t := by
  rcases change with rfl | ⟨x,rfl⟩
  · exact owned
  obtain ⟨_,_,track⟩ := owned
  obtain ⟨_,_,_,post⟩ := Owner.fresh ord track x
  exact ⟨_,_,post⟩

theorem returnRegion {t : Store} (owned : OwnedStore s) (sub : ∀ i, Has t i → Has s i) :
    OwnedStore t := by
  classical
  obtain ⟨h,l,ok⟩ := owned
  exact ⟨_,_,Owner.release sub ok (fun _ => Classical.propDecidable _)⟩

-- A cut may only retire rows, and must preserve all remaining reads.
def Permits (cut : Cut) (c d : Config) :=
  ∀ t, Covers d t → Valid d →
    Covers d (cut c.code c.stack t) ∧ ∀ i, Has (cut c.code c.stack t) i → Has t i

inductive Steps (cut : Cut) (bs : Blocks) : Config → Config → Prop where
  | nil {c : Config} : Steps cut bs c c
  | cons {c d e : Config} : Rule bs c d → Permits cut c d → Steps cut bs d e → Steps cut bs c e

variable {cut : Cut}
theorem complete (tr : Steps cut bs c d) (ok : Valid c) (cov : Covers c s) (owned : OwnedStore s) (stop : d.code = []) :
    ∃ n t, Covers d t ∧ OwnedStore t ∧ ∀ m ≥ n, loopWith cut bs (frame s c) m = some (frame t d) := by
  induction tr generalizing s with
  | nil =>
    refine ⟨0,s,cov,owned,fun m _ => ?_⟩
    cases m <;> simp [loopWith,frame,stop]
  | @cons c d e r permit _ ih =>
    obtain ⟨t,change,g,h⟩ := step r cov
    have good := preserve r ok
    have nextOwn := owned.advance cov.1.sorted change
    obtain ⟨kept,sub⟩ := permit t h good
    have ownedCut := returnRegion nextOwn sub
    obtain ⟨n,u,q,o,f⟩ := ih good (safePop kept good)
      (returnRegion ownedCut (Owner.subset kept.1.sorted _)) stop
    have more : c.code.isEmpty = false := by cases r <;> rfl
    refine ⟨n+1,u,q,o,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      have z : advanceWith cut bs (frame s c) = some (frame (reclaim (cut c.code c.stack t) d.stack) d) := by
        simp [advanceWith,g]; rfl
      rw [loopWith,show (frame s c).code.isEmpty = false from more]
      exact (by simpa [z] using f m (by omega))

-- Only used to state the existing kernel relation. No such list is built by evaluateWith cut.
def image (s : Store) : Heap := (List.range s.next).map fun i =>
  (get s.rows i).map fun x => ⟨x.1,x.2,none⟩

theorem atCell (sorted : Sorted s.next s.rows) (i : Nat) :
    cell (image s) i = (get s.rows i).map fun x => ⟨x.1,x.2,none⟩ := by
  by_cases lt : i < s.next
  · simp [cell,image,List.getElem?_eq_getElem (show i < (List.range s.next).length by simpa)]
  · have no : get s.rows i = none := by
      cases g : get s.rows i with
      | none => rfl
      | some => exact (lt (sorted.bound g)).elim
    simp [cell,image,no,List.getElem?_eq_none (show (List.range s.next).length ≤ i by simp; omega)]

theorem representation {sig p w}
    (base : Represents sig p (Arena.image (finish a v).arena) v w)
    (m : Matches a s) (held : Held s [⟨linear,v⟩]) (cap : Sorted (limit v) s.rows) :
    Represents sig p (image s) v w := by
  obtain ⟨terms,ty,⟨world,typed,links⟩,says,_⟩ := base
  have live : ∀ i, Has s i → ∃ b, cell (image s) i = some b := by
    rintro i ⟨x,h⟩
    rw [atCell m.sorted,h]; exact ⟨_,rfl⟩
  refine ⟨terms,ty,⟨world,typed,?_⟩,says,?_⟩
  · intro i b hit
    rw [atCell m.sorted] at hit
    cases g : get s.rows i with
    | none => simp [g] at hit
    | some x =>
      simp only [g,Option.map_some,Option.some.injEq] at hit
      subst b
      apply links
      apply lookup
      simp [finish,cap.bound g,m.agrees i x g]
  · intro i edge
    apply live
    rcases List.mem_append.mp edge with root|mem
    · exact held i (by simpa [vals] using root)
    obtain ⟨b,mem,ptr⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    cases g : get s.rows j with
    | none => simp [g,fields] at ptr
    | some x =>
      rw [g] at ptr
      exact m.closed j x g i ptr

def CorrectWith (cut : Cut) (d : Surface.Kernel) (t : Yuta.Term.Expr) (r : Tree) : Prop :=
    let p := r.lower.program
    ∃ s v w nf,
      (∃ n, ∀ m ≥ n, evaluateWith cut p m = some (s,v)) ∧
      Sorted (limit v) s.rows ∧ OwnedStore s ∧
      Represents d.fams.sig p (image s) v w ∧
      Yuta.Metatheory.Star (Generate.Entry d t) w ∧ Yuta.Metatheory.Star w nf ∧
      (∃ k, ∀ m ≥ k, Yuta.Term.computeAt m (Generate.Entry d t) = .ok nf)

abbrev Correct := CorrectWith idle

theorem usingCut {d t ty r} (gen : Prepared d t ty r)
    (allow : ∀ a v, Evidence d.fams.sig r.lower.program a v →
      Steps cut r.lower.program.blocks (start r.lower.program) ⟨a,[⟨linear,v⟩],[]⟩) :
    CorrectWith cut d t r := by
  obtain ⟨a,v,w,nf,_,_,_,base,red,last,comp,tr,ev⟩ := Arena.checkedFrom gen
  let init : Store := ⟨0,[]⟩
  have initOk : Covers (start r.lower.program) init :=
    ⟨⟨.nil,rfl,by intros; contradiction,by intros; contradiction⟩,by simp [Held,start,vals]⟩
  have valid : Valid (start r.lower.program) := by simp [Valid,start,Ordered,Below,vals]
  have own : OwnedStore init := Pop.OwnedStore.empty
  obtain ⟨n,s,cov,o,done⟩ := complete (allow a v ev) valid initOk own rfl
  have cap := leafSorted (s := ⟨s.next,pop (limit v) s.rows⟩) (cov.1.sorted.cut (limit v)) v
  have good := safePop cov (invariant tr valid)
  refine ⟨reclaim s [⟨linear,v⟩],v,w,nf,⟨n,?_⟩,cap,returnRegion o (Owner.subset cov.1.sorted _),
    representation base good.1 good.2 cap,red,last,comp⟩
  intro m ge
  unfold evaluateWith
  have eq := done m ge
  simp only [frame,init,start] at eq
  rw [eq]
  rfl


theorem checkedFrom {d t ty r} (gen : Prepared d t ty r) : Correct d t r := by
  apply usingCut gen
  rintro a v ⟨_,_,_,_,_,path⟩
  suffices ∀ {bs c e}, Trace bs c e → Steps idle bs c e from this path.trace
  intro bs c e tr
  induction tr with
  | nil => exact .nil
  | cons r _ ih => exact .cons r (fun _ cov _ => ⟨cov,fun _ => id⟩) ih

theorem checked {d t ty r} (gen : Generate.generate d t ty = some r) :
    Correct d t r := checkedFrom (prepared gen)

-- This proof needs only the two loop equations, not the store representation.
theorem extendFuel {S : Type} (run : S → Nat → Option S) (tick : S → Option S)
    (code : S → List Op) (zero : ∀ x, run x 0 = some x)
    (succ : ∀ x n, run x (n+1) = if (code x).isEmpty then some x else
      (tick x).bind (fun y => run y n)) {n x y}
    (hit : run x n = some y) (done : code y = []) (k : Nat) : run x (n+k) = some y := by
  induction n generalizing x with
  | zero =>
    rw [zero] at hit
    cases hit
    cases k <;> simp [zero,succ,done]
  | succ n ih =>
    rw [Nat.succ_add,succ]
    rw [succ] at hit
    split at hit
    · cases hit; simp [done]
    · rename_i more
      rw [ite_eq_right more]
      cases e : tick x <;> simp [e] at hit ⊢
      exact ih hit

-- Fuel is only a cutoff. A successful short run cannot return another answer.
theorem stable {p n x} (hit : evaluateWith cut p n = some x) (k : Nat) :
    evaluateWith cut p (n+k) = some x := by
  have extend {f g : Arena.Frame Store} (z : loopWith cut p.blocks f n = some g)
      (done : g.code = []) : loopWith cut p.blocks f (n+k) = some g := by
    exact Pop.extendFuel (loopWith cut p.blocks) (advanceWith cut p.blocks) (fun x => x.code)
      (fun _ => rfl) (fun _ _ => rfl) z done k
  unfold evaluateWith at *
  cases e : loopWith cut p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ n with
  | none => simp [e] at hit
  | some g =>
    obtain ⟨s,xs,ops⟩ := g
    cases ops with
    | nil => rw [extend e rfl]; rw [e] at hit; exact hit
    | cons => simp [e] at hit

theorem successFrom {d t ty r n s v} (gen : Prepared d t ty r)
    (hit : evaluate r.lower.program n = some (s,v)) :
    OwnedStore s ∧ ∃ w nf, Represents d.fams.sig r.lower.program (image s) v w ∧
      Yuta.Metatheory.Star (Generate.Entry d t) w ∧ Yuta.Metatheory.Star w nf ∧
      (∃ k, ∀ m ≥ k, Yuta.Term.computeAt m (Generate.Entry d t) = .ok nf) := by
  obtain ⟨_,_,w,nf,⟨k,f⟩,_,own,rep,path,last,comp⟩ := checkedFrom gen
  have eq := stable hit k
  rw [f (n+k) (by omega)] at eq
  cases eq
  exact ⟨own,w,nf,rep,path,last,comp⟩

theorem success {d t ty r n s v} (gen : Generate.generate d t ty = some r)
    (hit : evaluate r.lower.program n = some (s,v)) :
    OwnedStore s ∧ ∃ w nf, Represents d.fams.sig r.lower.program (image s) v w ∧
      Yuta.Metatheory.Star (Generate.Entry d t) w ∧ Yuta.Metatheory.Star w nf ∧
      (∃ k, ∀ m ≥ k, Yuta.Term.computeAt m (Generate.Entry d t) = .ok nf) :=
  successFrom (prepared gen) hit

#print axioms Owner.close
#print axioms safePop
#print axioms checked
#print axioms success
end Arena.Pop
