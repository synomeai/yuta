import Flow
import research.Memory.Readback

/-! A cell needs a valid target only when its field can actually be read.
The logical history is immutable. Physical storage may have holes. -/
namespace Arena.Live
open Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Flow
variable {a : History} {c d e : Config} {s : Store} {bs : Blocks} {p : Program}
  {xs : List Slot} {i j n : Nat} {x : Row} {P : Nat → Prop}

def Holds (P : Nat → Prop) (xs : List Slot) := ∀ i, Value.ptr i ∈ vals xs → P i

-- P is a proof witness, not a run-time marking table. It can overapproximate
-- the readable cells, but must include all live operands and their children.
structure Guard (a : History) (s : Store) (P : Nat → Prop) : Prop where
  sorted : Sorted s.next s.rows
  size : s.next = a.length
  lookup : ∀ i, P i → ∃ x, Pop.get s.rows i = some x ∧ a[i]? = some x ∧ Holds P x.2

def Sound (c : Config) (s : Store) := ∃ P, Guard c.history s P ∧ Holds P c.stack
abbrev Visible (c : Config) := ReadsAt c.history c.stack

theorem included (g : Guard c.history s P) (roots : Holds P c.stack)
    (r : Visible c i) : P i := by
  obtain ⟨a,xs,ops⟩ := c
  simp only [Visible] at r; dsimp only at g roots
  induction r with
  | root m => exact roots _ m
  | field _ hit m ih =>
    obtain ⟨_,_,eq,ok⟩ := g.lookup _ (ih roots)
    cases eq.symm.trans hit
    exact ok _ m

theorem exactGuard (ok : Sound c s) : Guard c.history s (Visible c) := by
  obtain ⟨P,g,roots⟩ := ok
  refine ⟨g.sorted,g.size,fun i r => ?_⟩
  obtain ⟨⟨k,fs⟩,get,hit,_⟩ := g.lookup _ (included g roots r)
  exact ⟨_,get,hit,fun _ m => .field r hit m⟩

theorem fromGuard (g : Guard c.history s (Visible c)) : Sound c s :=
  ⟨_,g,fun _ => ReadsAt.root⟩

-- The weakest domain has exactly the reads of the logical machine.
theorem iff_reads :
    Sound c s ↔ Sorted s.next s.rows ∧ s.next = c.history.length ∧
      ∀ i, Visible c i → ∃ x, Pop.get s.rows i = some x ∧ c.history[i]? = some x := by
  constructor
  · intro ok
    have g := exactGuard ok
    refine ⟨g.sorted,g.size,fun i r => ?_⟩
    obtain ⟨_,z,h,_⟩ := g.lookup i r
    exact ⟨_,z,h⟩
  · rintro ⟨sorted,size,h⟩
    apply fromGuard
    refine ⟨sorted,size,fun i r => ?_⟩
    obtain ⟨⟨k,fs⟩,z,w⟩ := h i r
    exact ⟨_,z,w,fun _ m => .field r w m⟩

@[simp] theorem cons {m v} :
    Holds P (⟨m,v⟩::xs) ↔ (∀ j, v = .ptr j → P j) ∧ Holds P xs := by
  simp [Holds,vals,or_imp,forall_and]; grind

@[simp] theorem append {ys} :
    Holds P (xs ++ ys) ↔ Holds P xs ∧ Holds P ys := by
  simp [Holds,vals,or_imp,forall_and]

theorem widen (h : Holds P xs) (n : Nat) : Holds (fun i => i = n ∨ P i) xs :=
  fun j m => .inr (h j m)

theorem pushGuard (g : Guard a s P) (h : Holds P x.2) :
    Guard (a ++ [x]) (push s x) (fun i => i = s.next ∨ P i) := by
  refine ⟨.cons (Nat.lt_succ_self _) g.sorted,by simp [push,g.size],?_⟩
  rintro i (rfl|old)
  · exact ⟨x,by simp [push,Pop.get],by simp [g.size],widen h _⟩
  · obtain ⟨y,z,hit,fields⟩ := g.lookup i old
    have lt := g.sorted.bound z
    refine ⟨y,by simp [push,Pop.get,Nat.ne_of_gt lt,z],?_,widen fields _⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]

open scoped CommonStep.Machine.Rules in
theorem advance (r : Rule bs c d) (cov : Sound c s) :
    ∃ t, (t = s ∨ ∃ x, t = push s x) ∧ dispatch sparse bs (frame s c) = some (frame t d) ∧ Sound d t := by
  obtain ⟨P,m,h⟩ := cov
  cases r with
  | @new op kind ms args hist tail ops b len _ =>
    obtain ⟨left,right⟩ := append.mp h
    let x : Row := (kind,paint (ms.filter YutaUsage.Grant.live) args)
    have eq : s.next = hist.length := m.size
    refine ⟨push s x,.inr ⟨x,rfl⟩,?_,_,pushGuard (x := x) m ?_,cons.mpr ⟨?_,widen right _⟩⟩
    · cases b <;> simp [dispatch,Pop.frame,sparse,build,x,eq,← len,paint_append len]
    · unfold Holds; simp only [x,paint_vals len]; exact left
    · intro j e; cases e; exact Or.inl eq.symm
  | openBox getBox use =>
    obtain ⟨x,g,eq,fs⟩ := m.lookup _ (h _ (List.mem_cons_self ..))
    cases Option.some.inj (eq.symm.trans getBox)
    cases use <;> refine ⟨s,.inl rfl,?_,P,m,?_⟩
    all_goals first | (simp [dispatch,Pop.frame,sparse, *]; done) | (simp at h ⊢; grind)
  | move once =>
    refine ⟨s,.inl rfl,by simp [dispatch,Pop.frame,linear,reuse,move_ne_reuse once],P,m,?_⟩
    simp at h ⊢
    refine ⟨h.2.1,h.1,?_,h.2.2⟩
    intro j eq; cases ‹Value› <;> contradiction
  | swap => refine ⟨s,.inl rfl,rfl,P,m,?_⟩; simp [Holds,vals] at h ⊢; grind
  | copy => refine ⟨s,.inl rfl,by simp [dispatch,Pop.frame],P,m,?_⟩; simp at h ⊢; grind
  | drop => refine ⟨s,.inl rfl,by simp [dispatch,Pop.frame,List.eraseIdx_append],P,m,?_⟩; simp at h ⊢; grind
  | _ => refine ⟨s,.inl rfl,rfl,P,m,?_⟩; simp at h ⊢ <;> grind

-- Existing whole-region returns still work with a weaker heap invariant.
theorem clipped (g : Guard a s P) (ord : Ordered a) (k : Nat) :
    Guard a ⟨s.next,pop k s.rows⟩ (fun i => P i ∧ i < k) := by
  refine ⟨g.sorted.stays _,g.size,?_⟩
  rintro i ⟨hi,lt⟩
  obtain ⟨x,z,hit,h⟩ := g.lookup _ hi
  exact ⟨x,(low lt).trans z,hit,fun j m =>
    ⟨h j m,Nat.lt_trans (ord i _ _ hit j m) lt⟩⟩

theorem leafSafe {slot : Slot} (g : Guard a s P) (h : Holds P [slot]) :
    ∃ Q, Guard a (leaf slot.val s) Q ∧ Holds Q [slot] := by
  unfold leaf
  split
  · rename_i i j kind rows eq top
    split
    · rename_i same
      subst j
      obtain ⟨x,z,hit,_⟩ := g.lookup i (h _ (by simp [vals,eq]))
      have lt := g.sorted.bound z
      simp [top,Pop.get] at z
      subst x
      refine ⟨(· = i),⟨.cons lt .nil,g.size,?_⟩,by simp [Holds,vals,eq]⟩
      rintro j rfl
      exact ⟨_,by simp [Pop.get],hit,by simp [Holds,vals]⟩
    · exact ⟨_,g,h⟩
  · exact ⟨_,g,h⟩

theorem reclaimSafe (cov : Sound c s) (ok : Valid c) : Sound c (reclaim s c.stack) := by
  obtain ⟨a,xs,ops⟩ := c
  obtain ⟨P,g,h⟩ := cov
  cases xs with
  | nil => exact ⟨fun _ => False,⟨.nil,g.size,by simp⟩,by simp [Holds,vals]⟩
  | cons x xs =>
    cases xs with
    | cons => exact ⟨_,g,h⟩
    | nil =>
      apply leafSafe (clipped g ok.1 (limit x.val)) (slot := x)
      intro i mem
      have eq : x.val = .ptr i := by simpa [vals,eq_comm] using mem
      exact ⟨h i mem,by rw [eq]; exact Nat.lt_succ_self _⟩

-- A single known address, no marking or heap traversal to discover garbage.
def remove (i : Nat) : List (Nat × Row) → List (Nat × Row)
  | [] => []
  | (j,x)::xs => if i = j then xs else (j,x)::remove i xs

def release (s : Store) (i : Nat) := {s with rows := remove i s.rows}

theorem removeSorted {rows} (ord : Sorted n rows) (i : Nat) : Sorted n (remove i rows) := by
  induction ord with
  | nil => exact .nil
  | cons lt tail ih =>
    rw [remove]
    split
    · exact tail.weaken (Nat.le_of_lt lt)
    · exact .cons lt ih

theorem untouched {rows} (ne : i ≠ j) :
    Pop.get (remove i rows) j = Pop.get rows j := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l,y⟩ := x
    by_cases same : i = l
    · subst l; simp [remove,Pop.get,ne]
    · simp [remove,Pop.get,same,ih]

theorem removed {rows} (ord : Sorted n rows) (i : Nat) :
    Pop.get (remove i rows) i = none := by
  induction ord with
  | nil => rfl
  | @cons j n x rows lt tail ih =>
    by_cases same : i = j
    · subst j
      simp only [remove,ite_true]
      cases z : Pop.get rows i with
      | none => rfl
      | some => exact (Nat.lt_irrefl _ (tail.bound z)).elim
    · simp [remove,Pop.get,same,Ne.symm same,ih]

theorem hasAfter (ord : Sorted s.next s.rows) :
    Has (release s i) j ↔ j ≠ i ∧ Has s j := by
  by_cases eq : i = j
  · subst j; simp [Has,release,removed ord]
  · simp [Has,release,untouched eq,Ne.symm eq]

theorem releaseIff (ok : Sound c s) :
    Sound c (release s i) ↔ ¬ Visible c i := by
  obtain ⟨ord,size,look⟩ := iff_reads.mp ok
  rw [iff_reads]
  constructor
  · rintro ⟨_,_,post⟩ hit
    obtain ⟨_,g,_⟩ := post i hit
    rw [release] at g
    simp [removed ord] at g
  · intro dead
    refine ⟨removeSorted ord _,size,fun j read => ?_⟩
    have ne : i ≠ j := by rintro rfl; exact dead read
    obtain ⟨x,g,h⟩ := look j read
    exact ⟨x,(untouched ne).trans g,h⟩

variable {share : Nat → Prop} {f : Nat → List Nat} {w : World}

theorem immediate {past} (b : Balance share f c past) (law : Law share a f)
    (sane : Sound c s) (ok : Valid c) (pre : c.history <+: a) (lt : i < c.history.length) (priv : ¬ share i) :
    Sound c (release s i) ↔ i ∈ past := (releaseIff ‹Sound c s›).trans (lastRead b law ok pre lt priv).symm

theorem below (o : Ordered a) (lo : Below xs a.length) (h : ReadsAt a xs i) : i < a.length := by
  induction h with
  | root m => exact lo _ m
  | field _ hit mem ih => exact Nat.lt_trans (o _ _ _ hit _ mem) (ih lo)

open scoped Classical in
theorem byOwnership {past} (b : Balance share f c past) (law : Law share a f)
    (ok : Valid c) (pre : c.history <+: a) :
    Sound c s ↔ Sorted s.next s.rows ∧ s.next = c.history.length ∧
      ∀ i, i < c.history.length →
        (if share i then Visible c i else i ∉ past) →
        ∃ x, Pop.get s.rows i = some x ∧ c.history[i]? = some x := by
  rw [iff_reads]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h j lt r
    apply h j
    split at r
    · exact r
    · exact Classical.byContradiction fun no => r ((lastRead b law ok pre lt ‹_›).mpr no)
  · intro h j r
    apply h j (below ok.1 ok.2 r)
    split
    · exact r
    · exact fun used => dead b law ok pre used r

def retire (sig : Yuta.Typing.Sig) : Cut := fun code stack s =>
  match code,stack with
  | .elim key _ :: _, ⟨_,.ptr i⟩::_ => if exclusive sig key then release s i else s
  | _,_ => s

theorem elimShape {key arms ops m xs} (r : Rule bs c d)
    (code : c.code = .elim key arms :: ops) (stack : c.stack = ⟨m,.ptr i⟩::xs) :
    ∃ j fs, d.history[i]? = some (.node key j,fs) := by
  cases r with
  | new build _ _ => cases build <;> simp at code
  | openBox hit use => cases use <;> simp at code stack <;> grind
  | _ => simp at code


-- Any policy proving these local obligations can use the same loop,
-- region returns, readback and kernel correctness proof.
def PermittedCut (cut : Cut) (bs : Blocks) (share : Nat → Prop) (f : Nat → List Nat)
    (a : History) :=
  ∀ {c d : Config} {past : List Nat}, Rule bs c d → d.history <+: a →
    Balance share f d (past ++ spend share f c) →
    ∀ t : Store, Sound d t → Valid d →
      Sound d (cut c.code c.stack t) ∧ ∀ j, Has (cut c.code c.stack t) j → Has t j

-- A policy chooses an opening instruction. Its only proof obligation is
-- membership in the existing linear debit, even if it ignores some debits.
@[inline] def headCut (choose : Nat → Op → Bool) : Cut := fun code stack s =>
  match code,stack with
  | op::_,⟨_,.ptr i⟩::_ => if choose i op then release s i else s
  | _,_ => s

theorem permitHead {choose : Nat → Op → Bool} (law : Law share a f)
    (spent : ∀ {c d : Config} {op ops m i xs}, Rule bs c d → d.history <+: a →
      c.code = op::ops → c.stack = ⟨m,.ptr i⟩::xs →
      choose i op = true → i ∈ spend share f c) :
    PermittedCut (headCut choose) bs share f a := by
  intro c d past r pre post s cov valid
  unfold headCut
  split
  · rename_i op ops m i xs code stack
    split
    · rename_i yes
      have no := dead post law valid pre
        (List.mem_append.mpr (.inr (spent r pre code stack yes)))
      exact ⟨(releaseIff cov).mpr no,fun j h => ((hasAfter (exactGuard cov).sorted).mp h).2⟩
    · exact ⟨cov,fun _ => id⟩
  · exact ⟨cov,fun _ => id⟩

-- The default evaluator can still dispatch on the opcode before looking
-- at the stack. The equality is on all inputs, including ill-typed frames.
def exclusiveElim (sig : Yuta.Typing.Sig) (_ : Nat) : Op → Bool
  | .elim key _ => exclusive sig key
  | _ => false

theorem retire_eq (sig : Yuta.Typing.Sig) : retire sig = headCut (exclusiveElim sig) := by
  funext code stack s
  cases code with
  | nil => rfl
  | cons op ops =>
    cases stack with
    | nil => cases op <;> rfl
    | cons x xs => cases x with
      | mk m v => cases op <;> cases v <;> rfl

theorem permitted {sig terms ty past}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (law : Law (shareAt sig ty) a f) (r : Rule p.blocks c d) (pre : d.history <+: a)
    (b : Balance (shareAt sig ty) f d (past ++ spend (shareAt sig ty) f c))
    (s : Store) (cov : Sound d s) (ok : Valid d) :
    Sound d (retire sig c.code c.stack s) ∧ ∀ j, Has (retire sig c.code c.stack s) j → Has s j := by
  rw [retire_eq]
  refine permitHead law ?_ r pre b s cov ok
  intro c' d' op ops mode i xs rule pre2 code stack yes
  cases op <;> simp [exclusiveElim] at yes
  obtain ⟨j,fs,hit⟩ := elimShape rule code stack
  have priv := fromFamily typed rec (atPrefix pre2 hit) yes
  simp [spend,code,stack,token,priv]

-- The linear balance is advanced once, before any optional region return.
theorem advanceCut {cut : Cut} {past}
    (permit : PermittedCut cut bs share f a) (law : Law share a f)
    (r : Rule bs c d) (pre : d.history <+: a)
    (slots : SlotsOK share c.stack) (b : Balance share f c past)
    (ok : Valid c) (cov : Sound c s) (owned : OwnedStore s) :
    ∃ t, dispatch sparse bs (Pop.frame s c) = some (Pop.frame t d) ∧ Valid d ∧
      Balance share f d (past ++ spend share f c) ∧
      Sound d (cut c.code c.stack t) ∧ OwnedStore (cut c.code c.stack t) := by
  have post := balanceStep law r slots pre b
  obtain ⟨t,change,g,h⟩ := advance r cov
  have good := preserve r ok
  obtain ⟨kept,sub⟩ := permit r pre post t h good
  exact ⟨t,g,good,post,kept,returnRegion (owned.advance (exactGuard cov).sorted change) sub⟩

theorem reclaimed (cov : Sound c s) (ok : Valid c) (own : OwnedStore s) :
    Sound c (reclaim s c.stack) ∧ OwnedStore (reclaim s c.stack) :=
  ⟨reclaimSafe cov ok,returnRegion own (Owner.subset (exactGuard cov).sorted _)⟩

theorem completeUsing {cut : Cut} {past}
    (permit : PermittedCut cut bs share f e.history)
    (law : Law share e.history f) (q : Path share bs c e)
    (slots : SlotsOK share c.stack) (b : Balance share f c past)
    (ok : Valid c) (cov : Sound c s) (owned : OwnedStore s) (stop : e.code = []) :
    ∃ n t, Sound e t ∧ OwnedStore t ∧ ∀ m ≥ n,
      loopWith cut bs (frame s c) m = some (frame t e) := by
  induction q generalizing s past with
  | nil =>
    refine ⟨0,s,cov,owned,fun m _ => ?_⟩
    cases m <;> simp [loopWith,Pop.frame,stop]
  | @cons c d e r valid rest ih =>
    obtain ⟨t,g,good,post,kept,ownedCut⟩ := Live.advanceCut permit law r rest.grows slots b ok cov owned
    obtain ⟨safe,own⟩ := Live.reclaimed kept good ownedCut
    obtain ⟨n,u,q,o,f⟩ := ih permit law valid post good safe own stop
    have more : c.code.isEmpty = false := by cases r <;> rfl
    refine ⟨n+1,u,q,o,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      have z : advanceWith cut bs (frame s c) = some (frame (reclaim (cut c.code c.stack t) d.stack) d) := by
        simp [Pop.advanceWith,g]; rfl
      rw [loopWith,show (frame s c).code.isEmpty = false from more]
      exact (by simpa [z] using f m (by omega))

theorem complete {sig terms ty past}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w e.history)
    (law : Law (shareAt sig ty) e.history f) (q : Path (shareAt sig ty) p.blocks c e)
    (slots : SlotsOK (shareAt sig ty) c.stack) (b : Balance (shareAt sig ty) f c past)
    (ok : Valid c) (cov : Sound c s) (owned : OwnedStore s) (stop : e.code = []) :
    ∃ n t, Sound e t ∧ OwnedStore t ∧ ∀ m ≥ n,
      loopWith (retire sig) p.blocks (frame s c) m = some (frame t e) :=
  completeUsing (cut := retire sig) (fun r pre post => permitted typed rec law r pre post)
    law q slots b ok cov owned stop

variable {sig : Yuta.Typing.Sig} {v : Value} {t : Yuta.Term.Expr}

def ResultOf (sig : Yuta.Typing.Sig) (p : Program) (s : Store) (v : Value) (t : Yuta.Term.Expr) :=
  ∃ a, Sound ⟨a,[⟨linear,v⟩],[]⟩ s ∧ Represents sig p (Arena.image (finish a v).arena) v t

-- Read directly from the actual sparse heap, including any unreachable rows.
theorem ResultOf.read {data} (h : ResultOf sig p s v t) (view : View sig t data) :
    Reads (Pop.image s) v data := by
  obtain ⟨a,cov,base⟩ := h
  let P := ReadsAt a [⟨linear,v⟩]
  have g := exactGuard cov
  have link : ∀ i b, P i → cell (Arena.image (finish a v).arena) i = some b →
      cell (Pop.image s) i = some b ∧ Holds P b.fields := by
    intro i b r hit
    obtain ⟨x,z,eq,fields⟩ := g.lookup i r
    change a[i]? = some x at eq
    simp only [cell,Arena.image,finish,List.getElem?_map,List.getElem?_take] at hit
    split at hit <;> simp [eq] at hit
    subst b
    exact ⟨by rw [atCell g.sorted,z]; rfl,fields⟩
  have lift : ∀ u ds, Reads (Arena.image (finish a v).arena) u ds →
      (∀ i, u = .ptr i → P i) → Reads (Pop.image s) u ds := by
    intro u ds r
    induction r using Reads.rec
      (motive_2 := fun xs ds _ => Holds P xs → ReadFields (Pop.image s) xs ds) with
    | pair hit k _ ih =>
      intro owns
      obtain ⟨z,h⟩ := link _ _ (owns _ rfl) hit
      exact .pair z k (ih h)
    | node hit k _ ih =>
      intro owns
      obtain ⟨z,h⟩ := link _ _ (owns _ rfl) hit
      exact .node z k (ih h)
    | nil => exact .nil
    | cons _ _ l r =>
      rename_i owns
      obtain ⟨x,xs⟩ := cons.mp owns
      exact .cons (l x) (r xs)
  exact lift v data (base.read view) fun i eq => .root (by simp [vals,eq])

def CorrectUsing (cut : Cut) (d : Surface.Kernel) (t : Yuta.Term.Expr) (r : Tree) : Prop :=
    let p := r.lower.program
    ∃ s v w nf,
      (∃ n, ∀ m ≥ n, evaluateWith cut p m = some (s,v)) ∧
      Sorted (limit v) s.rows ∧ OwnedStore s ∧
      ResultOf d.fams.sig p s v w ∧
      Yuta.Metatheory.Star (Generate.Entry d t) w ∧ Yuta.Metatheory.Star w nf ∧
      (∃ k, ∀ m ≥ k, Yuta.Term.computeAt m (Generate.Entry d t) = .ok nf)

abbrev Correct (d : Surface.Kernel) (t : Yuta.Term.Expr) (r : Tree) :=
  CorrectUsing (retire d.fams.sig) d t r

theorem checkedDerived {cut : Cut} {d t ty r} (gen : Prepared d t ty r)
    (policy : ∀ {a v y}, Ordered a → Derived d.fams.sig r a v y →
      ∃ share f, Law share a f ∧ Path share r.lower.program.blocks (start r.lower.program)
        ⟨a,[⟨linear,v⟩],[]⟩ ∧ PermittedCut cut r.lower.program.blocks share f a) :
    CorrectUsing cut d t r := by
  obtain ⟨a,v,w,nf,_,_,_,base,red,last,comp,tr,ev⟩ := Arena.detailed gen
  let init : Store := ⟨0,[]⟩
  have initOk : Sound (start r.lower.program) init :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Holds,start,vals]⟩
  have valid : Valid (start r.lower.program) := by simp [Valid,start,Ordered,Below,vals]
  have own : OwnedStore init := Pop.OwnedStore.empty
  have fin := invariant tr valid
  obtain ⟨share,f,law,path,permit⟩ := policy fin.1 ev
  obtain ⟨n,s,cov,o,done⟩ := completeUsing (past := []) permit law path
    (by simp [SlotsOK,start]) (by simp [Balance,issued,held,vals,start]) valid initOk own rfl
  have ord := (exactGuard cov).sorted
  have cap := leafSorted (s := ⟨s.next,pop (limit v) s.rows⟩) (ord.cut (limit v)) v
  refine ⟨reclaim s [⟨linear,v⟩],v,w,nf,⟨n,?_⟩,cap,returnRegion o (Owner.subset ord _),
    ⟨a,reclaimSafe cov fin,base⟩,red,last,comp⟩
  intro m ge
  unfold evaluateWith
  have eq := done m ge
  simp only [Pop.frame,init,start] at eq
  rw [eq]
  rfl

theorem checkedUsing {cut : Cut} {d t ty r} (gen : Prepared d t ty r)
    (policy : ∀ {a v}, Ordered a → Evidence d.fams.sig r.lower.program a v →
      ∃ share f, Law share a f ∧ Path share r.lower.program.blocks (start r.lower.program)
        ⟨a,[⟨linear,v⟩],[]⟩ ∧ PermittedCut cut r.lower.program.blocks share f a) :
    CorrectUsing cut d t r := by
  exact checkedDerived gen (fun ord ev => policy ord ev.evidence)

theorem checked {d t ty r} (gen : Prepared d t ty r) : Correct d t r := by
  apply checkedUsing gen
  rintro a v ord ⟨_,_,_,typed,rec,path⟩
  obtain ⟨f,law⟩ := derive ord rec
  exact ⟨_,f,law,path,fun r pre post => permitted typed rec law r pre post⟩

@[inline] def runUsing (policy : Tree → Cut) (d : Surface.Kernel) (t ty : Yuta.Term.Expr) (n : Nat) (passes := 1) :
    Option (Store × Value) := do
  let r ← Residual.compile d t ty passes
  evaluateWith (policy r) r.lower.program n

theorem CorrectUsing.result {cut : Cut} {d t r n s v}
    (correct : CorrectUsing cut d t r)
    (hit : evaluateWith cut r.lower.program n = some (s,v)) :
    OwnedStore s ∧ ∃ w nf, ResultOf d.fams.sig r.lower.program s v w ∧
      Yuta.Metatheory.Star (Generate.Entry d t) w ∧ Yuta.Metatheory.Star w nf ∧
      (∃ k, ∀ m ≥ k, Yuta.Term.computeAt m (Generate.Entry d t) = .ok nf) := by
  obtain ⟨_,_,w,nf,⟨k,done⟩,_,own,rep,red,last,norm⟩ := correct
  have eq := Pop.stable hit k
  rw [done (n+k) (by omega)] at eq
  cases eq
  exact ⟨own,w,nf,rep,red,last,norm⟩

theorem successUsing {policy : Tree → Cut} {d t ty n passes s v}
    (correct : ∀ {r}, Prepared d t ty r → CorrectUsing (policy r) d t r)
    (hit : runUsing policy d t ty n passes = some (s,v)) :
    OwnedStore s ∧ ∃ r w nf, Residual.compile d t ty passes = some r ∧
      ResultOf d.fams.sig r.lower.program s v w ∧
      Yuta.Metatheory.Star (Generate.Entry d t) w ∧ Yuta.Metatheory.Star w nf ∧
      (∃ k, ∀ m ≥ k, Yuta.Term.computeAt m (Generate.Entry d t) = .ok nf) := by
  unfold runUsing at hit
  cases g : Residual.compile d t ty passes with
  | none => simp [g] at hit
  | some r =>
    simp only [g] at hit
    obtain ⟨own,w,nf,result⟩ := (correct (Residual.prepared g)).result (n := n) hit
    exact ⟨own,r,w,nf,rfl,result⟩

theorem terminatesUsing {policy : Tree → Cut} {d : Surface.Kernel} {t ty : Yuta.Term.Expr}
    (correct : ∀ {r}, Prepared d t ty r → CorrectUsing (policy r) d t r) (passes : Nat) :
    (∃ s v n, ∀ m ≥ n, runUsing policy d t ty m passes = some (s,v)) ↔
      Yuta.Admission.Whole d.module.items ∧ d.accepts t ty = true := by
  rw [← Generate.accepted,← Residual.accepted d t ty passes]
  unfold runUsing
  cases g : Residual.compile d t ty passes with
  | none =>
    constructor
    · rintro ⟨s,v,n,all⟩
      exact (by simpa using all n (Nat.le_refl _))
    · intro h; contradiction
  | some r =>
    obtain ⟨s,v,_,_,⟨n,done⟩,_⟩ := correct (Residual.prepared g)
    exact ⟨fun _ => rfl,fun _ => ⟨s,v,n,done⟩⟩

def execute (d : Surface.Kernel) (t ty : Yuta.Term.Expr) (n : Nat) (passes := 1) :
    Option (Store × Value) :=
  runUsing (fun _ => retire d.fams.sig) d t ty n passes

theorem success {d t ty n passes s v} (hit : Live.execute d t ty n passes = some (s,v)) :
    OwnedStore s ∧ ∃ r w nf, Residual.compile d t ty passes = some r ∧
      ResultOf d.fams.sig r.lower.program s v w ∧
      Yuta.Metatheory.Star (Generate.Entry d t) w ∧ Yuta.Metatheory.Star w nf ∧
      (∃ k, ∀ m ≥ k, Yuta.Term.computeAt m (Generate.Entry d t) = .ok nf) :=
  Live.successUsing (policy := fun _ => retire d.fams.sig) (fun g => Live.checked g) hit

theorem terminates (d : Surface.Kernel) (t ty : Yuta.Term.Expr) (passes : Nat) :
    (∃ s v n, ∀ m ≥ n, Live.execute d t ty m passes = some (s,v)) ↔
      Yuta.Admission.Whole d.module.items ∧ d.accepts t ty = true :=
  Live.terminatesUsing (policy := fun _ => retire d.fams.sig) (fun g => Live.checked g) passes

#print axioms terminates

-- Arbitrary order, including the whole ownership footprint of a drop.
-- No executable enumeration of this footprint is assumed.
theorem batch {past} (b : Balance share f c past) (law : Law share a f)
    (ok : Valid c) (pre : c.history <+: a) (ids : List Nat)
    (used : ∀ j ∈ ids, j ∈ past) (cov : Sound c s) (own : OwnedStore s) :
    let t := ids.foldl release s
    Sound c t ∧ OwnedStore t ∧ ∀ j, Has t j ↔ j ∉ ids ∧ Has s j := by
  induction ids generalizing s with
  | nil => exact ⟨cov,own,by simp⟩
  | cons i ids ih =>
    have ord := (exactGuard cov).sorted
    have safe := (releaseIff (i := i) cov).mpr (dead b law ok pre (used i (by simp)))
    have next : OwnedStore (release s i) :=
      returnRegion own (fun _ h => ((hasAfter ord).mp h).2)
    obtain ⟨good,o,exactly⟩ := ih (fun j m => used j (by simp [m])) safe next
    refine ⟨good,o,fun j => ?_⟩
    rw [List.foldl_cons,exactly,hasAfter ord]
    simp [and_assoc,and_left_comm]

theorem consume {past} (r : Rule bs c d) (slots : SlotsOK share c.stack)
    (b : Balance share f c past) (law : Law share a f) (ok : Valid c)
    (pre : d.history <+: a) (cov : Sound d s) (own : OwnedStore s) :
    let t := (spend share f c).foldl release s
    Sound d t ∧ OwnedStore t ∧ ∀ j, Has t j ↔ j ∉ spend share f c ∧ Has s j :=
  batch (balanceStep law r slots pre b) law (preserve r ok) pre _
    (fun _ h => List.mem_append.mpr (.inr h)) cov own

theorem gone {key arms ops m xs sig} (code : c.code = .elim key arms :: ops)
    (stack : c.stack = ⟨m,.ptr i⟩::xs) (test : exclusive sig key = true)
    (ord : Sorted s.next s.rows) (ys : List Slot) :
    ¬ Has (reclaim (retire sig c.code c.stack s) ys) i := by
  simp only [code,stack,retire,test,ite_true]
  intro h
  have mem := Owner.subset (s := release s i) (removeSorted ord i) ys i h
  exact ((hasAfter ord).mp mem).1 rfl

#print axioms byOwnership
#print axioms immediate
#print axioms consume
#print axioms gone
#print axioms success
#print axioms ResultOf.read
end Arena.Live
