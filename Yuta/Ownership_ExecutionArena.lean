import Yuta.Ownership_ExecutionGenerate
import Yuta.Ownership_ExecutionCommonKernel
import Yuta.Ownership_AuthorityCore

/-! Execute the kernel's stack rules in an immutable arena.
No reference counts, pending releases, type tables or graph walks. -/
namespace Arena
open Yuta.Memory Yuta.Memory.Model
open YutaUsage (Grant)

variable {bs : Blocks} {c d e : Config} {a : History} {v : Value} {p : Program}

abbrev Row := Kind × List Slot

structure Storage (S : Type) where
  fresh : S → Nat
  push : S → Row → S
  get : S → Nat → Option Row

structure Frame (S : Type) where
  store : S
  stack : List Slot
  code : List Op

def build {S : Type} (opsS : Storage S) (a : S) (xs : List Slot) (ops : List Op) (k : Kind) (ms : List Grant) : Frame S :=
  let live := ms.filter Grant.live
  ⟨opsS.push a (k,paint live xs), ⟨linear,.ptr (opsS.fresh a)⟩ :: xs.drop live.length, ops⟩

end Arena

namespace CommonStep.Machine
open Yuta.Memory Yuta.Memory.Model Arena
open YutaUsage (Grant)
variable {S : Type}

def view (fs : List Slot) : Kind → Head Slot Nat
  | .fn m j => .fn m j fs
  | .pair => .pair fs
  | .node k tag => .node k tag fs

abbrev Inputs := Intro Grant Nat Unit

@[inline] def make (st : Storage S) (a : S) (xs : List Slot) (ops : List Op) :
    Inputs → Arena.Frame S :=
  let put := Arena.build st a xs ops
  introduce id (fun l r => [l,r]) (fun m j => put (.fn m j))
    (fun _ => put .pair) (fun k j => put (.node k j))

def openRow (a : S) (bs : Blocks) (op : Op) (ops : List Op) (rest : List Slot)
    (row : Row) : Option (Arena.Frame S) :=
  let h := view row.2 row.1
  let fail := fun (_ : Unit) => (none : Option (Arena.Frame S))
  let jump := fun (j : Nat) (xs : List Slot) => do
    let body ← bs[j]?
    some (⟨a,xs,body ++ ops⟩ : Arena.Frame S)
  match op with
  | .app => reduce (A := Nat × Nat) h (.app Grant.live (fun m =>
      match rest with
      | y::ys => some (⟨m,y.val⟩,ys)
      | [] => none) rest jump) fail
  | .split .. => reduce (A := Nat × Nat) h (.split rest (fun xs => some ⟨a,xs,ops⟩)) fail
  | .elim _ arms => reduce h (.elim arms rest fun _ _ arm xs => do
      let (j,_) ← arm
      jump j xs) fail
  | _ => none

-- Expand the shared rules only in proofs about concrete machine instructions.
namespace Rules
attribute [scoped simp] make CommonStep.introduce openRow view CommonStep.reduce
end Rules

end CommonStep.Machine

namespace Arena
open Yuta.Memory Yuta.Memory.Model
open YutaUsage (Grant)

variable {bs : Blocks} {c d e : Config} {a : History} {v : Value} {p : Program}

open CommonStep.Machine (make openRow)

-- In a checked program, split and call borrow the contents of the box.
def dispatch {S : Type} (opsS : Storage S) (bs : Blocks) (c : Frame S) : Option (Frame S) := do
  let ⟨a,xs,op::ops⟩ := c | return c
  match op with
  | .unit => return ⟨a,⟨linear,.unit⟩::xs,ops⟩
  | .swap =>
    let x::y::rest := xs | none
    return ⟨a,y::x::rest,ops⟩
  | .load i =>
    let x ← xs[i]?
    let rest := if x.mode == reuse then xs else xs.set i ⟨.index,tomb x.val⟩
    return ⟨a,⟨linear,x.val⟩::rest,ops⟩
  | .drop i => return ⟨a,xs.eraseIdx i,ops⟩
  | .bind m =>
    let x::rest := xs | none
    return ⟨a,⟨m,x.val⟩::rest,ops⟩
  | .closure m j ms => return make opsS a xs ops (.lam m j ms)
  | .pack l r => return make opsS a xs ops (.pack () l r)
  | .intro k j ms => return make opsS a xs ops (.intro k j ms)
  | .app | .split .. | .elim .. =>
    let ⟨_,.ptr i⟩::rest := xs | none
    openRow a bs op ops rest (← opsS.get a i)

def dense : Storage History := ⟨List.length,fun a x => a ++ [x],fun a i => a[i]?⟩

def tick (bs : Blocks) (c : Config) : Option Config :=
  (dispatch dense bs ⟨c.history,c.stack,c.code⟩).map fun f => ⟨f.store,f.stack,f.code⟩

theorem move_ne_reuse {m : Grant} (h : m.runtime = .once) : m ≠ .reuse := by
  rintro rfl
  cases h

open scoped CommonStep.Machine.Rules in
theorem tickRule (r : Rule bs c d) : tick bs c = some d := by
  cases r with
  | move h => simp [tick,dispatch,linear,reuse,move_ne_reuse h]
  | copy => simp [tick,dispatch,linear,reuse]
  | drop => simp [tick,dispatch,List.eraseIdx_append]
  | new b len _ =>
    cases b <;> simp [tick,dispatch,dense,build,← len,paint_append len]
  | openBox get use =>
    cases use <;> simp [tick,dispatch,dense, *]
  | _ => rfl

def start (p : Program) : Config := ⟨[],[],p.entry⟩
def runFor (bs : Blocks) (c : Config) : Nat → Option Config
  | 0 => some c
  | n+1 => (tick bs c).bind fun d => runFor bs d n

theorem complete (tr : Trace bs c d) (stop : d.code = []) :
    ∃ n, ∀ m ≥ n, runFor bs c m = some d := by
  induction tr with
  | @nil a =>
    refine ⟨0,fun m _ => ?_⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      have z : tick bs a = some a := by cases a; simp only at stop; subst_vars; rfl
      simpa [runFor,z] using ih
  | cons r _ ih =>
    obtain ⟨n,rest⟩ := ih stop
    refine ⟨n+1,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m => simpa [runFor,tickRule r] using rest m (by omega)

-- Ages are just allocation indices. A pointer in a new record is older.
def Below (xs : List Slot) (n : Nat) := ∀ j, Value.ptr j ∈ vals xs → j < n
def Ordered (a : History) := ∀ i k fs, a[i]? = some (k,fs) → Below fs i
def Valid (c : Config) := Ordered c.history ∧ Below c.stack c.history.length

@[simp] theorem belowCons {m x xs n} :
    Below (⟨m,x⟩::xs) n ↔ (∀ j, x = .ptr j → j < n) ∧ Below xs n := by
  simp [Below,vals,or_imp,forall_and]; grind

@[simp] theorem belowAppend {xs ys n} :
    Below (xs ++ ys) n ↔ Below xs n ∧ Below ys n := by
  simp [Below,vals,or_imp,forall_and]

theorem extend {k fs} (ord : Ordered a) (safe : Below fs a.length) :
    Ordered (a ++ [(k,fs)]) := by
  intro i t ys get
  by_cases lt : i < a.length
  · rw [List.getElem?_append_left lt] at get
    exact ord _ _ _ get
  · rw [List.getElem?_append_right (by omega)] at get
    cases h : i - a.length with
    | zero =>
      have eq : i = a.length := by omega
      simp [h] at get
      obtain ⟨rfl,rfl⟩ := get
      exact eq.symm ▸ safe
    | succ => simp [h] at get

theorem preserve (r : Rule bs c d) (ok : Valid c) : Valid d := by
  obtain ⟨ord,st⟩ := ok
  cases r with
  | new b len _ =>
    obtain ⟨left,right⟩ := belowAppend.mp st
    refine ⟨extend ord ?_,belowCons.mpr ⟨?_,?_⟩⟩
    · unfold Below; rw [paint_vals len]; exact left
    · intro j eq; cases eq; simp
    · intro j mem; simpa using Nat.lt_succ_of_lt (right j mem)
  | openBox get use =>
    have fields := ord _ _ _ get
    have atMost := (List.getElem?_eq_some_iff.mp get).choose
    have bounds := fun j mem => Nat.lt_trans (fields j mem) atMost
    cases use <;> refine ⟨ord,?_⟩ <;> simp at st ⊢ <;> grind [Below]
  | move =>
    refine ⟨ord,?_⟩
    simp at st ⊢
    refine ⟨st.2.1,st.1,?_,st.2.2⟩
    intro j eq; cases ‹Value› <;> contradiction
  | swap => refine ⟨ord,?_⟩; simp [Below,vals] at st ⊢; grind
  | _ => refine ⟨ord,?_⟩; simp at st ⊢ <;> grind

theorem invariant (tr : Trace bs c d) (ok : Valid c) : Valid d := by
  induction tr with
  | nil => exact ok
  | cons r _ ih => exact ih (preserve r ok)

-- A single result pointer is enough. Nothing scans its descendants.
def limit : Value → Nat
  | .ptr i => i+1
  | _ => 0

structure Result where
  arena : History
  value : Value

def finish (a : History) (v : Value) : Result := ⟨a.take (limit v),v⟩

def evaluate (p : Program) (fuel : Nat) : Option Result := do
  let ⟨a,[x],[]⟩ ← runFor p.blocks (start p) fuel | none
  return finish a x.val

theorem orderedTake (ok : Ordered a) (k : Nat) : Ordered (a.take k) := by
  intro i t fs hit
  rw [List.getElem?_take] at hit
  split at hit
  · exact ok _ _ _ hit
  · contradiction

theorem resultBound (ok : Below [⟨linear,v⟩] a.length) :
    ∀ i, v = .ptr i → i < (finish a v).arena.length := by
  rintro i rfl
  have := ok i (by simp [vals]); simp [finish,limit]; omega

-- Only this proof model mentions regions or rights. Logical depth is age.
namespace Rights
open AutoRegion AutoRegion.Authority Research.Ownership
open AutoRegion.Authority.Ledger

def ref (i : Nat) : Regions.Ref := ⟨i,0⟩
def child : Value → Option Regions.Ref
  | .ptr i => some (ref i)
  | _ => none

def graph (a : History) : Regions.Heap := fun q =>
  if q.slot = 0 then a[q.depth]?.map fun x => ⟨q.depth,(vals x.2).filterMap child⟩
  else none

theorem present (lt : i < a.length) : Regions.Present (graph a) (ref i) := by
  simp [Regions.Present,graph,ref,List.getElem?_eq_getElem lt]

theorem sound (ok : Ordered a) : Regions.OK (graph a) := by
  intro p node e q mem
  unfold graph at e
  split at e
  · cases h : a[p.depth]? with
    | none => simp [h] at e
    | some pair =>
      obtain ⟨k,fs⟩ := pair
      simp only [h,Option.map_some,Option.some.injEq] at e
      subst node
      obtain ⟨v,member,eq⟩ := List.mem_filterMap.mp mem
      cases v with
      | unit | moved => contradiction
      | ptr i =>
        cases eq
        have lt := ok _ _ _ h i member
        exact ⟨Nat.le_of_lt lt,present (Nat.lt_trans lt (List.getElem?_eq_some_iff.mp h).choose)⟩
  · contradiction

-- Local ownership is one ticket per allocated address, regardless of aliases.
def memory (a : History) : Research.Ownership.Heap :=
  fun i => ⟨0, if i < a.length then some i else none⟩

def suffix (a : History) (k i : Nat) := k ≤ i ∧ i < a.length
instance (a : History) (k : Nat) : DecidablePred (suffix a k) :=
  fun i => inferInstanceAs (Decidable (k ≤ i ∧ i < a.length))

theorem trim (ok : Ordered a) (k : Nat) (roots : Regions.Ref → Prop)
    (inside : ∀ p, roots p → p.slot = 0 ∧ p.depth < a.length ∧ p.depth < k) :
    Research.Ownership.Valid (retire (memory a) (suffix a k))
      (returnAll (active (memory a)) (suffix a k)) noneHeld ∧
    Regions.OK (graph (a.take k)) ∧ Same roots (graph a) (graph (a.take k)) := by
  let B := suffix a k
  have own : Research.Ownership.Valid (memory a) (active (memory a)) noneHeld :=
    fun _ => .inr ⟨rfl,rfl⟩
  have occ : ∀ i, B i → ∃ g, active (memory a) i = some g :=
    fun i h => ⟨0,by simp [memory,active,h.2]⟩
  have live : ∀ p, roots p → Regions.Present (graph a) p := by
    rintro ⟨i,j⟩ hp
    obtain ⟨eq,lt,_⟩ := inside _ hp
    dsimp at eq
    subst j
    exact present lt
  have cut : graph (a.take k) = erase (graph a) (fun q => B q.depth) := by
    funext q
    simp only [graph,erase,B,suffix,List.getElem?_take]
    by_cases x : q.depth < k
    · simp [x,Nat.not_le.mpr x]
    · by_cases y : q.depth < a.length
      · simp [x,y,Nat.le_of_not_gt x]
      · simp [x,y]
  rw [cut]
  apply (fullReleaseIff (fun q => q.depth) own occ (sound ok) live).mpr
  refine ⟨occ,?_,fun p hp bad => (Nat.not_le.mpr (inside p hp).2.2) bad.1⟩
  intro p node e keep q mem hit
  have lt : p.depth < a.length := by
    apply Classical.byContradiction; intro bad
    simp [graph,List.getElem?_eq_none (Nat.le_of_not_gt bad)] at e
  exact keep ⟨Nat.le_trans hit.1 ((sound ok) _ _ e _ mem).1,lt⟩

def outputs (v : Value) : Regions.Ref → Prop := fun q => ∃ i, v = .ptr i ∧ q = ref i

def SafeReturn (a : History) (v : Value) :=
  let B := suffix a (limit v)
  Research.Ownership.Valid (retire (memory a) B) (returnAll (active (memory a)) B) noneHeld ∧
  Regions.OK (graph (finish a v).arena) ∧ Same (outputs v) (graph a) (graph (finish a v).arena)

theorem safeReturn (ok : Ordered a) (out : Below [⟨linear,v⟩] a.length) : SafeReturn a v := by
  apply trim ok (limit v) (outputs v)
  rintro _ ⟨i,rfl,rfl⟩
  exact ⟨rfl,out i (by simp [vals]),Nat.lt_succ_self i⟩

-- When the caller has finished reading the result the whole region is returned.
theorem close (ok : Ordered a) :
    Research.Ownership.Valid (retire (memory a) (suffix a 0)) noneHeld noneHeld := by
  have z := (trim ok 0 (fun _ => False) (by simp)).1
  have eq : returnAll (active (memory a)) (suffix a 0) = noneHeld := by
    funext i
    by_cases lt : i < a.length <;> simp [returnAll,suffix,active,memory,noneHeld,lt]
  rwa [eq] at z

end Rights

-- A proof-only embedding into the existing readback relation.
def image (a : History) : Heap := a.map fun x => some ⟨x.1,x.2,none⟩

theorem lookup {i k fs} (get : a[i]? = some (k,fs)) :
    cell (image a) i = some ⟨k,fs,none⟩ := by simp [cell,image,get]

theorem representation {sig terms ty w t}
    (typed : TypedWorld sig w terms ty) (says : Says terms v t)
    (rec : Records (shareAt sig ty) p w a) (ord : Ordered a)
    (out : Below [⟨linear,v⟩] a.length) :
    Represents sig p (image (finish a v).arena) v t := by
  let xs := (finish a v).arena
  have live : ∀ i, i < xs.length → ∃ b, cell (image xs) i = some b := by
    intro i lt
    have e := List.getElem?_eq_getElem (l := xs) lt
    exact ⟨_,lookup e⟩
  refine ⟨terms,ty,⟨w,typed,?_⟩,says,?_⟩
  · intro i b hit
    simp only [cell,image,List.getElem?_map,finish,List.getElem?_take] at hit
    split at hit
    · cases h : a[i]? with
      | none => simp [h] at hit
      | some x =>
        obtain ⟨k,fs⟩ := x
        simp [h] at hit
        subst b
        obtain ⟨o,g,sh,eq,_⟩ := rec _ _ _ h
        exact ⟨o,g,sh,eq⟩
    · contradiction
  · intro i mem
    rcases List.mem_append.mp mem with root|edge
    · exact live i (resultBound out i (List.mem_singleton.mp root).symm)
    · obtain ⟨box,hb,mem⟩ := List.mem_flatMap.mp edge
      obtain ⟨⟨k,fs⟩,memBox,rfl⟩ := List.mem_map.mp hb
      obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp memBox
      exact live i (Nat.lt_trans (orderedTake ord _ j k fs get i mem)
        (List.getElem?_eq_some_iff.mp get).choose)

-- Specialize the existing backend simulation, retaining its typed Path.
theorem simulate {r world share} (ev : Eval share [] [] r world [] v) :
    let p := r.lower.program
    ∃ a, Records share p world a ∧
      Path share p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩ := by
  let p := r.lower.program
  have win : Window p [] (r.lower.code [] []).2 := fun _ _ _ => rfl
  obtain ⟨a,ys,rel,_,fix,_,path⟩ := ev.simulate p [] [] win [] [] []
    ⟨rfl,by simp [Records]⟩ ⟨.nil,by simp⟩ (by simp [SlotsOK])
  have eq := List.length_eq_zero_iff.mp fix.size
  subst ys
  rw [List.append_nil] at path
  exact ⟨a,rel.records,path⟩

open Yuta.Term Yuta.Metatheory Yuta.Admission Generate

theorem input {d : Surface.Kernel} {t ty} (ok : d.accepts t ty = true)
    (whole : Whole d.module.items) : Checked d.fams (Entry d t) :=
  (atCut ok whole .refl).1

def Prepared (d : Surface.Kernel) (t ty : Expr) (r : Tree) :=
  Whole d.module.items ∧ d.accepts t ty = true ∧
    ∃ e u, Star (Entry d t) e ∧ Paid (Yuta.Typing.flat d.fams.sig) [] e r u

theorem prepared {d t ty r} (gen : generate d t ty = some r) : Prepared d t ty r := by
  obtain ⟨whole,ok,u,_,paid⟩ := generates.mp gen
  exact ⟨whole,ok,_,u,.refl,paid⟩

-- Preserve the logical types and slot permissions before forgetting them
-- in Trace. The same execution witnesses both correctness and ownership.
def Evidence (sig : Yuta.Typing.Sig) (p : Program) (a : History) (v : Value) :=
  ∃ world terms ty, TypedWorld sig world terms ty ∧
    Records (shareAt sig ty) p world a ∧
    Path (shareAt sig ty) p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩

-- Keep the source-side evaluation and its dependent type witnesses for
-- clients that need more than the lowered Path.
def Derived (sig : Yuta.Typing.Sig) (r : Tree) (a : History) (v : Value) (y : Expr) :=
  ∃ b : Book, SoundBook sig b ∧ Points b v y ∧
    Eval (shareAt sig b.ty) [] [] r b.objs [] v ∧
    Records (shareAt sig b.ty) r.lower.program b.objs a ∧
    Path (shareAt sig b.ty) r.lower.program.blocks (start r.lower.program) ⟨a,[⟨linear,v⟩],[]⟩

theorem Derived.evidence {sig r a v y} (ev : Derived sig r a v y) :
    Evidence sig r.lower.program a v := by
  obtain ⟨_,book,_,_,rec,path⟩ := ev
  exact ⟨_,_,_,book.typed,rec,path⟩

def CorrectFor (extra : History → Value → Expr → Prop) (d : Surface.Kernel) (t : Yuta.Term.Expr) (r : Tree) : Prop :=
    let p := r.lower.program
    ∃ a v w nf,
      (∃ n, ∀ m ≥ n, evaluate p m = some (finish a v)) ∧
      Rights.SafeReturn a v ∧ Ordered (finish a v).arena ∧
      Represents d.fams.sig p (image (finish a v).arena) v w ∧
      Star (Entry d t) w ∧ Star w nf ∧
      (∃ k, ∀ m ≥ k, computeAt m (Entry d t) = .ok nf) ∧
      Finishes p a v ∧ extra a v w

abbrev Correct (d : Surface.Kernel) (t : Yuta.Term.Expr) (r : Tree) :=
  CorrectFor (fun a v _ => Evidence d.fams.sig r.lower.program a v) d t r

theorem detailed {d t ty r} (gen : Prepared d t ty r) :
    CorrectFor (Derived d.fams.sig r) d t r := by
  obtain ⟨whole,ok,e,u,path0,paid⟩ := gen
  have ck := (atCut ok whole path0).1
  obtain ⟨_,typed⟩ := (input ok whole).has
  have sn := d.log.tabled.table.2.ready.strong .nil typed
  obtain ⟨_,typedE⟩ := ck.has
  have snE := d.log.tabled.table.2.ready.strong .nil typedE
  let b : Book := ⟨[],Expr.var,Expr.var⟩
  have task : Task d.fams e := (fullEval d.log.tabled snE).1
  obtain ⟨c,v,w,_,sound,red,pt,future⟩ :=
    task (σ := Expr.var) (b := b) (r := []) (by simp [idRun]) paid
      (by intro i x h; simp at h)
      ⟨rfl,fun i hit => by rw [paid.scoped i (Nat.zero_le _)] at hit; contradiction⟩
      (by simp [SoundBook,b]) ck
  obtain ⟨a,records,path⟩ := simulate (future _ _ (.refl _))
  have tr := path.trace
  obtain ⟨ord,out⟩ := invariant tr (by simp [Valid,start,Ordered,Below,vals])
  obtain ⟨n,done⟩ := complete tr rfl
  obtain ⟨k,nf,f⟩ := Compute.ends sn
  obtain ⟨toNF,normal⟩ := Compute.correct (f k (Nat.le_refl _))
  exact ⟨a,v,w,nf,⟨n,fun m ge => by simp [evaluate,done m ge]⟩,
    Rights.safeReturn ord out,orderedTake ord _,representation sound.typed pt.1 records ord out,
    path0.trans red,Surface.Machine.meets (path0.trans red) toNF normal,⟨k,f⟩,tr,c,sound,pt,
    future _ _ (.refl _),records,path⟩

theorem checkedFrom {d t ty r} (gen : Prepared d t ty r) :
    Correct d t r := by
  obtain ⟨a,v,w,nf,run,rights,ord,rep,red,meet,norm,tr,ev⟩ := detailed gen
  exact ⟨a,v,w,nf,run,rights,ord,rep,red,meet,norm,tr,ev.evidence⟩

theorem checked {d t ty r} (gen : generate d t ty = some r) :
    Correct d t r := checkedFrom (prepared gen)
#print axioms checked
#print axioms Rights.close
end Arena
