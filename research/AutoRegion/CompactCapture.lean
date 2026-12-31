import MinimalSlots

/-! Dense closure conversion. Only the proof bridge inspects Code. The algebra itself builds callable bodies and free slots together. -/
namespace AutoRegion.CompactCapture
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine AutoRegion.Joint Joint.Closure MinimalSlots
open Native.Closure (Fn Layer)
abbrev Frame := List Ptr
abbrev Index := Nat → Nat
def up (r : Index) : Index
  | 0 => 0
  | i+1 => r i + 1
def get (g : Frame) (i : Nat) := g[i]?.getD none
def select (xs : List Nat) (r : Index) (g : Frame) := xs.map fun i => get g (r i)
def dense (xs : List Nat) : Index := fun i => xs.idxOf i

structure Piece where
  uses : List Nat
  make : Index → Fn

def names (b : Piece) := (dropLocal b.uses).eraseDups

def lambda (b : Piece) : Piece :=
  ⟨dropLocal b.uses, fun r =>
    let xs := names b
    let body := b.make (up (dense xs))
    .mk fun g => .close (select xs r g) body⟩

def app (a b : Piece) : Piece :=
  ⟨a.uses ++ b.uses,fun r => ops.call (a.make r) (b.make r)⟩

def algebra : Native.Ops Piece where
  empty := ⟨[], fun _ => ops.empty⟩
  var i := ⟨[i],fun r => ops.var (r i)⟩
  fn := lambda
  beta b x := app (lambda b) x
  call := app
  pair l k a b := ⟨a.uses ++ b.uses,fun r => ops.pair l k (a.make r) (b.make r)⟩
  split a b := ⟨a.uses ++ dropLocal (dropLocal b.uses),
    fun r => ops.split (a.make r) (b.make (up (up r)))⟩
  node k i xs := ⟨(xs.map Piece.uses).flatten,fun r => ops.node k i (xs.map (·.make r))⟩
  elim rs bs x := ⟨(bs.map Piece.uses).flatten ++ x.uses,
    fun r => ops.elim rs (bs.map (·.make r)) (x.make r)⟩

noncomputable def fold : Code → Piece
  | .absent => algebra.empty
  | .slot i => algebra.var i
  | .fn b => algebra.fn (fold b)
  | .call f x => algebra.call (fold f) (fold x)
  | .pair l k a b => algebra.pair l k (fold a) (fold b)
  | .split a b => algebra.split (fold a) (fold b)
  | .node k i xs => algebra.node k i (xs.map fold)
  | .elim rs bs x => algebra.elim rs (bs.map fold) (fold x)

theorem uses (c : Code) : (fold c).uses = support c := by
  induction c using Code.rec (motive_2 := fun cs => (cs.map fold).map Piece.uses = cs.map support)
  all_goals simp_all only [fold,support,algebra,lambda,app,List.map_cons,List.map_nil]

variable {d : Yuta.Typing.Sig} {s : Scope} {t : Expr}

theorem rules {l c} (h : Emits d s l t c) :
    Generates algebra d s l t (fold c) := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ =>
      GeneratesFields algebra d s l k fs xs (cs.map fold)) with
  | slot =>
    dsimp only [Native.instructions]
    rw [apply_ite fold,fold,fold]
    exact .slot
  | univ => simp only [Native.instructions,fold]; exact .univ
  | pi => simp only [Native.instructions,fold]; exact .pi
  | sigma => simp only [Native.instructions,fold]; exact .sigma
  | fam => simp only [Native.instructions,fold]; exact .fam
  | lam _ b => simp only [Native.instructions,fold]; exact .lam b
  | redex _ _ b x =>
    simp only [Native.instructions,fold]
    rw [apply_ite fold,fold]
    exact .redex b x
  | app no j _ _ u v =>
    simp only [Native.instructions,fold]
    rw [apply_ite fold,fold]
    exact .app no j u v
  | pack j _ _ x y =>
    simp only [Native.instructions,fold]
    rw [apply_ite fold,apply_ite fold,fold]
    exact .pack j x y
  | unpack j _ _ x e => simp only [Native.instructions,fold]; exact .unpack j x e
  | node found tag _ xs => simp only [Native.instructions,fold]; exact .node found tag xs
  | elim len _ _ bs x =>
    simp only [Native.instructions,fold]
    refine .elim (by rw [List.length_map,len]) ?_ x
    intro i b c hb hc
    rw [List.getElem?_map] at hc
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact bs i _ _ hb e
  | nil => exact .nil
  | empty => exact .empty
  | cons _ _ x xs =>
    simp only [Native.instructions,List.map_cons]
    rw [apply_ite fold,fold]
    exact .cons x xs

def Reads (xs : List Nat) (g h : Frame) (r : Index) :=
  ∀ i ∈ xs, get g i = get h (r i)

section
variable {g h : Frame} {xs ys : List Nat} {r : Index}
theorem parts : Reads (xs ++ ys) g h r ↔ Reads xs g h r ∧ Reads ys g h r := by
  simp [Reads]; grind

theorem bind (a : Ptr) (e : Reads (dropLocal xs) g h r) :
    Reads xs (a::g) (a::h) (up r) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact e i (List.mem_filterMap.mpr ⟨i+1,hi,rfl⟩)

theorem localRead (e : Reads (dropLocal xs) g h r) :
    Reads (dropLocal xs) g (select (dropLocal xs).eraseDups r h)
      (dense (dropLocal xs).eraseDups) := by
  intro i hi
  have lt := List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr hi)
  rw [e i hi]
  unfold select dense
  unfold get
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

theorem below (e : Joint.Below h n) : Joint.Below (select xs r h) n := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  unfold get
  cases q : h[r i]? with
  | none => exact Nat.zero_le _
  | some x => exact e x (List.mem_of_getElem? q)

/- Structural simulation, including bodies under every future argument.
The environment obligation on close is conditional on the incoming region. -/
end
mutual
inductive SimLayer : Frame → Frame → Layer Fn → Layer Fn → Prop where
  | ret : SimLayer g h (.ret p) (.ret p)
  | close {b c : Fn} (safe : ∀ n, Joint.Below h n → Joint.Below k n)
      (body : ∀ a : Ptr, SimLayer (a::g) (a::k) (b.apply (a::g)) (c.apply (a::k))) :
      SimLayer g h (.close g b) (.close k c)
  | call {a b u v : Fn} (f : SimLayer g h (a.apply g) (b.apply h))
      (x : SimLayer g h (u.apply g) (v.apply h)) : SimLayer g h (.call a u) (.call b v)
  | pair {a b u v : Fn} (x : SimLayer g h (a.apply g) (b.apply h))
      (y : SimLayer g h (u.apply g) (v.apply h)) : SimLayer g h (.pair l j a u) (.pair l j b v)
  | split {a b u v : Fn} (x : SimLayer g h (a.apply g) (b.apply h))
      (y : ∀ i j, SimLayer (i::j::g) (i::j::h) (u.apply (i::j::g)) (v.apply (i::j::h))) :
      SimLayer g h (.split a u) (.split b v)
  | node (fs : SimList g h as bs) : SimLayer g h (.node k i as) (.node k i bs)
  | elim {a b : Fn} (arms : SimList g h as bs) (x : SimLayer g h (a.apply g) (b.apply h)) :
      SimLayer g h (.elim rs as a) (.elim rs bs b)
inductive SimList : Frame → Frame → List Fn → List Fn → Prop where
  | nil : SimList g h [] []
  | cons {a b : Fn} (head : SimLayer g h (a.apply g) (b.apply h)) (tail : SimList g h as bs) :
      SimList g h (a::as) (b::bs)
end


noncomputable def refFn (c : Code) := MinimalSlots.build some c
theorem upId : liftL some = some := by funext i; cases i <;> rfl

theorem simulation (c : Code) : ∀ g h r, Reads (fold c).uses g h r →
    SimLayer g h ((refFn c).apply g) (((fold c).make r).apply h) := by
  induction c using Code.rec (motive_2 := fun cs => ∀ g h r,
    Reads ((cs.map fold).map Piece.uses).flatten g h r →
    SimList g h (cs.map refFn) ((cs.map fold).map (·.make r)))
  case nil => intros; exact .nil
  case cons head tail i j g h r e =>
    simp only [List.map_cons,List.flatten_cons,parts] at e
    exact .cons (i _ _ _ e.1) (j _ _ _ e.2)
  all_goals intro g h r e
  all_goals simp only [refFn,MinimalSlots.build,upId,fold,algebra,app,lambda,
    parts] at e ⊢
  case absent => exact .ret
  case slot i =>
    change SimLayer g h (.ret (get g i)) (.ret (get h (r i)))
    rw [e i (by simp)]
    exact .ret
  case fn b ih => exact .close (fun _ => below) (fun a => ih _ _ _ (bind a (localRead e)))
  case call i j => exact .call (i _ _ _ e.1) (j _ _ _ e.2)
  case pair i j => exact .pair (i _ _ _ e.1) (j _ _ _ e.2)
  case split i j => exact .split (i _ _ _ e.1) (fun a b => j _ _ _ (bind a (bind b e.2)))
  case node i => exact .node (i _ _ _ e)
  case elim i j => exact .elim (i _ _ _ e.1) (j _ _ _ e.2)

/-- Any direct implementation of the rules inherits this result. -/
theorem certified {D : Fams} {S : Scope} (q : Issued D S t) {p : Piece}
    (issued : Generates algebra D.sig S (S.names.map (·.live)) t p) (g : Frame) :
    p.uses.eraseDups = liveSlots q ∧
    SimLayer g g ((atRen q .same).apply g) ((p.make id).apply g) := by
  obtain rfl := issued.unique (rules (q.output.emits _))
  constructor
  · rw [uses]; rfl
  · unfold atRen
    rw [fixedBuild]
    exact simulation _ g g id (fun _ _ => rfl)

theorem closedPush {H : Closure.Heap} {k : Frame} {b : Fn}
    (closed : ClosedHeap H) (safe : Joint.Below k H.size) :
    ClosedHeap (H.push (.fn k b)) := by
  intro i c hit
  rw [Array.getElem?_push] at hit
  have small : Joint.Below c.children H.size := by
    split at hit
    · cases hit; exact safe
    · exact closed hit
  intro p hp
  rw [Array.size_push]
  exact Nat.le_succ_of_le (small p hp)

open Research.Ownership (Valid Trace Rights traceValid)

/-- Borrow existing addresses in the shared region. The new cell gets
one fresh ticket, and every old ticket and payload is preserved. -/
theorem allocate {g h k : Frame} {a b : Fn} {H : Closure.Heap}
    {m : Research.Ownership.Heap} {localRights frame : Rights}
    (step : SimLayer g h (.close g a) (.close k b))
    (closed : ClosedHeap H) (env : Joint.Below h H.size)
    (back : BackedSize H.size m) (ok : Valid m localRights frame) :
    let out := H.push (.fn k b)
    ClosedHeap out ∧ Joint.Below k H.size ∧
    ∃ m' next, Trace m localRights m' next ∧ Valid m' next frame ∧
      BackedSize out.size m' ∧ OwnRange H.size out.size next ∧
      ∀ i, i < H.size → m' i = m i ∧ next i = localRights i := by
  cases step with
  | close safe _ =>
    have inside := safe _ env
    obtain ⟨m',next,tr,rep,ticket,kept⟩ := allocateRange (Nat.le_succ H.size) back ok
    refine ⟨closedPush closed inside,inside,m',next,tr,(traceValid tr ok).1,?_,?_,kept⟩
    · simpa using rep
    · simpa using ticket


/- The existing Native.Emit quantifies over five concrete target types.
Use its closure carrier as a build-time pair of indices and a callable
builder. No Code is constructed by the direct path. -/
def Same (xs : List Nat) (r u : Index) := ∀ i ∈ xs, r i = u i
theorem both {xs ys r u} : Same (xs ++ ys) r u ↔ Same xs r u ∧ Same ys r u := by
  simp [Same]; grind
theorem shift {xs r u} (e : Same (dropLocal xs) r u) : Same xs (up r) (up u) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact congrArg Nat.succ (e i (List.mem_filterMap.mpr ⟨i+1,hi,rfl⟩))

theorem stable (c : Code) : ∀ r u, Same (fold c).uses r u → (fold c).make r = (fold c).make u := by
  induction c using Code.rec (motive_2 := fun cs => ∀ r u,
    Same ((cs.map fold).map Piece.uses).flatten r u →
    (cs.map fold).map (·.make r) = (cs.map fold).map (·.make u))
  case nil => intros; rfl
  case cons a b i j r u e =>
    simp only [List.map_cons,List.flatten_cons,both] at e
    simp only [List.map_cons,i _ _ e.1,j _ _ e.2]
  all_goals intro r u e
  all_goals simp only [fold,algebra,lambda,app,both] at e ⊢
  case slot i => rw [e i (by simp)]
  case fn b ih =>
    congr 1
    funext g
    have eq : select (names (fold b)) r g = select (names (fold b)) u g := by
      apply List.map_congr_left
      intro i hi
      rw [e i (List.mem_eraseDups.mp hi)]
    rw [eq]
  case call i j => rw [i _ _ e.1,j _ _ e.2]
  case pair i j => rw [i _ _ e.1,j _ _ e.2]
  case split i j => rw [i _ _ e.1,j _ _ (shift (shift e.2))]
  case node i => rw [i _ _ e]
  case elim i j => rw [i _ _ e.1,j _ _ e.2]

def encode (p : Piece) : Fn :=
  .mk fun _ => .close (p.uses.map some) (.mk fun slots =>
    .close [] (p.make fun i => (get slots (dense p.uses i)).getD 0))

def decode (f : Fn) : Piece :=
  match f.apply [] with
  | .close xs k =>
    let is := xs.map (·.getD 0)
    ⟨is,fun r => match k.apply (is.map fun i => some (r i)) with
      | .close _ b => b
      | _ => ops.empty⟩
  | _ => algebra.empty

theorem roundtrip (c : Code) : decode (encode (fold c)) = fold c := by
  simp only [decode,encode,Fn.apply,List.map_map,Function.comp_def,Option.getD_some]
  have eq : ∀ r : Index, (fold c).make (fun i =>
      (get ((fold c).uses.map fun j => some (r j)) (dense (fold c).uses i)).getD 0) =
      (fold c).make r := by
    intro r
    apply stable
    intro i hi
    have lt := List.idxOf_lt_length_iff.mpr hi
    simp only [get,dense,List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
    rfl
  simp [eq]


def wrapFn (b : Fn) := encode (lambda (decode b))
def wrapCall (f x : Fn) := encode (app (decode f) (decode x))
def adapter : Native.Ops Fn where
  empty := encode algebra.empty
  var i := encode (algebra.var i)
  fn := wrapFn
  beta b x := wrapCall (wrapFn b) x
  call := wrapCall
  pair l k a b := encode (algebra.pair l k (decode a) (decode b))
  split a b := encode (algebra.split (decode a) (decode b))
  node k i xs := encode (algebra.node k i (xs.map decode))
  elim rs bs x := encode (algebra.elim rs (bs.map decode) (decode x))

private theorem callEq (a b : Code) :
    Native.model adapter (.call a b) = wrapCall (Native.model adapter a) (Native.model adapter b) := by
  cases a <;> simp only [Native.model] <;> rfl

theorem bridge (c : Code) : decode (Native.model adapter c) = fold c := by
  induction c using Code.rec (motive_2 := fun cs =>
    (cs.map (Native.model adapter)).map decode = cs.map fold)
  case nil => rfl
  case cons i j => simp only [List.map_cons,i,j]
  all_goals
    refine Eq.trans ?_ (roundtrip _)
    try rw [callEq]
    simp_all only [Native.model,adapter,wrapCall,wrapFn,fold]
    <;> rfl

def directPiece {D : Fams} {S : Scope} (q : Issued D S t) : Piece :=
  decode (q.output.build (S.names.map (·.live)) .same (k := .closure) adapter)

theorem directRules {D : Fams} {S : Scope} (q : Issued D S t) :
    Generates algebra D.sig S (S.names.map (·.live)) t (directPiece q) := by
  unfold directPiece
  rw [q.output.correct,Code.rename_same,bridge]
  exact rules (q.output.emits _)


def compileDirect {D : Fams} {S : Scope} (q : Issued D S t) : Fn :=
  (directPiece q).make id

theorem correct {D : Fams} {S : Scope} (q : Issued D S t) (g : Frame) :
    (directPiece q).uses.eraseDups = liveSlots q ∧
    SimLayer g g ((atRen q .same).apply g) ((compileDirect q).apply g) :=
  certified q (directRules q) g

/-- Minimal among projections of source positions that preserve all
syntactic free reads on arbitrary frames. Aliases may share addresses. -/
theorem least (p : Piece) (xs : List Nat) :
    (∀ g h, select xs id g = select xs id h → Reads (dropLocal p.uses) g h id) ↔
      ∀ i ∈ names p, i ∈ xs := by
  constructor
  · intro enough i hi
    apply Classical.byContradiction
    intro missing
    let g : Frame := List.replicate i none ++ [some 0]
    have eq : select xs id g = select xs id [] := by
      apply List.map_congr_left
      intro j hj
      have ne : j ≠ i := by intro e; exact missing (e ▸ hj)
      by_cases lt : j < i
      · simp [get,g,List.getElem?_append_left,lt]
      · have out : g.length ≤ j := by simp [g]; omega
        simp [get,List.getElem?_eq_none out]
    have bad := enough g [] eq i (List.mem_eraseDups.mp hi)
    simp [get,g] at bad
  · intro subset g h eq i hi
    exact List.map_inj_left.mp eq i (subset i (List.mem_eraseDups.mpr hi))

namespace Tests
private def trial (i : Nat) : Option (Frame × Ptr) := do
  let d ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let ty := Expr.fam "B" []
  let m := YutaUsage.Mode.pass .reuse
  let t := Expr.lam .once m ty (.lam .once m ty (.lam .once m ty (.var i)))
  let q ← (Direct.issue d.log.tabled.table.2.ready .empty (d.entry t)).toOption
  let .close g f := (compileDirect q).apply [] | none
  let .close h b := f.apply (some 11 :: g) | none
  let .close k c := b.apply (some 22 :: h) | none
  let .ret x := c.apply (some 33 :: k) | none
  return (k,x)

#guard trial 0 == some ([],some 33)
#guard trial 1 == some ([some 22],some 22)
#guard trial 2 == some ([some 11],some 11)
#guard (trial 3).isNone
end Tests


theorem saves (p : Piece) (r : Index) (g : Frame) (H : Closure.Heap) :
    layer g ((lambda p).make r) H =
      .finish (.ok (some H.size,H.push (.fn (select (names p) r g)
        (p.make (up (dense (names p))))))) := by
  rfl

private theorem uniqueNames (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact .nil
  | cons a xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,uniqueNames _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A capture records every required source position once. -/
theorem exactSize (p : Piece) (r : Index) (g : Frame) :
    (select (names p) r g).length = (names p).length ∧ (names p).Nodup := by
  exact ⟨List.length_map _,uniqueNames _⟩

#guard names (algebra.pair true true (algebra.var 1) (algebra.var 1)) == [0]
#guard select (names (algebra.pair true true (algebra.var 1) (algebra.var 2)))
  id [some 7,some 7] == [some 7,some 7]
#guard match (lambda (algebra.var 3)).make id |>.apply [some 8,some 9,some 10] with
  | .close [some 10] b => match b.apply [some 4,some 10] with
    | .ret (some 10) => true
    | _ => false
  | _ => false

#print axioms correct
#print axioms least
#print axioms allocate
#print axioms saves
end AutoRegion.CompactCapture
