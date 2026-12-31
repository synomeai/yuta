import Yuta.Ownership.ClosureInduction

namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Admission Surface.Machine
open Emission.Closure (Fn)
open DirectHeap (Input)
open Research.Ownership (Join)
open IssuedMemory (Mem)
namespace Start
variable {D : Fams} {S : Scope} {t : Expr}

-- Issued.budget applies to a whole expression. An intermediate term
-- may leave a linear name for a later term or have already spent it.
abbrev Piece (D : Fams) (S : Scope) (t : Expr) :=
  Issued D S t (P := fun _ => True)

def piece (ready : Yuta.Typing.Ready D.sig) (k : Known D S) (t : Expr) : E (Piece D S t) :=
  (WalkWith.walkBoth ready k t).resolve true (fun _ => True) (fun _ => .isTrue trivial)
    "invalid use inside binding" id

@[inline] def Piece.ofIssued (q : Issued D S t) : Piece D S t :=
  ⟨q.ty,q.cost,q.emit,q.derivation,q.formed,trivial⟩

end Start

variable {α β : Type}

/-- Preconditions erase. Sequencing passes the actual result once. -/
structure Action (α : Type) where
  valid : Prop
  get : valid → α

def Action.ret (x : α) : Action α := ⟨True,fun _ => x⟩
def Action.bind (x : Action α) (f : α → Action β) : Action β :=
  ⟨∃ h, (f (x.get h)).valid,fun h =>
    let v := x.get (h.elim fun p _ => p)
    (f v).get (by obtain ⟨_,e⟩ := h; exact e)⟩

def Gives (a : Action α) (x : α) := ∃ h, a.get h = x
theorem Gives.ret (x : α) : Gives (Action.ret x) x := ⟨trivial,rfl⟩
theorem Gives.bind {a : Action α} {f : α → Action β} {x y}
    (h : Gives a x) (e : Gives (f x) y) : Gives (a.bind f) y := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := e
  exact ⟨⟨p,q⟩,rfl⟩

-- Exact heap comparison for the module loader. The old machine
-- overwrites only on transposition. Do not use this policy for directEntry.
private def binderIndex (f : Fn) : Ptr :=
  match f.apply [some 0,some 1] with
  | .ret p => p
  | _ => none

def comparisonSlot (grant : Option Nat) (f : Fn) : Option Nat :=
  grant.filter fun _ => match f.apply [] with
    | .split _ b => match b.apply [] with
      | .pair true true x y => binderIndex x == some 0 && binderIndex y == some 1
      | _ => false
    | _ => false

/-- The eliminator reads its operand once. The constructor supplies
the new cell, never the address, generation or ownership proof. -/
@[inline] def rebuildAt (i : Nat) (ps : List Ptr) (s : Heap) (build : Cell → Option Cell) : Result :=
  match ps[i]?.getD none with
  | some j => match s[j]?.bind build with
    | some b => (some j,replace s j b)
    | none => (none,s)
  | none => (none,s)

def executeAt (g : List Ptr) (f : Fn) (s : Heap) : Action Result :=
  ⟨Driver.Ready (Driver.bounded layer) (.term g f s),executeIn g f s⟩

structure Entry where
  origin : Root
  runAt : List Ptr → Heap → Action Result

def Entry.bind (p : Entry) (P : Scope) (b : Binder) :=
  P.bind ⟨IssuedMemory.inheritMode P b.mode p.origin,b.ty⟩

-- The two binders are already in de Bruijn order. False liveness
-- erases a field even if the source occurrence names a real pointer.
def field {α : Type} (absent x y : α) (l : Bool) (j : Fin 2) :=
  if l then if j.val = 0 then y else x else absent

@[inline] def pairCell (l r : Bool) (j k : Fin 2) : Cell → Option Cell
  | .pair _ _ x y => some (.pair l r (field none x y l j) (field none x y r k))
  | _ => none

def pairInto (i : Nat) (l r : Bool) (j k : Fin 2) : Entry :=
  ⟨.slot i, fun ps h => .ret (rebuildAt i ps h (pairCell l r j k))⟩

def make (grant : Option Nat) (mask : List (Option Nat)) (root : Root) (b : Fn) : Entry :=
  let dst := comparisonSlot grant b
  ⟨dst.elim root Root.slot, fun ps s => match dst with
    | some i => (pairInto i true true 0 1).runAt ps s
    | none => executeAt (project none mask ps) b s⟩

theorem ordinary {n g c h p out} (e : Joint.run n g c h = .ok (p,out)) :
    Gives (executeAt g (Closure.compile c) (h.map pack)) (p,out.map pack) := by
  unfold Joint.run at e
  rw [StateT.run] at e
  cases hit : eval n g c h with
  | error => rw [hit] at e; contradiction
  | ok z =>
    obtain ⟨r,s⟩ := z
    rw [hit] at e
    cases e
    have ok := term_eq n g c h
    rw [hit] at ok
    have live : Driver.Ready (Driver.bounded layer) (.term g (Closure.compile c) (h.map pack)) := ⟨n,_,ok⟩
    have eq := (Worker.direct _ _ _ live).agrees n ok
    refine ⟨live,?_⟩
    simp only [executeAt,executeIn,eq,liftResult,Array.size_map,trim]
    congr 1
    apply Array.toList_inj.mp
    simp

theorem exchange_ok {i ps h p out} (e : swapAt i ps h = .ok (p,out)) :
    ((pairInto i true true 0 1).runAt ps (h.map pack)).get trivial = (p,out.map pack) := by
  simp only [pairInto,Action.ret,rebuildAt,swapAt] at *
  cases x : ps[i]?.getD none with
  | none => rw [x] at e; cases e; rfl
  | some z =>
    rw [x] at e
    simp only [Array.getElem?_map]
    simp only [load,StateT.run] at e
    cases y : h[z]? with
    | none => rw [y] at e; contradiction
    | some b =>
      rw [y] at e
      cases b <;> cases e <;> simp [pack,pairCell,field,replace,Array.map_setIfInBounds]

-- Only the comparison with the old instruction semantics needs Code.
private theorem binderIndex_compile (c : Code) {i : Nat} (lt : i < 2) :
    (binderIndex (Closure.compile c) == some i) = true ↔ c = .slot i := by
  cases c with
  | slot j =>
    cases j with
    | zero => simp [Closure.compile,Emission.model,ops,binderIndex,Fn.apply]
    | succ j => cases j <;> simp [Closure.compile,Emission.model,ops,binderIndex,Fn.apply] <;> omega
  | call x y => cases x <;> simp [Closure.compile,Emission.model,ops,binderIndex,Fn.apply]
  | _ => simp [Closure.compile,Emission.model,ops,binderIndex,Fn.apply]

private theorem comparison_pair (c : Code) :
    (match (Closure.compile c).apply [] with
      | .pair true true x y => binderIndex x == some 0 && binderIndex y == some 1
      | _ => false) = true ↔ c = .pair true true (.slot 0) (.slot 1) := by
  cases c with
  | pair l r x y =>
    have zero := binderIndex_compile x (i := 0) (by decide)
    have one := binderIndex_compile y (i := 1) (by decide)
    cases l <;> cases r <;> simp [Closure.compile,Emission.model,ops,Fn.apply] at * <;> grind
  | call x y => cases x <;> simp [Closure.compile,Emission.model,ops,Fn.apply]
  | _ => simp [Closure.compile,Emission.model,ops,Fn.apply]

theorem comparisonSlot_eq {grant : Option Nat} {c : Code}
    (paid : ∀ i, grant = some i → c.takes i) :
    comparisonSlot grant (Closure.compile c) = destination grant c := by
  cases grant with
  | none =>
    cases e : destination none c with
    | none => rfl
    | some i => cases (selected e).1
  | some i =>
    have taken := paid i rfl
    cases c with
    | call x y => cases x <;> simp [comparisonSlot,Closure.compile,Emission.model,ops,Fn.apply,destination]
    | split x b =>
      cases x <;> simp only [Code.takes] at taken <;> try contradiction
      subst_vars
      rename_i i
      by_cases eq : b = .pair true true (.slot 0) (.slot 1)
      · subst b; simp [destination,comparisonSlot,Closure.compile,Emission.model,ops,Fn.apply,binderIndex]
      have no := Bool.eq_false_iff.mpr (mt (comparison_pair b).mp eq)
      have no' : comparisonSlot (some i) (Closure.compile (.split (.slot i) b)) = none := by
        simp [comparisonSlot,Closure.compile,Emission.model,ops,Fn.apply] at no ⊢
        exact no
      rw [no']
      unfold destination
      split <;> simp_all
    | _ => simp [comparisonSlot,Closure.compile,Emission.model,ops,Fn.apply,destination]

theorem make_ok {n grant mask root ps h p out} {c : Code} (depth : 3 ≤ n)
    (paid : ∀ i, grant = some i → c.takes i)
    (e : Joint.execute grant c mask ps n h = .ok (p,out)) :
    Gives ((make grant mask root (Closure.compile c)).runAt ps (h.map pack)) (p,out.map pack) := by
  simp only [make,comparisonSlot_eq paid]
  unfold Joint.execute at e
  cases x : destination grant c with
  | none => rw [x] at e; exact ordinary e
  | some i =>
    rw [x] at e
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le depth
    rw [Nat.add_comm] at e
    exact ⟨trivial,exchange_ok e⟩

variable {D : Fams} {S P : Scope} {t A : Expr} {u v : Uses}
  {g : List Value} {ps : List Ptr} {h : Store} {m : Mem}
  {a f : Research.Ownership.Rights} {ρ : Yuta.Metatheory.Sub} {live : List Bool}
  {mode : YutaUsage.Grant} {d : YutaUsage.D}

def Realizes (P : Scope) (t : Expr) (width : Nat) (u : Uses) (c : Code) (p : Entry) :=
  ∃ src, ReturnSource t src ∧ p = make (P.consume t) (plan width u) src (Closure.compile c)

theorem consumedPaid {c : Code}
    (seed : Input D S P (Yuta.Metatheory.plus u v) g ps h m a f ρ live)
    (ad : Admit D S true t u) (gen : Emits D.sig S live t c)
    (i : Nat) (hit : P.consume t = some i) : c.takes i := by
    have sub := (Scope.consume_iff.mp hit).1
    obtain ⟨_,part⟩ := ad.useSplit sub
    have read : used u i := part.symm ▸ used.left (by simp [used,Yuta.Metatheory.delta])
    exact gen.takes sub (seed.fr.slot i rfl read.left).1

theorem advance {c : Code} {p : Entry}
    (seed : Input D S P (Yuta.Metatheory.plus u v) g ps h m a f ρ live)
    (impl : Realizes P t S.names.length u c p)
    (ready : Yuta.Typing.Ready D.sig) (ty : Yuta.Typing.Types D.sig S.ctx (S.at_ t) A)
    (ad : Admit D S true t u) (gen : Emits D.sig S live t c)
    (head : YutaUsage.Fits mode d) :
    ∃ x r out m' total own rest frame,
      Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧
      Gives (p.runAt ps (h.map pack)) (r,out.map pack) ∧ Rep out x r ∧
      Transition h m a out m' total ∧ Join own rest total ∧ Join rest f frame ∧
      Input D (S.put mode (S.at_ t)) (p.bind P ⟨mode,A⟩)
        (Yuta.Metatheory.push d v)
        (x::g) (r::ps) out m' own frame ρ (mode.live::live) := by
  obtain ⟨src,source,rfl⟩ := impl
  obtain ⟨_,x,_,_,_,holds,_,_,given,_,_,n,ev⟩ :=
    preserveAll ready ty ad gen
      (seed.fr.use id fun _ _ e => e.elim (fun z => used.left z.1) used.right)
      seed.perm seed.last head
  have value := (ev (max n 3) (Nat.le_max_left _ _)).2.1
  have origin : Origin (max n 3) h (project none (plan S.names.length u) ps) c src :=
    source.origin ((RepOn.split.mp seed.env).1.project _) gen value
  obtain ⟨r,out,m',total,own,rest,frame,eq,rep,reps,tr,j,j',layout⟩ :=
    layoutFrom ad origin
      seed.perm seed.last seed.env seed.fit seed.back head A value
  have paid := consumedPaid seed ad gen
  refine ⟨x,r,out,m',total,own,rest,frame,holds,make_ok (root := src) (Nat.le_max_right _ _) paid eq,
    rep,tr,j,j',?_⟩
  simp only [Entry.bind,make,comparisonSlot_eq paid,receive] at layout ⊢
  exact ⟨given,resultPermits seed.perm,lastNext seed.last head,reps,layout,tr.backed⟩

def linkOutput {sig : Yuta.Typing.Sig} {s : Scope} (P : Scope) (width : Nat)
    (u : Uses) (out : Direct.Output sig s t) (live : List Bool) :=
  make (P.consume t) (plan width u) out.returnRoot (out.build live .same (k := .closure) ops)

theorem linkOutput_ok {sig : Yuta.Typing.Sig} {s : Scope} (P : Scope) (width : Nat)
    (u : Uses) (out : Direct.Output sig s t) (live : List Bool) :
    Realizes P t width u (out.code live) (linkOutput P width u out live) := by
  refine ⟨_,outputSource out,?_⟩
  unfold linkOutput
  rw [out.correct live .same (z := .closure) ops,Code.rename_same]

def link (P : Scope) (q : Issued D S t) :=
  linkOutput P S.names.length q.cost.den q.output (S.names.map (·.live))

private theorem elimRoot {key rs motive bs x}
    (q : Issued D S (.elim key rs motive bs x)) :
    (link P q).origin = q.output.returnRoot := by
    let l := S.names.map (·.live)
    have gen := q.output.generated l (z := .closure) ops
    unfold link linkOutput
    generalize q.output.build l .same (k := .closure) ops = b at gen ⊢
    cases gen
    cases P.consume (.elim key rs motive bs x) <;> rfl

/-- A real result used once gets the ticket exactly when its receiver
is linear and the emitted branch invariant holds. -/
theorem recursiveTicket {key rs motive bs x z}
    (q : Issued D S (.elim key rs motive bs x))
    (fit : Layout ((link P q).bind P ⟨mode,q.ty⟩)
      (some z::ps) (Yuta.Metatheory.push 1 v) h m a f) :
    (∃ k, a z = some k) ↔ mode = .linear ∧ FreshArms rs bs := by
  rw [Layout.resultTicket (r := (link P q).origin) (mode := mode) (P := P) fit,elimRoot q]
  unfold Direct.Output.returnRoot
  rw [q.output.root_eq,← q.output.induction]
  cases q.output.freshElim <;> simp [IssuedMemory.allows,Root.of,place,Root.head]

#print axioms recursiveTicket

theorem certifiedAt (ok : Yuta.Typing.Ready D.sig) (q : Issued D S t)
    (seed : Input D S P q.cost.den g ps h m a f ρ (S.names.map (·.live)))
    (head : YutaUsage.Fits mode d) :
    ∃ x r out m' total own rest frame,
      Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧
      Gives ((link P q).runAt ps (h.map pack)) (r,out.map pack) ∧ Rep out x r ∧
      Transition h m a out m' total ∧ Join own rest total ∧ Join rest f frame ∧
      Input D (S.put mode (S.at_ t)) ((link P q).bind P ⟨mode,q.ty⟩) (Yuta.Metatheory.push d Yuta.Metatheory.zero)
        (x::g) (r::ps) out m' own frame ρ (mode.live::S.names.map (·.live)) := by
  rw [← Yuta.Metatheory.plusZero q.cost.den] at seed
  exact advance seed (linkOutput_ok _ _ _ _ _) ok q.typed q.admit (q.output.emits _) head

/-- The runtime takes the caller's actual array. Its relation to the
abstract store and the captured environment is entirely erased. -/
def runAt (ok : Yuta.Typing.Ready D.sig) (q : Issued D S t) (P : Scope)
    (ps : List Ptr) (s : Heap) (repr : s = h.map pack)
    (seed : Input D S P q.cost.den g ps h m a f ρ (S.names.map (·.live))) : Result :=
  ((link P q).runAt ps s).get (by
    rw [repr]
    obtain ⟨_,_,_,_,_,_,_,_,_,⟨valid,_⟩,_⟩ :=
      certifiedAt ok q seed (mode := .linear) (d := 1) (by decide)
    exact valid)

theorem runAt_safe (ok : Yuta.Typing.Ready D.sig) (q : Issued D S t)
    (s : Heap) (repr : s = h.map pack)
    (seed : Input D S P q.cost.den g ps h m a f ρ (S.names.map (·.live))) :
    ∃ x r out m' total own rest frame,
      Holds D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧
      runAt ok q P ps s repr seed = (r,out.map pack) ∧ Rep out x r ∧
      Transition h m a out m' total ∧ Join own rest total ∧ Join rest f frame ∧
      Input D (S.put (.linear) (S.at_ t))
        ((link P q).bind P ⟨.linear,q.ty⟩) (Yuta.Metatheory.push 1 Yuta.Metatheory.zero)
        (x::g) (r::ps) out m' own frame ρ (true::S.names.map (·.live)) := by
  subst s
  obtain ⟨x,r,out,m',total,own,rest,frame,hx,⟨_,e⟩,post⟩ :=
    certifiedAt ok q seed (mode := .linear) (d := 1) (by decide)
  exact ⟨x,r,out,m',total,own,rest,frame,hx,e,post⟩

#print axioms runAt_safe
#print axioms certifiedAt
end AutoRegion.Joint.Closure.IssuedRun
