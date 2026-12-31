import TailWrite
import ClosureEntry

/-! A layout describes edges, not executable bodies. Renew the ticket of
the consumed root, then interpret the residual context over the same array. -/
namespace AutoRegion.Joint.Closure
open Yuta.Term Yuta.Admission Surface.Machine
open Research.Ownership (Rights Trace)
open IssuedMemory (Mem Permits)
variable {D : Fams} {S P : Scope} {t : Expr} {i z : Nat} {ps : List Ptr}
  {h : Heap} {m : Mem} {a f : Rights} {g : List Logical.V}

namespace Logical
abbrev Layout := Cells.Layout (@BoxOf.children Native.Closure.Fn)

abbrev On := RepOnFor Generated

end Logical

namespace IssuedRun
open YutaUsage (Mode)
open Logical (V At semantics)
variable {b c : Mode} {motive A B : Expr} {ρ : Yuta.Metatheory.Sub}

open Native.Closure (Fn)
open Start (Piece)
/-- A prepared tail can include arbitrary reads and private writes. Its
last store is exactly the array update, including at a non-final index. -/
theorem commit {b : Cell} {start : Regions.Heap} {log : List TailDPS.Event}
    (lt : z < h.size) (body : TailDPS.Body (ref z))
    (made : TailDPS.prepare start body =
      ⟨log,Cells.graph BoxOf.children h,Cells.payload BoxOf.children z b⟩) :
    TailDPS.Event.store (ref z) ∉ log ∧ Cells.graph BoxOf.children h (ref z) = start (ref z) ∧
    TailDPS.run (ref z) start body =
      (log ++ [.store (ref z)], Cells.graph BoxOf.children (replace h z b)) := by
  have step := TailDPS.lastWrite body start
  dsimp only at step
  rw [made] at step
  refine ⟨step.1,step.2.1,?_⟩
  rw [step.2.2 (ref z),Cells.graph_replace BoxOf.children lt]
  congr 1
  funext p
  rcases p with ⟨_|d,j⟩
  · by_cases eq : j = z
    · subst j; simp [Regions.add]
    · simp [Regions.add,ref,Authority.erase,eq,Ne.symm eq]
  · simp [Regions.add,ref,Authority.erase,Cells.graph]

/-- Execute the general rule at the operand selected by the context.
The callback is a constructor, not an allocator. Its fields may come
from the consumed shell or from any of the constructor's paid inputs. -/
theorem rebuild {ty : Expr} {u spent kept : Uses} {old b : Cell} {build : Cell → Option Cell}
    (pick : P.consume t = some i) (slot : ps[i]?.getD none = some z)
    (load : h[z]? = some old) (made : build old = some b)
    (fit : Logical.Layout P ps u h m a f) (back : BackedSize h.size m)
    (part : u = Yuta.Metatheory.plus (Yuta.Metatheory.delta i) (Yuta.Metatheory.plus spent kept))
    (last : ∀ j, P.names[j]? = some (.pass .linear) → Last u j)
    (fields : ∀ p, some p ∈ b.children → some p ∈ old.children ∨
      ∃ j, used spent j ∧ ps[j]?.getD none = some p) :
    rebuildAt i ps h build = (some z,replace h z b) ∧
    let out := replace h z b
    out.size = h.size ∧ out[z]? = some b ∧
    Preserves h out (fun p => p ≠ some z) ∧
    Retains (remainingRoots ps kept) h out ∧
    (∀ start log (body : TailDPS.Body (ref z)),
      TailDPS.prepare start body = ⟨log,Cells.graph BoxOf.children h,Cells.payload BoxOf.children z b⟩ →
      TailDPS.run (ref z) start body = (log ++ [.store (ref z)],Cells.graph BoxOf.children out)) ∧
    BackedSize out.size (renewed m z) ∧
    ∃ inputs rest frame,
      Research.Ownership.Join inputs rest a ∧ Research.Ownership.Join inputs f frame ∧
      IssuedMemory.Assigned P (Joint.slots ps) Regions.Ref.slot spent inputs ∧
      Trace m rest (renewed m z) (renew m rest z) ∧
      Logical.Layout (P.bind ⟨.pass .linear,ty⟩) (some z::ps) (Yuta.Metatheory.push 1 kept)
        out (renewed m z) (renew m rest z) frame := by
  have lt := (Array.getElem?_eq_some_iff.mp load).choose
  have atSlot : Joint.slots ps i = some (ref z) := by simp [Joint.slots,slot]
  have children : ∀ r ∈ (Cells.payload BoxOf.children z b).edges,
      r.depth ≤ (ref z).depth ∧ IssuedMemory.roots (Joint.slots ps) spent
        (Cells.graph BoxOf.children h) r := by
    intro r mem
    obtain ⟨p,inB,e⟩ := List.mem_filterMap.mp mem
    obtain ⟨k,rfl,rfl⟩ := Option.map_eq_some_iff.mp e
    refine ⟨Nat.le_refl _,?_⟩
    rcases fields _ inB with fromOld|⟨j,read,hit⟩
    · exact .inr ⟨ref z,Cells.payload BoxOf.children z old,by simp [Cells.graph,load],
        List.mem_filterMap.mpr ⟨_,fromOld,rfl⟩⟩
    · exact .inl ⟨j,read,by simp [Joint.slots,hit]⟩
  obtain ⟨inputs,rest,frame,j,jf,assigned,tr,layout⟩ :=
    fit.rebuild (T := P.bind ⟨.pass .linear,ty⟩) (n := Cells.payload BoxOf.children z b)
      pick atSlot part last rfl children
  have grant := (Scope.consume_iff.mp pick).2
  have paid : used u i := part.symm ▸ used.left (by simp [used,Yuta.Metatheory.delta])
  obtain ⟨keep,other⟩ := Cells.outside fit grant paid slot (replace_other h z b)
  have retained : Retains (remainingRoots ps kept) h (replace h z b) := by
    refine ⟨fun p => p ≠ some z,?_,keep⟩
    rintro _ ⟨j,d,rfl⟩
    have live : used (Yuta.Metatheory.plus spent kept) j := d.right
    exact other j (part.symm ▸ live.right) (by rintro rfl; exact live ((last _ grant).residual part))
  simp only [rebuildAt,slot,load,Option.bind_some,made]
  refine ⟨trivial,by simp [replace],by simp [replace,lt],keep,retained,
    fun _ _ body made => (commit lt body made).2.2,Cells.backed_replace back lt b,inputs,rest,frame,j,jf,assigned,tr,?_⟩
  have env : Joint.slots (some z::ps) = IssuedMemory.push (some (ref z)) (Joint.slots ps) := by
    funext j; cases j <;> rfl
  unfold Logical.Layout Cells.Layout
  rw [env,Cells.graph_replace BoxOf.children lt]
  exact layout

-- Spending no additional names transfers no tickets, even if the
-- continuation still owns other cells.
private theorem unchanged {inputs rest total : Rights}
    (zero : IssuedMemory.Assigned P (Joint.slots ps) Regions.Ref.slot Yuta.Metatheory.zero inputs)
    (join : Research.Ownership.Join inputs rest total) : rest = total := by
  rw [zero.emptyOf (fun _ _ paid => paid rfl)] at join
  funext addr
  exact (join addr).elim And.right (fun h => h.1.trans h.2)

-- Only the immediate elimination and introduction rules participate.
-- No generated function is applied or compared at link time.
@[inline] def pairDestination (P : Scope) (t : Expr) : Option (Nat × Bool × Bool × Fin 2 × Fin 2) :=
  match t with
  | .split (.var _) _ (.pack (.sigma b c _ _) (.var j) (.var k)) =>
    if hj : j < 2 then
      if hk : k < 2 then (P.consume t).map fun i => (i,b.live,c.live,⟨j,hj⟩,⟨k,hk⟩)
      else none
    else none
  | _ => none

def directEntry (P : Scope) (q : Piece D S t) : Entry :=
  match pairDestination P t with
  | some (i,l,r,j,k) => pairInto i l r j k
  | none =>
    let run := q.output.build (S.names.map (·.live)) .same (k := .closure) ops
    let mask := plan S.names.length q.cost.den
    ⟨q.output.returnRoot, fun ps h => executeAt (project none mask ps) run h⟩

private theorem chosen {l r j k} (hit : pairDestination P t = some (i,l,r,j,k)) :
    P.consume t = some i ∧ ∃ mot b c A B,
      t = .split (.var i) mot (.pack (.sigma b c A B) (.var j.val) (.var k.val)) ∧
      b.live = l ∧ c.live = r := by
  unfold pairDestination at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  obtain ⟨z,grant,eq⟩ := Option.map_eq_some_iff.mp hit
  have sub := (Scope.consume_iff.mp grant).1
  simp [subject] at sub
  subst z
  cases eq
  exact ⟨grant,_,_,_,_,_,rfl,rfl,rfl⟩

private def operand (l : Bool) (j : Fin 2) := if l then ops.var j.val else ops.empty

private theorem readField (l : Bool) (j : Fin 2) (x y : V) (xs : List V) (n : Nat) :
    semantics.eval (n+1) (y::x::xs) (operand l j) = .ok (field .absent x y l j) := by
  unfold operand field
  split
  · change semantics.eval (n+1) _ (semantics.ops.var j.val) = _
    rw [semantics.slot]
    rcases j with ⟨_|_|j,h⟩ <;> first | rfl | omega
  · apply semantics.empty

private theorem fieldAt {x y : V} {p q : Ptr} (hx : At h x p) (hy : At h y q)
    (l : Bool) (j : Fin 2) :
    At h (field .absent x y l j) (field none p q l j) := by
  unfold field
  split
  · split <;> assumption
  · exact .absent

/-- At a known introduction only the constructor remains. -/
theorem pairEntry (j k : Fin 2)
    (q : Issued D S (.split (.var i) motive (.pack (.sigma b c A B) (.var j.val) (.var k.val))))
    (lin : P.names[i]? = some (.pass .linear)) :
    directEntry P (.ofIssued q) = pairInto i b.live c.live j k := by
  simp [directEntry,pairDestination,j.isLt,k.isLt,Scope.consume,subject,Option.filter,lin]

theorem borrowedEntry (q : Piece D S t) (no : P.consume t = none) :
    (directEntry P q).origin = q.output.returnRoot ∧
    (directEntry P q).runAt ps h = executeAt (project none (plan S.names.length q.cost.den) ps)
      (q.output.build (S.names.map (·.live)) .same (k := .closure) ops) h := by
  have skip : pairDestination P t = none := by
    cases e : pairDestination P t with
    | none => rfl
    | some dst =>
      obtain ⟨i,l,r,j,k⟩ := dst
      have bad := (chosen e).1
      rw [no] at bad
      contradiction
  simp [directEntry,skip]

-- Only the proof observes validity. The executable still uses Action.get.
noncomputable local instance : Monad Action where
  pure := Action.ret
  bind := Action.bind

open Classical in
private noncomputable def observe {α} (a : Action α) : E α :=
  if ok : a.valid then .ok (a.get ok) else .error "unavailable entry"

private theorem observe_ok {α} {a : Action α} {x} : observe a = .ok x ↔ Gives a x := by
  unfold observe Gives
  split <;> simp_all

private theorem observe_bind {α β} (a : Action α) (k : α → Action β) :
    observe (a >>= k) = (observe a >>= fun x => observe (k x)) := by
  change observe (a.bind k) = _
  by_cases h : a.valid
  · by_cases d : (k (a.get h)).valid
    · have ok : (a.bind k).valid := ⟨h,d⟩
      rw [observe,dite_eq_left ok,observe,dite_eq_left h]
      change _ = observe (k (a.get h))
      rw [observe,dite_eq_left d]; rfl
    · have no : ¬(a.bind k).valid := fun ⟨_,e⟩ => d e
      rw [observe,dite_eq_right no,observe,dite_eq_left h]
      change _ = observe (k (a.get h))
      rw [observe,dite_eq_right d]
  · have no : ¬(a.bind k).valid := fun ⟨e,_⟩ => h e
    rw [observe,dite_eq_right no,observe,dite_eq_right h]; rfl

noncomputable def entryModel (roots : Ptr → Prop) : HeapModel Fn Action where
  valid := Logical.Generated
  allow := fun _ => True
  pre := fun _ => True
  step := Retains roots
  refl := .refl
  trans := Retains.trans
  edges := fun _ _ _ _ _ _ => trivial
  observe := observe
  unit := fun x => observe_ok.mpr (Gives.ret x)
  seq := observe_bind

/-- The ownership receipt distinguishes ordinary allocation and renewal
of the consumed generation. Neither follows from representation alone. -/
def EntryReceipt (P : Scope) (q : Piece D S t) (rest : Uses) (ps : List Ptr) (h : Heap)
    (m : Mem) (a f : Rights) (out : Heap) (r : Ptr) (m' : Mem) (a' : Rights) : Prop :=
  ClosedHeap out ∧ Trace m a m' a' ∧ BackedSize out.size m' ∧
  Research.Ownership.Valid m' a' f ∧
  match pairDestination P t with
  | none => ∃ peak, Accounted h peak out ∧
      ∀ i, i < h.size → m' i = m i ∧ a' i = a i
  | some (i,_,_,_,_) => ∃ z, ps[i]?.getD none = some z ∧ r = some z ∧ out.size = h.size ∧
      m' = renewed m z ∧ a' = renew m a z ∧ a' z ≠ a z ∧
      (∃ cell, out[z]? = some cell ∧
        ∀ start log (tail : TailDPS.Body (ref z)),
          TailDPS.prepare start tail =
            ⟨log,Cells.graph BoxOf.children h,Cells.payload BoxOf.children z cell⟩ →
          TailDPS.run (ref z) start tail = (log ++ [.store (ref z)],Cells.graph BoxOf.children out)) ∧
      Logical.Layout (P.bind ⟨.pass .linear,q.ty⟩) (r::ps) (Yuta.Metatheory.push 1 rest) out m' a' f

/-- The same simulation relates the logical evaluation to the actual
entry for both choices of destination. -/
theorem entrySimulation {total rest : Uses} (ready : Yuta.Typing.Ready D.sig) (q : Piece D S t)
    (fr : FrameFor semantics D true (S.names.map (·.live)) g S ρ (Asked S t q.cost.den))
    (perm : Permits P S) (env : Logical.On h g ps q.cost.den)
    (split : total = Yuta.Metatheory.plus ((S.consume t).elim Yuta.Metatheory.zero Yuta.Metatheory.delta) rest)
    (last : ∀ j, P.names[j]? = some (.pass .linear) → Last total j)
    (fit : Logical.Layout P ps total h m a f) (back : BackedSize h.size m) :
    let body := q.output.build (S.names.map (·.live)) .same (k := .closure) ops
    let vs := project .absent (plan S.names.length q.cost.den) g
    ∃ val n, HoldsFor semantics D true val (Yuta.Metatheory.run ρ (S.at_ t)) ∧
      semantics.eval n vs body = .ok val ∧
      (entryModel (remainingRoots ps rest)).Rel (fun _ => True) h
        (fun out x r => At out x r ∧ ∃ m' a', EntryReceipt P q rest ps h m a f out r m' a')
        (semantics.eval n vs body) ((directEntry P q).runAt ps) := by
  let body := q.output.build (S.names.map (·.live)) .same (k := .closure) ops
  have gen : Generates ops D.sig S (S.names.map (·.live)) t body :=
    q.output.generated _ (z := .closure) ops
  have ty := Yuta.Typing.substitution ready.tidy q.typed fr.typed
  have runs := projectedRuns (R := semantics) ready ty q.admit fr (runPlace ρ S.sub t).symm gen
  obtain ⟨val,hv,n,ev⟩ := runs
  have done := ev (n+3) (by omega)
  refine ⟨val,n+3,hv,done,?_⟩
  dsimp only at done ⊢
  rw [done]
  unfold directEntry
  cases sel : pairDestination P t with
  | none =>
    have args := projectFor (R := At h) (E := Logical.Env h) .absent .nil .cons env S.names.length
    have src := Logical.gen gen
    have closed : ClosedHeap h := Cells.closed fit
    obtain ⟨live,peak,_,_,rep,base,receipt,keep⟩ := physicalIn args closed src done
    obtain ⟨_,_,_,_,up,_,_,_,down,bk,valid,_,kept⟩ := receipt.2.2 m a f back fit.valid
    intro x e _
    cases e
    refine ⟨_,_,observe_ok.mpr ⟨live,rfl⟩,?_,?_,trivial,trivial⟩
    · exact ⟨fun _ => True,fun _ _ => trivial,fun hit _ => ⟨keep hit,fun _ _ => trivial⟩⟩
    · unfold EntryReceipt
      rw [sel]
      exact ⟨rep,_,_,base,appendTrace up down,bk,valid,peak,receipt,kept⟩
  | some dst =>
    obtain ⟨i,l,r,j,k⟩ := dst
    obtain ⟨selected,mot,b,c,A,B,rfl,rfl,rfl⟩ := chosen sel
    have grant := (Scope.consume_iff.mp selected).2
    have lt := (List.getElem?_eq_some_iff.mp (perm i grant)).choose
    obtain ⟨on,paid,u,v,x,y,hit⟩ := splitValue ready q.admit fr lt
    have arg : (project .absent (plan S.names.length q.cost.den) g)[i]?.getD .absent =
        .pair u v x y := by rw [projected,ite_eq_left lt,ite_eq_left paid,hit]; rfl
    have fn : body = ops.split (ops.var i)
        (ops.pair b.live c.live (operand b.live j) (operand c.live k)) := by
      generalize body = fn at gen ⊢
      cases gen with
      | unpack _ arg rule =>
        cases arg
        cases rule with
        | pack eq a d =>
          cases a
          cases d
          simp only [Scope.at_,Scope.bind,place] at eq
          obtain ⟨rfl,rfl,_,_⟩ := eq.sigma
          have both (w : Fin 2) : (true::true::S.names.map (·.live))[w.val]? = some true := by
            rcases w with ⟨_|_|w,h⟩ <;> first | rfl | omega
          simp [on,both,operand]
    rw [fn] at done
    have answer : semantics.eval (n+3) (project .absent (plan S.names.length q.cost.den) g)
        (semantics.ops.split (semantics.ops.var i)
        (semantics.ops.pair b.live c.live (operand b.live j) (operand c.live k))) =
        .ok (.pair b.live c.live (field .absent x y b.live j) (field .absent x y c.live k)) := by
      rw [semantics.split,Eval.split,semantics.slot,arg]
      change semantics.eval (n+2) (y::x::_)
        (semantics.ops.pair b.live c.live (operand b.live j) (operand c.live k)) = _
      rw [semantics.pair,Eval.binary,readField,readField]
      rfl
    have valEq := Except.ok.inj (done.symm.trans answer)
    subst val
    have input := env i paid
    rw [hit] at input
    generalize slot : ps[i]?.getD none = ptr at input
    cases input with
    | @pair z _ p _ t _ _ load left right =>
      let cell := Cell.pair b.live c.live (field none p t b.live j) (field none p t c.live k)
      have a₁ := fieldAt left right b.live j
      have a₂ := fieldAt left right c.live k
      have children (addr : Nat) (mem : some addr ∈ cell.children) :
          some addr ∈ (Cell.pair u v p t).children ∨
          ∃ j, used Yuta.Metatheory.zero j ∧ ps[j]?.getD none = some addr := by
        left
        simp only [cell,BoxOf.children,List.mem_cons,List.not_mem_nil,field] at mem ⊢
        grind
      obtain ⟨run,size,read,keep,retained,tail,bk,_,_,_,join,frame,zero,tr,layout⟩ :=
        rebuild (b := cell) (build := pairCell b.live c.live j k)
          (ty := q.ty) (kept := rest) selected slot load rfl fit back
          (by rw [perm.pick selected] at split; rw [Yuta.Metatheory.zeroPlus]; exact split) last children
      rw [unchanged zero join] at tr layout
      rw [← unchanged zero frame] at layout
      have no : ∀ ptr ∈ cell.children, ptr ≠ some z :=
        Cells.distinct (edges := BoxOf.children) layout (i := 0) (b := cell)
          rfl (by change YutaUsage.Q.once ≠ .none; decide) rfl (fun _ => Cells.fieldShared layout read)
      obtain ⟨gen,ticket⟩ := (fit.assigned z).mpr
        ⟨i,ref z,grant,by rw [split,perm.pick selected]; exact used.left (by simp [used,Yuta.Metatheory.delta]),by simp [Joint.slots,slot],rfl⟩
      refine HeapModel.place (w := entryModel (remainingRoots ps rest))
        (live := fun p => p ≠ some z) (run := (pairInto i b.live c.live j k).runAt ps)
        (s := replace h z cell) (i := z) (.pair a₁ a₂) read keep no ?_ ?_ ?_
      · apply observe_ok.mpr
        simp only [pairInto,run]
        exact Gives.ret _
      · exact retained
      · intro _ rep
        unfold EntryReceipt
        rw [sel]
        refine ⟨⟨rep,_,_,Cells.closed layout,tr,bk,layout.valid,z,slot,rfl,size,rfl,rfl,
          ?_,⟨cell,read,tail⟩,layout⟩,trivial,trivial⟩
        rw [ticket]
        exact (Research.Ownership.reuse fit.valid ticket (IssuedMemory.refill m a z z)).2.2

/-- A telescope of suspended values. Each type is checked in the
preceding scope, and each denotation uses the preceding substitution.
Physical authority is inherited separately from the declared mode. -/
inductive Suspended (D : Fams) (h : Heap) (S P : Scope) (ρ : Yuta.Metatheory.Sub) (u : Uses) :
    Scope → Scope → Yuta.Metatheory.Sub → Uses → List V → List Ptr → Prop where
  | nil : Suspended D h S P ρ u S P ρ u [] []
  | bind {T Q σ w vs qs A t x p mode d} (src : Root)
      (prev : Suspended D h S P ρ u T Q σ w vs qs)
      (ty : Yuta.Typing.Types D.sig T.ctx (T.at_ t) A) (formed : Yuta.Typing.TypeOf D.sig T.ctx A)
      (value : HoldsFor semantics D true x (Yuta.Metatheory.run σ (T.at_ t)))
      (rep : At h x p) (fits : YutaUsage.Fits mode d) :
      Suspended D h S P ρ u (T.bind ⟨mode,A⟩)
        (Q.bind ⟨IssuedMemory.inheritMode Q mode src,A⟩)
        (Yuta.Metatheory.Sub.put σ (Yuta.Metatheory.run σ (T.at_ t))) (Yuta.Metatheory.push d w) (x::vs) (p::qs)

namespace Suspended
variable {T Q : Scope} {σ : Yuta.Metatheory.Sub} {u w : Uses} {vs : List V} {qs : List Ptr}

/-- Recover a checker context in Prop, without keeping checker cells at run time. -/
theorem known (stack : Suspended D h S P ρ u T Q σ w vs qs)
    (ready : Yuta.Typing.Ready D.sig) (k : Known D S) : Nonempty (Known D T) := by
  induction stack with
  | nil => exact ⟨k⟩
  | bind _ _ _ formed _ _ _ ih =>
    obtain ⟨prev⟩ := ih
    exact ⟨prev.bind ready _ formed⟩

theorem move {s : Heap} (stack : Suspended D h S P ρ u T Q σ w vs qs)
    (step : Retains (· ∈ qs) h s) : Suspended D s S P ρ u T Q σ w vs qs := by
  induction stack with
  | nil => exact .nil
  | bind src _ ty formed value rep fits ih =>
    exact .bind src (ih (step.restrict (fun _ m => List.mem_cons_of_mem _ m)))
      ty formed value (step.one (List.mem_cons_self ..) rep) fits

theorem extend (stack : Suspended D h S P ρ u T Q σ w vs qs)
    (ready : Yuta.Typing.Ready D.sig)
    (fr : FrameFor semantics D true (S.names.map (·.live)) g S ρ (used u))
    (perm : Permits P S) (env : Logical.On h g ps u)
    (last : ∀ j, P.names[j]? = some (.pass .linear) → Last u j) :
    FrameFor semantics D true (T.names.map (·.live)) (vs ++ g) T σ (used w) ∧
    Permits Q T ∧ Logical.On h (vs ++ g) (qs ++ ps) w ∧
    ∀ j, Q.names[j]? = some (.pass .linear) → Last w j := by
  induction stack with
  | nil => exact ⟨fr,perm,env,last⟩
  | @bind T Q σ w vs qs A t x p mode d src _ ty formed value rep fits ih =>
    obtain ⟨frame,grant,args,linear⟩ := ih
    refine ⟨frame.push (b := ⟨mode,A⟩) value.less
      (Yuta.Typing.substitution ready.tidy ty frame.typed) (fun _ h => h)
      (fun _ => fitsLive (u := Yuta.Metatheory.push d w) fits) id,
      resultPermits (src := src) grant,RepOnFor.cons args rep,?_⟩
    exact lastNext (src := src) (A := A) (u := Yuta.Metatheory.zero) (v := w)
      (by rw [Yuta.Metatheory.zeroPlus]; exact linear) fits

/-- Every frame selected by the recursive-field rule is already a
possibly shorter telescope. A recursive row keeps the current binding for the
first application and drops it before supplying the induction result. -/
theorem pending (stack : Suspended D h S P ρ u T Q σ w vs qs)
    {rows : List (Root × Bool)} {tail : List Ptr} (hit : tail ∈ HeapModel.pending rows qs) :
    ∃ T' Q' σ' w' vs', Suspended D h S P ρ u T' Q' σ' w' vs' tail := by
  induction rows generalizing T Q σ w vs qs with
  | nil => simp [HeapModel.pending] at hit
  | cons row rows ih =>
    cases stack with
    | nil => cases row with | mk r b => cases b <;> simp [HeapModel.pending] at hit
    | bind src prev ty formed val rep fits =>
      obtain ⟨_,b⟩ := row
      cases b <;> simp only [HeapModel.pending,List.mem_cons] at hit
      · rcases hit with rfl | m
        · exact ⟨_,_,_,_,_,prev⟩
        · exact ih prev m
      · rcases hit with rfl | rfl | m
        · exact ⟨_,_,_,_,_,.bind src prev ty formed val rep fits⟩
        · exact ⟨_,_,_,_,_,prev⟩
        · exact ih prev m

end Suspended

/-- A subterm can leave a function, earlier arguments, or a partial
function and its remaining fields suspended in the leading binders.
The frame follows from the live premise and the caller's split. -/
theorem frameEntry {total later base : Uses} {qs : List Ptr} {vs : List V}
    {S₀ P₀ : Scope} {ρ₀ : Yuta.Metatheory.Sub}
    (ready : Yuta.Typing.Ready D.sig) (q : Piece D S t)
    (stack : Suspended D h S₀ P₀ ρ₀ base S P ρ total vs qs)
    (fr : FrameFor semantics D true (S₀.names.map (·.live)) g S₀ ρ₀ (used base))
    (perm : Permits P₀ S₀) (env : Logical.On h g ps base)
    (last : ∀ j, P₀.names[j]? = some (.pass .linear) → Last base j)
    (part : total = Yuta.Metatheory.plus q.cost.den (waiting qs later))
    (fit : Logical.Layout P (qs ++ ps) total h m a f) (back : BackedSize h.size m) :
    let body := q.output.build (S.names.map (·.live)) .same (k := .closure) ops
    let args := project .absent (plan S.names.length q.cost.den) (vs ++ g)
    let w := entryModel (remainingRoots ps later)
    ∃ val n rem, q.cost.den = Yuta.Metatheory.plus ((S.consume t).elim Yuta.Metatheory.zero Yuta.Metatheory.delta) rem ∧
      HoldsFor semantics D true val (Yuta.Metatheory.run ρ (S.at_ t)) ∧
      semantics.eval n args body = .ok val ∧
      w.Rel (Allowed w.allow) h (HeapModel.Framed h qs fun out x r =>
        At out x r ∧ Suspended D out S₀ P₀ ρ₀ base S P ρ total vs qs ∧
        Logical.On out (vs ++ g) (qs ++ ps) (Yuta.Metatheory.plus rem (waiting qs later)) ∧
        ∃ m' a', EntryReceipt P q (Yuta.Metatheory.plus rem (waiting qs later)) (qs ++ ps) h m a f out r m' a')
        (semantics.eval n args body) ((directEntry P q).runAt (qs ++ ps)) := by
  obtain ⟨rem,eq,split⟩ := IssuedMemory.partitionUse q.admit part
  obtain ⟨frame,grant,inputs,linear⟩ := stack.extend ready fr perm env last
  have now : Logical.On h (vs ++ g) (qs ++ ps) q.cost.den := fun j d => inputs j (part.symm ▸ d.left)
  obtain ⟨val,n,hv,done,sim⟩ := entrySimulation ready q
    (frame.use id (fun _ _ d => part.symm ▸ d.1.left)) grant now split linear fit back
  refine ⟨val,n,rem,eq,hv,done,?_⟩
  intro v e start
  obtain ⟨p,s,ok,step,⟨rep,receipt⟩,_,endOk⟩ := sim v e start
  have keep : Retains (remainingRoots (qs ++ ps) (Yuta.Metatheory.plus rem (waiting qs later))) h s := step
  have saved : Retains (· ∈ qs) h s :=
    keep.right.restrict (fun _ d => remainingRoots.waiting_iff.mpr (.inr d))
  rw [split] at inputs
  exact ⟨p,s,ok,keep.right.restrict (fun _ d => remainingRoots.waiting_iff.mpr (.inl d)),
    ⟨⟨rep,stack.move saved,keep.onUses (fun j d => inputs j d.right),receipt⟩,saved⟩,
    fun _ _ => trivial,endOk⟩

/-- Keep the same protected operands when changing the result
obligation. In particular a recursive call can require provenance. -/
theorem resumeEntry {outer : Ptr → Prop} {qs : List Ptr} {B : Ptr → Prop}
    {x : E V} {k : HeapModel.Act Fn Action Ptr} {R Q : Heap → V → Ptr → Prop}
    (run : (entryModel outer).Rel (Allowed (entryModel outer).allow) h
      (HeapModel.Framed h qs fun s v p => At s v p ∧ R s v p) x k)
    (post : ∀ {s v p}, At s v p → R s v p → Q s v p ∧ B p) :
    (entryModel outer).Rel B h (HeapModel.Framed h qs Q) x k := by
  intro v e start
  obtain ⟨p,s,ok,step,⟨⟨rep,r⟩,kept⟩,_,done⟩ := run v e start
  obtain ⟨q,d⟩ := post rep r
  exact ⟨p,s,ok,step,⟨q,kept⟩,d,done⟩

/-- In the recursive-field rule take qs = fp :: pendingFields.
An in-place result comes from the same outer slot after dropping those
temporary binders. No pointer comparison or provenance premise is needed. -/
theorem fieldEntry {outer start} {qs : List Ptr} {rest : Uses}
    {x : E V} {k : HeapModel.Act Fn Action Ptr} {q : Piece D S t} {l r j n} {R : Heap → Prop}
    (dst : pairDestination P t = some (qs.length + i,l,r,j,n))
    (run : (entryModel outer).Rel (Allowed (entryModel outer).allow) h
      (HeapModel.Framed h qs fun out v p =>
        At out v p ∧ R out ∧ Logical.On out g (qs ++ ps) rest ∧
        ∃ m' a', EntryReceipt P q rest (qs ++ ps) h m a f out p m' a') x k) :
    (entryModel outer).Rel
      (fun p => Allowed (entryModel outer).allow p ∧ TracksOn start ps (.slot i) p)
      h (HeapModel.Framed h qs At) x k := by
  refine resumeEntry run ?_
  rintro s v p rep ⟨_,_,_,_,_,_,_,_,receipt⟩
  rw [dst] at receipt
  obtain ⟨z,hit,rfl,_⟩ := receipt
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hit
  refine ⟨rep,(fun _ _ => trivial),?_⟩
  intro y eq _
  cases eq
  exact hit

/-- The accumulator contains exactly the results of earlier arguments. -/
theorem argumentEntry {outer : Ptr → Prop} {qs : List Ptr}
    {f : ι → E V} {k : ι → HeapModel.Act Fn Action Ptr} {i : ι} {is : List ι}
    {R : Heap → V → Ptr → Prop}
    (run : (entryModel outer).Rel (Allowed (entryModel outer).allow) h
      (HeapModel.Framed h qs fun s v p => At s v p ∧ R s v p) (f i) (k i))
    (tail : ∀ {s v p}, At s v p → R s v p → (entryModel outer).Arguments f k is s (p::qs)) :
    (entryModel outer).Arguments f k (i::is) h qs := by
  rw [HeapModel.Arguments]
  exact resumeEntry run fun rep r => ⟨⟨rep,tail rep r⟩,fun _ _ => trivial⟩

/-- Split the budget before running the first entry. Its unconsumed
inputs and the entire demand of the suffix survive the same step. -/
theorem linkedPart {total later rest : Uses} (ready : Yuta.Typing.Ready D.sig) (q : Piece D S t)
    (fr : FrameFor semantics D true (S.names.map (·.live)) g S ρ (Asked S t q.cost.den))
    (perm : Permits P S) (env : Logical.On h g ps total)
    (part : total = Yuta.Metatheory.plus q.cost.den later)
    (split : total = Yuta.Metatheory.plus ((S.consume t).elim Yuta.Metatheory.zero Yuta.Metatheory.delta) rest)
    (last : ∀ j, P.names[j]? = some (.pass .linear) → Last total j)
    (fit : Logical.Layout P ps total h m a f) (back : BackedSize h.size m) :
    ∃ x r out m' a', HoldsFor semantics D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧
      Gives ((directEntry P q).runAt ps h) (r,out) ∧ At out x r ∧
      Logical.On out g ps rest ∧ Retains (remainingRoots ps rest) h out ∧
      EntryReceipt P q rest ps h m a f out r m' a' := by
  have now : Logical.On h g ps q.cost.den := fun j d => env j (part.symm ▸ d.left)
  obtain ⟨val,n,hv,done,sim⟩ := entrySimulation ready q fr perm now split last fit back
  obtain ⟨r,out,run,step,⟨rep,m',a',receipt⟩,_⟩ := sim val done trivial
  have kept : Logical.On h g ps rest := by
    rw [split] at env
    exact fun j d => env j d.right
  exact ⟨val,r,out,m',a',hv,observe_ok.mp run,rep,step.onUses kept,step,receipt⟩

/-- All terms, including a grant at any index. The conclusion records
the stronger postcondition whenever the generated entry can overwrite. -/
theorem linkedPhysical (ready : Yuta.Typing.Ready D.sig) (q : Issued D S t)
    (fr : FrameFor semantics D true (S.names.map (·.live)) g S ρ (Asked S t q.cost.den))
    (perm : Permits P S) (env : Logical.On h g ps q.cost.den)
    (fit : Logical.Layout P ps q.cost.den h m a f) (back : BackedSize h.size m) :
    ∃ x r out m' a', HoldsFor semantics D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧
      Gives ((directEntry P (.ofIssued q)).runAt ps h) (r,out) ∧ At out x r ∧
      Logical.On out g ps q.remaining ∧ EntryReceipt P (.ofIssued q) q.remaining ps h m a f out r m' a' := by
  obtain ⟨x,r,out,m',a',hx,run,rep,kept,_,receipt⟩ :=
    linkedPart ready (.ofIssued q) fr perm env (Yuta.Metatheory.plusZero _).symm q.partition
      (fun _ l => linearLast q.budget (perm _ l)) fit back
  exact ⟨x,r,out,m',a',hx,run,rep,kept,receipt⟩

/-- Run a checked continuation after an in-place constructor. The
continuation may itself overwrite a different slot or the new result.
The frame, environment and ownership layout at the join are derived. -/
theorem bindPhysical {total later future : Uses} {body : Expr}
    (ready : Yuta.Typing.Ready D.sig) (q : Piece D S t)
    (next : Piece D (S.bind ⟨.pass .linear,q.ty⟩) body)
    (dst : pairDestination P t ≠ none)
    (part : total = Yuta.Metatheory.plus q.cost.den later) (cap : Yuta.Typing.Budget S.frame total)
    (bill : Yuta.Metatheory.push 1 (S.remaining t total) = Yuta.Metatheory.plus next.cost.den future)
    (fr : FrameFor semantics D true (S.names.map (·.live)) g S ρ
      (fun j => Asked S t q.cost.den j ∨ used (S.remaining t total) j))
    (perm : Permits P S) (env : Logical.On h g ps total)
    (fit : Logical.Layout P ps total h m a f) (back : BackedSize h.size m) :
    let bind := Binder.mk (.pass .linear) q.ty
    ∃ y r out m' a', HoldsFor semantics D true y
        (Yuta.Metatheory.run (Yuta.Metatheory.Sub.put ρ (Yuta.Metatheory.run ρ (S.at_ t))) ((S.bind bind).at_ body)) ∧
      Gives (((directEntry P q).runAt ps h).bind fun (p,s) =>
        (directEntry (P.bind bind) next).runAt (p::ps) s) (r,out) ∧
      At out y r ∧ ClosedHeap out ∧ Trace m a m' a' ∧ BackedSize out.size m' ∧
      Research.Ownership.Valid m' a' f ∧
      ∃ x p s, HoldsFor semantics D true x (Yuta.Metatheory.run ρ (S.at_ t)) ∧
        Gives ((directEntry P q).runAt ps h) (p,s) ∧ Logical.On out (x::g) (p::ps) future ∧
        Retains (remainingRoots (p::ps) future) s out := by
  let b : Binder := ⟨.pass .linear,q.ty⟩
  have split := TermOK.partitionOfBudget (t := t) cap
  have last : ∀ j, P.names[j]? = some (.pass .linear) → Last total j :=
    fun _ l => linearLast cap (perm _ l)
  obtain ⟨x,p,s,m₁,a₁,hx,run,rep,rest,_,_,tr,bk,_,receipt⟩ :=
    linkedPart ready q (fr.use id (fun _ _ d => .inl d)) perm env part split last fit back
  obtain ⟨⟨i,l,r,j,k⟩,hit⟩ := Option.ne_none_iff_exists'.mp dst
  rw [hit] at receipt
  obtain ⟨_,_,_,_,_,_,_,_,layout⟩ := receipt
  have stack : Suspended D s S P ρ (S.remaining t total) (S.bind b) (P.bind b)
      (Yuta.Metatheory.Sub.put ρ (Yuta.Metatheory.run ρ (S.at_ t))) (Yuta.Metatheory.push 1 (S.remaining t total)) [x] [p] :=
    .bind (t := t) (mode := .pass .linear) .fresh .nil q.typed q.formed hx rep (by decide)
  obtain ⟨full,allowed,args,nextLast⟩ := stack.extend ready
    (fr.use id (fun _ _ d => .inr d)) perm rest
    (IssuedMemory.partLast last (split.trans (Yuta.Metatheory.plusComm _ _)))
  have frame := full.use (on' := true) (P' := Asked (S.bind b) body next.cost.den)
    id (fun _ _ d => bill.symm ▸ d.1.left)
  obtain ⟨rem,_,residual⟩ := IssuedMemory.partitionUse next.admit bill
  obtain ⟨y,r,out,m',a',hy,run',rep',kept,step,closed,tr',bk',valid,_⟩ :=
    linkedPart ready next frame allowed args bill residual nextLast layout bk
  exact ⟨y,r,out,m',a',hy,run.bind run',rep',closed,appendTrace tr tr',bk',valid,
    x,p,s,hx,run,(fun j d => kept j d.right),step.right⟩

#print axioms bindPhysical

/-- A client at the introduction rule calls pairInto directly. The
derivation, the source term and the choice of entry occur only in the
proof. In particular there is no dynamic test on the two addresses. -/
theorem pairInto_safe (ready : Yuta.Typing.Ready D.sig) (j k : Fin 2)
    (q : Issued D S (.split (.var i) motive (.pack (.sigma b c A B) (.var j.val) (.var k.val))))
    (lin : P.names[i]? = some (.pass .linear))
    (fr : FrameFor semantics D true (S.names.map (·.live)) g S ρ
      (Asked S (.split (.var i) motive (.pack (.sigma b c A B) (.var j.val) (.var k.val))) q.cost.den))
    (perm : Permits P S) (env : Logical.On h g ps q.cost.den)
    (fit : Logical.Layout P ps q.cost.den h m a f) (back : BackedSize h.size m) :
    let (r,out) := ((pairInto i b.live c.live j k).runAt ps h).get trivial
    ∃ x z, HoldsFor semantics D true x (Yuta.Metatheory.run ρ (S.at_
        (.split (.var i) motive (.pack (.sigma b c A B) (.var j.val) (.var k.val))))) ∧
      ps[i]?.getD none = some z ∧ r = some z ∧ out.size = h.size ∧ At out x r ∧
      Logical.On out g ps q.remaining ∧ ClosedHeap out ∧
      Trace m a (renewed m z) (renew m a z) ∧ renew m a z z ≠ a z ∧
      BackedSize out.size (renewed m z) ∧
      Logical.Layout (P.bind ⟨.pass .linear,q.ty⟩) (r::ps) (Yuta.Metatheory.push 1 q.remaining)
        out (renewed m z) (renew m a z) f := by
  obtain ⟨x,r,out,m',a',value,run,rep,rest,closed,tr,bk,_,post⟩ :=
    linkedPhysical ready q fr perm env fit back
  rw [pairEntry j k q lin] at run
  simp only [pairDestination,j.isLt,k.isLt,↓reduceDIte,Scope.consume,subject,
    Option.filter,lin,beq_self_eq_true,↓reduceIte,Option.map_some] at post
  obtain ⟨z,slot,ptr,size,rfl,rfl,fresh,_,layout⟩ := post
  obtain ⟨_,eq⟩ := run
  rw [show ((pairInto i b.live c.live j k).runAt ps h).get trivial = (r,out) from eq]
  exact ⟨x,z,value,slot,ptr,size,rep,rest,closed,tr,fresh,bk,layout⟩

#print axioms entrySimulation
#print axioms pairInto_safe
#print axioms linkedPhysical
end IssuedRun
end AutoRegion.Joint.Closure
