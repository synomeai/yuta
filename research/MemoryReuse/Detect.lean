import research.MemoryReuse.Scan
namespace Yuta.Memory.Sized
open Recycling (Store)
open Model
open YutaUsage (Mode)

def enterAt (bs : List (List Op)) (ops : List Op) (xs : List Slot) (id : Nat) :=
  bs[id]?.map (fun body => (body ++ ops,xs))

def openAt (bs : List (List Op)) (ops : List Op) (xs : List Slot)
    (op : Op) (k : Kind) (fs : List Slot) : Option (List Op × List Slot) :=
  match op,k with
  | .elim key arms,.node fam j =>
    if key != fam then none else
    match arms[j]? with
    | some (id,n) => if fs.length != n then none else enterAt bs ops (fs ++ xs) id
    | none => none
  | .split l r,.pair =>
    if fs.length != ([l,r].filter Mode.live).length then none else some (ops,fs ++ xs)
  | .app,.fn m id =>
    if !m.live then enterAt bs ops (fs ++ xs) id else
      match xs with
      | [] => none
      | x::rest => enterAt bs ops (⟨m,x.val⟩::(fs ++ rest)) id
  | _,_ => none

theorem open_eq {bs ops xs op k fs code stack h i}
    (e : cell h i = some ⟨k,fs,none⟩)
    (hit : openAt bs ops xs op k fs = some (code,stack)) :
    Yuta.Memory.step (.active ⟨bs,op::ops,⟨linear,.ptr i⟩::xs,h,[]⟩) =
      .active ⟨bs,code,stack,h.set i none,[]⟩ := by
  have un : unpack h (.ptr i) = .ok (h.set i none,⟨k,fs,none⟩) := by
    simp [unpack,Yuta.Memory.unpackWith,Yuta.Memory.read,Yuta.Memory.release,getCell e,
      bind,Except.bind,pure,Except.pure]
  cases op <;> cases k <;> simp only [openAt] at hit <;> try contradiction
  case split.pair =>
    split at hit
    · contradiction
    · rename_i len
      cases hit
      simp at len
      simp [Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,Yuta.Memory.execute,
        Yuta.Memory.executeWith,un,bind,Except.bind,pure,Except.pure,len]
  case elim.node =>
    split at hit
    · contradiction
    · rename_i keys
      split at hit
      · rename_i id n arm
        split at hit
        · contradiction
        · rename_i len
          obtain ⟨body,get,eq⟩ := Option.map_eq_some_iff.mp hit
          cases eq
          simp only [Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,Yuta.Memory.execute,
            Yuta.Memory.executeWith,un,bind,Except.bind,pure,Except.pure,keys,arm,len,
            Yuta.Memory.enter,get,↓reduceIte,Bool.false_eq_true]
          <;> rfl
      · contradiction
  case app.fn =>
    split at hit
    · rename_i off
      obtain ⟨body,get,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      simp only [Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,Yuta.Memory.execute,
        Yuta.Memory.executeWith,un,bind,Except.bind,pure,Except.pure,off,Yuta.Memory.enter,get,↓reduceIte]
      <;> rfl
    · rename_i on
      split at hit
      · contradiction
      · obtain ⟨body,get,eq⟩ := Option.map_eq_some_iff.mp hit
        cases eq
        simp only [Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,Yuta.Memory.execute,
          Yuta.Memory.executeWith,un,bind,Except.bind,pure,Except.pure,on,Yuta.Memory.enter,get]
        <;> rfl

structure Hit where
  cost : Nat
  index : Nat
  need : Nat
  capacity : Nat
  result : RState

def rebuild (s : Pool) (bs : List (List Op)) (i : Nat) (p : Plan) : Hit :=
  ⟨p.preceding+2,i,p.box.fields.length,capacityAt i s.bins,
    .active ⟨bs,p.code,⟨linear,.ptr s.next⟩ :: p.stack,s.renew i p.box,[]⟩⟩

def detect : RState → Option Hit
  | .active ⟨bs,op::ops,⟨.pass .linear,.ptr i⟩::xs,s,[]⟩ =>
    match s.get i with
    | some (some ⟨k,fs,none⟩) =>
      match openAt bs ops xs op k fs with
      | some (code,stack) =>
        match scan code stack with
        | some p => if p.box.fields.length ≤ capacityAt i s.bins then
                       some (rebuild s bs i p) else none
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- Every success writes one fitting, exclusive slot. All other bins
    have exactly their previous contents and positions. -/
def Writes (s : RState) (a : Hit) :=
  ∃ (before after : List Bin) (x : Bin) (old new : Box) (f g : RFrame),
    s = .active f ∧ a.result = .active g ∧
    f.heap.bins = before ++ x :: after ∧ Bin.data x = some (a.index,old) ∧
    Box.refs old = none ∧ a.capacity = x.capacity ∧
    a.need = new.fields.length ∧ a.need ≤ a.capacity ∧
    g.heap.bins = before ++ ⟨x.capacity,some (f.heap.next,new)⟩ :: after ∧
    cell (heapOf s.view) a.index = some old ∧
    (∃ r, roots s.view = .ptr a.index :: r) ∧
    cell (heapOf a.result.view) a.index = none

theorem detect_ok {s a} (hit : detect s = some a) :
    0 < a.cost ∧ Writes s a ∧ a.result.view = run a.cost s.view := by
  unfold detect at hit
  split at hit
  · rename_i bs op ops i xs h
    split at hit
    · rename_i k fs found
      split at hit
      · rename_i code stack start
        split at hit
        · rename_i p scanned
          split at hit
          · rename_i fit
            cases hit
            have e : cell h.view i = some ⟨k,fs,none⟩ := by simp [cell,get_eq,found]
            obtain ⟨_,w⟩ := List.getElem?_eq_some_iff.mp (getCell e)
            have existsCap : Store.lookup i (raw h.bins) = some ⟨k,fs,none⟩ := by
              simpa [Pool.view,Pool.store,Store.view] using w
            obtain ⟨pre',y,post',eq',old',width,same'⟩ := target existsCap h.next p.box
            refine ⟨Nat.zero_lt_succ _,?_,?_⟩
            · refine ⟨pre',post',y,_,p.box,_,_,rfl,rfl,eq',old',rfl,width,rfl,fit,same',e,⟨_,rfl⟩,?_⟩
              change cell (h.renew i p.box).view i = none
              rw [renew_view e]
              have lt := (List.getElem?_eq_some_iff.mp (getCell e)).choose
              unfold cell
              rw [List.getElem?_append_left (by simpa using lt)]
              exact setHere e none
            · change _ = run ((p.preceding+1)+1) (.active ⟨bs,op::ops,⟨linear,.ptr i⟩::xs,h.view,[]⟩)
              rw [run,open_eq e start,scan_eq scanned]
              simp [rebuild,RState.view,RFrame.view,renew_view e,Plan.result]
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- This is completeness for the supported window, not global liveness
    analysis. On an unsupported operator the ordinary VM remains available. -/
theorem recognized {bs ops xs op k fs i code stack p} {h : Pool}
    (get : cell h.view i = some ⟨k,fs,none⟩)
    (start : openAt bs ops xs op k fs = some (code,stack))
    (scanned : scan code stack = some p)
    (fit : p.box.fields.length ≤ capacityAt i h.bins) :
    detect (.active ⟨bs,op::ops,⟨linear,.ptr i⟩::xs,h,[]⟩) = some (rebuild h bs i p) := by
  have found := getCell get
  rw [get_eq] at found
  simp [detect,found,start,scanned,fit]

def optimized (s : RState) (fuel : Nat) : RState :=
  match fuel with
  | 0 => s
  | n+1 =>
    match detect s with
    | some a =>
      if 0 < a.cost ∧ a.cost ≤ n+1 then optimized a.result (n+1-a.cost)
      else optimized (step (fun _ => false) s) n
    | none => optimized (step (fun _ => false) s) n
termination_by fuel
decreasing_by all_goals omega

theorem optimized_eq (s : RState) (fuel : Nat) :
    (optimized s fuel).view = run fuel s.view := by
  induction fuel using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [optimized.eq_def]
    cases n with
    | zero => rfl
    | succ n =>
      have one : (optimized (step (fun _ => false) s) n).view = run (n+1) s.view := by
        rw [ih n (by omega),step_eq,fastStep_eq (by intros; contradiction)]
        rfl
      dsimp only
      split
      · rename_i a hit
        split
        · rw [ih (n+1-a.cost) (by omega),(detect_ok hit).2.2,← Model.run_add,
            show a.cost+(n+1-a.cost) = n+1 by omega]
        · exact one
      · exact one

/-- All future observations, including continuation calls, are preserved. -/
theorem future {s a} (hit : detect s = some a) (fuel : Nat) :
    (optimized a.result fuel).view = run (a.cost+fuel) s.view := by
  rw [optimized_eq,(detect_ok hit).2.2,Model.run_add]

/-- Source-derived non-shareability suffices for the exclusivity test. -/
def Coverage (sig : _root_.Yuta.Typing.Sig) (t : Yuta.Term.Expr) (p : Program) :=
  ∃ names ty, Origin sig t p names ty ∧
    ∀ n bs op ops i xs (h : Pool) k fs refs code stack q,
      optimized (init p) n = .active ⟨bs,op::ops,⟨linear,.ptr i⟩::xs,h,[]⟩ →
      cell h.view i = some ⟨k,fs,refs⟩ → ¬ shareAt sig ty i →
      openAt bs ops xs op k fs = some (code,stack) →
      scan code stack = some q → q.box.fields.length ≤ capacityAt i h.bins →
      detect (optimized (init p) n) = some (rebuild h bs i q)

theorem coverage {sig t p} (g : Guarantees sig t p) : Coverage sig t p := by
  obtain ⟨names,ty,origin,policy⟩ := g.2.2.2.2
  refine ⟨names,ty,origin,?_⟩
  intro n bs op ops i xs h k fs refs code stack q state e no start scanned fit
  have eq : (optimized (init p) n).view = run n (Yuta.Memory.init p) := optimized_eq _ _
  have priv := (policy n).2.2
  rw [← eq,state] at priv
  have unique : refs = none := (priv i _ e no).1
  subst refs
  rw [state]
  exact recognized e start scanned fit

/-- The checker, not the caller, supplies the ownership and liveness facts
    at every successful detection. -/
def SafeSites (p : Program) :=
  ∀ n a, let s := optimized (init p) n
    detect s = some a →
    Writes s a ∧
    incoming (heapOf s.view) (roots s.view) a.index = 1 ∧
    (∃ rest, roots s.view = .ptr a.index :: rest ∧
      ¬ Reach (heapOf s.view) rest a.index) ∧
    ¬ Reach (heapOf a.result.view) (roots a.result.view) a.index ∧
    ∀ fuel, (optimized a.result fuel).view =
      run (n+(a.cost+fuel)) (Yuta.Memory.init p)

theorem sites {p} (scheduled : Scheduled p) : SafeSites p := by
  intro n a s hit
  obtain ⟨_,writes,eq⟩ := detect_ok hit
  obtain ⟨_,_,_,old,_,_,_,_,_,_,_,ex,_,_,_,_,e,⟨rest,r⟩,dead⟩ := writes
  have atStep : run n (Yuta.Memory.init p) = s.view := (optimized_eq (init p) n).symm
  have one := ownership scheduled atStep e ex
  refine ⟨(detect_ok hit).2.1,one,⟨rest,r,?_⟩,?_,?_⟩
  · rw [r] at one
    simp only [incoming,List.count_cons_self] at one
    intro reached
    cases reached with
    | root mem =>
      have pos := List.count_pos_iff.mpr mem
      omega
    | field _ get mem =>
      have pos := List.count_pos_iff.mpr (fieldEdge get mem)
      omega
  · obtain ⟨_,ledger⟩ := accounts scheduled (n+a.cost)
    rw [Model.run_add,atStep,← eq] at ledger
    intro reached
    obtain ⟨_,live⟩ := ledger.reachLive reached
    rw [dead] at live
    contradiction
  · intro fuel
    rw [Model.run_add,atStep,future hit]

def Correct (sig : _root_.Yuta.Typing.Sig) (t : Yuta.Term.Expr) (p : Program) :=
  Agreement sig t p ∧ Coverage sig t p ∧ SafeSites p ∧ ∀ n,
    (optimized (init p) n).view = run n (Yuta.Memory.init p) ∧
    ∀ d, observation (optimized (init p) n).view d ↔ observation (run n (Yuta.Memory.init p)) d

theorem generically {sig t p} (g : Guarantees sig t p) : Correct sig t p := by
  refine ⟨automatic g,coverage g,sites g.2.2.2.1,?_⟩
  intro n
  have e : (optimized (init p) n).view = run n (Yuta.Memory.init p) := optimized_eq _ _
  exact ⟨e,fun d => by rw [e]⟩

open Yuta.Term Yuta.Admission
open Surface (Kernel)
def ResultFor (d : Kernel) (t : Expr) :=
  AllResults d.fams.sig ((scope d.module.items).at_ t)
    (Correct d.fams.sig ((scope d.module.items).at_ t))

theorem program {d : Kernel} {t A : Expr} (check : d.accepts t A = true)
    (whole : Whole d.module.items) : ResultFor d (d.entry t) :=
  (Surface.Kernel.memory check whole).map fun _ g => generically g

theorem components {p out : Kernel} {f g t A}
    (path : Link.Chain p out f g) (whole : Whole out.module.items) (ok : p.accepts t A = true) :
    ResultFor out (f (p.entry t)) :=
  AllResults.map (path.finish whole ok) fun _ closed => generically closed.1

#print axioms detect_ok
#print axioms optimized_eq
#print axioms future
#print axioms program
#print axioms components
end Yuta.Memory.Sized
