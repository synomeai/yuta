import Yuta.Ownership_JointRuns
import Yuta.Ownership_Ownership

namespace AutoRegion.Joint
open Yuta.Term Research.Ownership

-- The array holds the full payload. Its index is the payload handle in
-- the existing ownership model. Generations and rights are proof-only.
def BackedSize (n : Nat) (m : Heap) :=
  ∀ i : Nat, (m i).value = if i < n then some i else none

abbrev Backed (s : Store) := BackedSize s.size

abbrev OwnRange (lo hi : Nat) (a : Rights) :=
  HoldsAll a (fun i => lo ≤ i ∧ i < hi)

variable {h s : Store} {m m' : Heap} {a b f : Rights}

/-- A live ticket identifies the exact cell when payloads are array indices. -/
theorem BackedSize.cell {n i g} (back : BackedSize n m) (live : active m i = some g) :
    i < n ∧ m i = ⟨g,some i⟩ := by
  rw [active,back] at live
  split at live
  · rename_i lt
    refine ⟨lt,?_⟩
    change Cell.mk (m i).gen (m i).value = _
    rw [show (m i).gen = g from Option.some.inj live,back,ite_eq_left lt]
  · contradiction

theorem appendTrace {z c} (x : Trace m a m' b) (y : Trace m' b z c) :
    Trace m a z c := by
  induction x with
  | done => exact y
  | more step _ ih => exact .more step (ih y)

/-- The linear ownership proof only uses the two allocation boundaries.
The payload can be a value, a label or a closure. -/
theorem allocateRange {lo hi : Nat} (g : lo ≤ hi) (back : BackedSize lo m) (ok : Valid m a f) :
    ∃ m' b, Trace m a m' b ∧ BackedSize hi m' ∧ OwnRange lo hi b ∧
      ∀ i : Nat, i < lo → m' i = m i ∧ b i = a i := by
  induction g with
  | refl => exact ⟨m,a,.done,back,fun _ hit => False.elim (Nat.not_lt_of_ge hit.1 hit.2),fun _ _ => ⟨rfl,rfl⟩⟩
  | @step t prev ih =>
    obtain ⟨old,r,tr,rep,owned,kept⟩ := ih
    have empty : (old t).value = none := by rw [rep]; simp
    have step : alloc old r t t =
        some (write old t t,put r t (some (old t).gen)) := by
      simp [alloc,empty,write]
    obtain ⟨_,ticket,val,away⟩ := allocValid (traceValid tr ok).1 step
    refine ⟨_,_,appendTrace tr (.more (.issue step) .done),?_,?_,?_⟩
    · intro i
      by_cases same : i = t
      · subst i; simpa using val
      · rw [(away i same).1,rep]
        split <;> split <;> first | rfl | omega
    · rintro i ⟨l,r'⟩
      by_cases same : i = t
      · subst i; exact ⟨_,ticket⟩
      · rw [(away i same).2]
        exact owned i ⟨l,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r') same⟩

    · intro i lt
      obtain ⟨x,y⟩ := away i (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt prev))
      exact ⟨x.trans (kept i lt).1,y.trans (kept i lt).2⟩

-- The program shrinks an array. The following individual disposals are
-- a proof in the existing cell model, not a runtime search for owners.
theorem reclaimRange {lo hi : Nat} (g : lo ≤ hi) (back : BackedSize hi m)
    (owned : OwnRange lo hi a) :
    ∃ m' b, Trace m a m' b ∧ BackedSize lo m' ∧
      ∀ i, i < lo → m' i = m i ∧ b i = a i := by
  induction g generalizing m a with
  | refl => exact ⟨m,a,.done,back,fun _ _ => ⟨rfl,rfl⟩⟩
  | @step t prev ih =>
    obtain ⟨_,ticket⟩ := owned t ⟨prev,Nat.lt_succ_self _⟩
    have rep : BackedSize t (free m t) := by
      intro i
      by_cases same : i = t
      · subst i; simp [free,put]
      · simp only [free,put,same,ite_false,back i]
        split <;> split <;> first | rfl | omega
    have rest : OwnRange lo t (put a t none) :=
      owned.remove (fun _ hit => ⟨hit.1,Nat.lt_succ_of_lt hit.2⟩) (fun hit => Nat.lt_irrefl _ hit.2)
    obtain ⟨m',b,tr,rep',kept⟩ := ih rep rest
    refine ⟨m',b,.more (.dispose ticket) tr,rep',?_⟩
    intro i lt
    have ne : i ≠ t := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt prev)
    simpa [free,put,ne] using kept i lt

/-- The frame has no tickets beyond the old array. Every new live
cell therefore belongs to the local owner. -/
theorem BackedSize.ownRange {lo hi} (start : BackedSize lo m) (before : Valid m a f)
    (finish : BackedSize hi m') (after : Valid m' b f) : OwnRange lo hi b := by
  rintro i ⟨l,u⟩
  have vacant : (m i).value = none := by rw [start,ite_eq_right (Nat.not_lt.mpr l)]
  exact ⟨(m' i).gen,(after.comm.remaining (before.vacant_iff.mp vacant).2).trans
    (by rw [active,finish,ite_eq_left u]; rfl)⟩

/-- A peak and a return are witnessed by two traces. Every original
cell survives both, with its original ticket. -/
def Accounted {α : Type} (start peak out : Array α) : Prop :=
  start.size ≤ out.size ∧ out.size ≤ peak.size ∧
  ∀ m a f, BackedSize start.size m → Valid m a f →
    ∃ t u m' b, Trace m a t u ∧ BackedSize peak.size t ∧
      Trace t u m' b ∧ BackedSize out.size m' ∧
      ∀ i, i < start.size → m' i = m i ∧ b i = a i

theorem Accounted.ownership {α : Type} {start peak out : Array α}
    (account : Accounted start peak out) (back : BackedSize start.size m) (ok : Valid m a f) :
    ∃ t u m' b, Trace m a t u ∧ BackedSize peak.size t ∧
      Valid t u f ∧ OwnRange start.size peak.size u ∧
      Trace t u m' b ∧ BackedSize out.size m' ∧ Valid m' b f ∧
      OwnRange start.size out.size b ∧
      ∀ i, i < start.size → m' i = m i ∧ b i = a i := by
  obtain ⟨t,u,m',b,up,now,down,final,kept⟩ := account.2.2 m a f back ok
  have top := (traceValid up ok).1
  have endOk := (traceValid down top).1
  exact ⟨t,u,m',b,up,now,top,back.ownRange ok now top,down,final,endOk,
    back.ownRange ok final endOk,kept⟩

/-- The cell representation only enters through the three array sizes. -/
theorem accountRange {α : Type} {start peak out : Array α}
    (lo : start.size ≤ out.size) (hi : out.size ≤ peak.size) : Accounted start peak out := by
  refine ⟨lo,hi,?_⟩
  intro m a f back ok
  obtain ⟨t,u,up,now,own,earlier⟩ := allocateRange (Nat.le_trans lo hi) back ok
  obtain ⟨m',b,down,final,kept⟩ := reclaimRange hi now fun i hit => own i ⟨Nat.le_trans lo hit.1,hit.2⟩
  refine ⟨t,u,m',b,up,now,down,final,?_⟩
  intro i lt
  rw [(kept i (Nat.lt_of_lt_of_le lt lo)).1,(kept i (Nat.lt_of_lt_of_le lt lo)).2]
  exact earlier i lt

open Surface.Machine

/-- The initial ownership state, raw evaluation and the worker's trim.
All accounting for the peak and returned array follows from these facts. -/
structure Result (h : Store) (m : Heap) (a f : Rights) (v : Value)
    (raw answer : E (Ptr × Store)) : Prop where
  closed : Closed h
  backed : Backed h m
  valid : Valid m a f
  run : ∃ p all, raw = .ok (p,all) ∧ answer = .ok (p,trim h p all) ∧
    Grows h all ∧ Rep all v p

theorem Result.trimmed {v raw answer} (r : Result h m a f v raw answer) :
    ∃ p all out, raw = .ok (p,all) ∧ answer = .ok (p,out) ∧
      Grows h out ∧ Grows out all ∧ out.size = max h.size (limit p) ∧ Rep out v p := by
  obtain ⟨p,all,step,done,grow,rep⟩ := r.run
  obtain ⟨left,right⟩ := grow.slice (Nat.le_max_left h.size (limit p))
  exact ⟨p,all,_,step,done,left,right,
    Array.size_shrink.trans (Nat.min_eq_left (Nat.max_le.mpr ⟨grow.size,rep.bound⟩)),
    rep.cut (left.closed r.closed) (Nat.le_max_right _ _)⟩

theorem Result.rep {v raw p s} (r : Result h m a f v raw (.ok (p,s))) : Rep s v p := by
  obtain ⟨_,_,_,_,e,_,_,_,rep⟩ := r.trimmed
  cases e
  exact rep

/-- The physical receipt is a consequence of the two growth bounds. -/
theorem Result.account {v raw answer} (r : Result h m a f v raw answer) :
    ∃ p all out peak issued m' b,
      raw = .ok (p,all) ∧ answer = .ok (p,out) ∧
      Grows h out ∧ Grows out all ∧ out.size = max h.size (limit p) ∧ Rep out v p ∧
      Trace m a peak issued ∧ Backed all peak ∧ Trace peak issued m' b ∧
      Backed out m' ∧ Valid m' b f ∧ OwnRange h.size out.size b ∧
      (∀ i k, f i = some k → m' i = m i) ∧
      (∀ i, i < h.size → m' i = m i ∧ b i = a i) := by
  obtain ⟨p,all,out,step,done,left,right,size,rep⟩ := r.trimmed
  obtain ⟨peak,issued,m',b,up,bk,_,_,down,final,valid,own,kept⟩ :=
    (accountRange left.size right.size).ownership r.backed r.valid
  exact ⟨p,all,out,peak,issued,m',b,step,done,left,right,size,rep,up,bk,down,final,
    valid,own,(traceValid (appendTrace up down) r.valid).2.1,kept⟩

theorem realizeOn {A : Nat → Prop} {n g ps c v} (env : Many h g ps) (base : Closed h) (back : Backed h m)
    (ok : Valid m a f) (ev : evalAt n g c = .ok v) (roots : AllowedAll A ps) (w : Available A h) :
    Result h m a f v ((eval n ps c).run h) (run n ps c h) ∧
    ∃ p s, run n ps c h = .ok (p,s) ∧ Produced A h ps c p ∧ Available A s := by
  obtain ⟨p,all,step,grow,rep,outRoot,outStore⟩ := (joint n).1 env roots c v ev w
  change (eval n ps c).run h = .ok (p,all) at step
  have done : run n ps c h = .ok (p,trim h p all) := by unfold run; rw [step]; rfl
  exact ⟨⟨base,back,ok,p,all,step,done,grow,rep⟩,p,_,done,outRoot,
    outStore.shrink w (Nat.le_max_left _ _)⟩

theorem realize {n g ps c v} (env : Many h g ps) (base : Closed h) (back : Backed h m)
    (ok : Valid m a f) (ev : evalAt n g c = .ok v) :
    Result h m a f v ((eval n ps c).run h) (run n ps c h) := by
  exact (realizeOn (A := fun _ => True) env base back ok ev
    (fun _ _ _ _ => trivial) ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩).1

/-- A physical step may reuse cells. At every unchanged generation the old
box and its whole reachable value survive. The generation is proof-only. -/
structure Transition (h : Store) (m : Heap) (a : Rights)
    (s : Store) (m' : Heap) (b : Rights) : Prop where
  trace : Trace m a m' b
  backed : Backed s m'
  closed : Closed s
  keep : Preserves h s (fun p => ∀ i, p = some i → (m' i).gen = (m i).gen)

theorem Transition.refl (back : Backed h m) (base : Closed h) : Transition h m a h m a :=
  ⟨.done,back,base,fun e _ => ⟨e,fun _ _ _ _ => rfl⟩⟩

theorem Transition.trans {out z c} (x : Transition h m a s m' b)
    (y : Transition s m' b out z c) (ok : Valid m a f) : Transition h m a out z c := by
  refine ⟨appendTrace x.trace y.trace,y.backed,y.closed,?_⟩
  intro i box load same
  have eq := same i rfl
  have mid := x.trace.genBetween y.trace ok eq
  obtain ⟨read,left⟩ := x.keep load (by intro _ e; cases e; exact mid)
  obtain ⟨final,right⟩ := y.keep read (by intro _ e; cases e; exact eq.trans mid.symm)
  exact ⟨final,fun p e j atJ => (right p e j atJ).trans (left p e j atJ)⟩

/-- The caller keeps the actual payload, including nested fields and
captured environments. The ownership trace alone only fixes the handle. -/
theorem Transition.frame (step : Transition h m a s m' b) (back : Backed h m) (ok : Valid m a f) :
    Valid m' b f ∧ ∀ i k, f i = some k →
      m' i = m i ∧ s[i]? = h[i]? ∧ ∀ v, Rep h v (some i) → Rep s v (some i) := by
  obtain ⟨valid,kept,_⟩ := traceValid step.trace ok
  refine ⟨valid,?_⟩
  intro i k own
  have eq := kept i k own
  have live : ∀ j, some i = some j → (m' j).gen = (m j).gen := by
    intro _ e; cases e; rw [eq]
  have read := Array.getElem?_eq_getElem (back.cell (ok.comm.exclusive own).2).1
  exact ⟨eq,(step.keep read live).1.trans read.symm,fun _ rep =>
    rep.move (live := fun p => ∀ j, p = some j → (m' j).gen = (m j).gen) step.keep live⟩

/-- The original append/shrink evaluator is one instance. Its stronger
prefix and peak bounds remain available through Result. -/
theorem Result.transition {v raw answer} (r : Result h m a f v raw answer) :
    ∃ p out final rights, answer = .ok (p,out) ∧ Rep out v p ∧
      Transition h m a out final rights ∧ Grows h out ∧
      OwnRange h.size out.size rights ∧ (∀ i, i < h.size → rights i = a i) := by
  obtain ⟨p,_,out,_,_,final,rights,_,done,grow,_,_,rep,up,_,down,bk,_,own,_,old⟩ := r.account
  refine ⟨p,out,final,rights,done,rep,⟨appendTrace up down,bk,grow.closed r.closed,?_⟩,grow,
    own,fun i lt => (old i lt).2⟩
  intro i box read _
  refine ⟨grow.read read,?_⟩
  rintro _ child j rfl
  rw [(old j (r.closed read _ child)).1]

-- Returning a borrowed pointer (or no pointer) restores the exact input
-- array. The address may still be used after the whole suffix is gone.
theorem Result.borrowed {v raw p out} (r : Result h m a f v raw (.ok (p,out)))
    (old : limit p ≤ h.size) : out = h ∧ Rep h v p := by
  obtain ⟨q,_,endStore,_,e,grow,_,size,rep⟩ := r.trimmed
  cases e
  rw [Nat.max_eq_left old] at size
  have eq : h = out := by
    apply Array.ext size.symm
    intro i hi ho
    exact Option.some.inj ((grow.read (Array.getElem?_eq_getElem hi)).symm.trans
      (Array.getElem?_eq_getElem ho))
  exact ⟨eq.symm,eq.symm ▸ rep⟩

-- Lift any existing strict Machine correctness theorem, irrespective of
-- which source typing or module derivation produced it.
theorem liftRuns {g ps c} {P : Value → Prop}
    (r : Runs (fun n => evalAt n g c) P) (env : Many h g ps)
    (base : Closed h) (back : Backed h m) (ok : Valid m a f) :
    ∃ v, P v ∧ ∃ n, ∀ k ≥ n, evalAt k g c = .ok v ∧
      Result h m a f v ((eval k ps c).run h) (run k ps c h) := by
  obtain ⟨v,hv,n,ev⟩ := r
  exact ⟨v,hv,n,fun k l => ⟨ev k l,realize env base back ok (ev k l)⟩⟩

open Yuta.Admission

-- The existing typed termination proof supplies the very same value and
-- depth. No second induction on typing, recursion or normalization.
theorem evalCodeRuns {D : Fams} (T : Table D) {is r g ps}
    (built : Built D is) (whole : Whole is) (loaded : Loaded D is r g)
    {t} (issued : Issued D (scope is) t) (asks : ∀ i, Reads t i → r.getD i false = true)
    (env : Many h g ps) (base : Closed h) (back : Backed h m) (ok : Valid m a f) :
    let code := issued.output.code (is.map (·.mode.live))
    ∃ v, Holds D true v ((scope is).at_ t) ∧ ∃ n, ∀ k ≥ n,
      evalAt k g code = .ok v ∧
      Result h m a f v ((eval k ps code).run h) (run k ps code h) := by
  have fits : ∀ i b, (is.map Item.mode)[i]? = some b → used issued.cost.den i → b.live = true := by
    intro i b e d
    exact fitsLive (u := fun _ => issued.cost.den i) (issued.budget i ⟨b,.univ 0⟩
      (by simp only [Scope.frame,namesOf,List.getElem?_map,e,Option.map_some])) d
  exact liftRuns (Surface.Machine.evalRuns (R := Surface.Machine.reference) T built whole loaded issued.typed
    issued.admit asks fits (issued.output.emits _)) env base back ok

-- A complete region can also be returned after the last observation.
-- No pointer produced by that observation may escape this boundary.
theorem Result.close {v raw answer} (r : Result h m a f v raw answer) :
    ∃ p out m' b final rights, answer = .ok (p,out) ∧ Rep out v p ∧
      Trace m a m' b ∧ Trace m' b final rights ∧ Backed h final ∧ Valid final rights f ∧
      ∀ i, i < h.size → final i = m i ∧ rights i = a i := by
  obtain ⟨p,_,out,_,_,m',b,_,result,grow,_,_,rep,up,_,down,back,_,own,_,old⟩ := r.account
  obtain ⟨final,rights,release,bk,kept⟩ := reclaimRange grow.size back own
  have tr := appendTrace up down
  refine ⟨p,out,m',b,final,rights,result,rep,tr,release,bk,
    (traceValid (appendTrace tr release) r.valid).1,?_⟩
  intro i l
  exact ⟨(kept i l).1.trans (old i l).1,(kept i l).2.trans (old i l).2⟩

theorem closed {D : Fams} (T : Table D) {t} (issued : Issued D (scope []) t) :
    let code := issued.output.code []
    ∃ v, Holds D true v ((scope []).at_ t) ∧ ∃ n, ∀ k ≥ n,
      evalAt k [] code = .ok v ∧ Result #[] empty noneHeld noneHeld v
        ((eval k [] code).run #[]) (run k [] code #[]) := by
  have l : Loaded D [] (Surface.Machine.free t) [] :=
    ⟨rfl,by simp,by simp⟩
  exact evalCodeRuns T .nil (by simp [Whole]) l issued (fun _ a => a) .nil
    (by intro i b e; simp at e) (by simp [Backed,BackedSize,empty]) initial

#print axioms realize
#print axioms Result.account
#print axioms Result.borrowed
#print axioms Result.close
#print axioms closed
#print axioms evalCodeRuns
end AutoRegion.Joint
