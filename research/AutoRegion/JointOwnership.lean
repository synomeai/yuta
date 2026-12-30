import JointRuns
import Ownership

namespace AutoRegion.Joint
open UK2 Research.Ownership

-- The array holds the full payload. Its index is the payload handle in
-- the existing ownership model. Generations and rights are proof-only.
def Backed (s : Store) (m : Heap) :=
  ∀ i : Nat, (m i).value = if i < s.size then some i else none

def OwnRange (lo hi : Nat) (a : Rights) :=
  ∀ i : Nat, lo ≤ i → i < hi → ∃ k, a i = some k

variable {h s : Store} {m m' : Heap} {a b f : Rights}

private theorem appendTrace {z c} (x : Trace m a m' b) (y : Trace m' b z c) :
    Trace m a z c := by
  induction x with
  | done => exact y
  | more step _ ih => exact .more step (ih y)

theorem Grows.allocate (g : Grows h s) (back : Backed h m) (ok : Valid m a f) :
    ∃ m' b, Trace m a m' b ∧ Backed s m' ∧ OwnRange h.size s.size b ∧
      ∀ i : Nat, i < h.size → m' i = m i ∧ b i = a i := by
  induction g with
  | refl => exact ⟨m,a,.done,back,fun i l r => by omega,fun _ _ => ⟨rfl,rfl⟩⟩
  | @push t prev box _ ih =>
    obtain ⟨old,r,tr,rep,owned,kept⟩ := ih
    have empty : (old t.size).value = none := by rw [rep]; simp
    have step : alloc old r t.size t.size =
        some (write old t.size t.size,put r t.size (some (old t.size).gen)) := by
      simp [alloc,empty,write]
    obtain ⟨_,ticket,val,away⟩ := allocValid (traceValid tr ok).1 step
    refine ⟨_,_,appendTrace tr (.more (.issue step) .done),?_,?_,?_⟩
    · intro i
      rw [Array.size_push]
      by_cases same : i = t.size
      · subst i; simpa using val
      · rw [(away i same).1,rep]
        split <;> split <;> first | rfl | omega
    · intro i l r'
      rw [Array.size_push] at r'
      by_cases same : i = t.size
      · subst i; exact ⟨_,ticket⟩
      · rw [(away i same).2]
        exact owned i l (by omega)

    · intro i lt
      obtain ⟨x,y⟩ := away i (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt prev.size))
      exact ⟨x.trans (kept i lt).1,y.trans (kept i lt).2⟩

-- The program shrinks an array. The following individual disposals are
-- a proof in the existing cell model, not a runtime search for owners.
theorem Grows.reclaim (g : Grows h s) (back : Backed s m)
    (owned : OwnRange h.size s.size a) :
    ∃ m' b, Trace m a m' b ∧ Backed h m' ∧
      ∀ i, i < h.size → m' i = m i ∧ b i = a i := by
  induction g generalizing m a with
  | refl => exact ⟨m,a,.done,back,fun _ _ => ⟨rfl,rfl⟩⟩
  | @push t prev box _ ih =>
    have le := prev.size
    rw [OwnRange,Array.size_push] at owned
    obtain ⟨_,ticket⟩ := owned t.size le (Nat.lt_succ_self _)
    have rep : Backed t (free m t.size) := by
      intro i
      by_cases same : i = t.size
      · subst i; simp [free,put]
      · simp only [free,put,same,ite_false,back i,Array.size_push]
        split <;> split <;> first | rfl | omega
    have rest : OwnRange h.size t.size (put a t.size none) := by
      intro i l r
      simp only [put,Nat.ne_of_lt r,ite_false]
      exact owned i l (by omega)
    obtain ⟨m',b,tr,rep',kept⟩ := ih rep rest
    refine ⟨m',b,.more (.dispose ticket) tr,rep',?_⟩
    intro i lt
    have ne : i ≠ t.size := by omega
    simpa [free,put,ne] using kept i lt

open Surface.Machine

-- Observe both intermediate allocation and actual return of the suffix.
def Result (h : Store) (m : Heap) (a f : Rights) (v : Value)
    (raw answer : E (Ptr × Store)) : Prop :=
  ∃ p all out peak issued m' b,
    raw = .ok (p,all) ∧ answer = .ok (p,out) ∧
    Grows h out ∧ Grows out all ∧ out.size = max h.size (limit p) ∧ Rep out v p ∧
    Trace m a peak issued ∧ Backed all peak ∧ Trace peak issued m' b ∧
    Backed out m' ∧ Valid m' b f ∧ OwnRange h.size out.size b ∧
    (∀ i k, f i = some k → m' i = m i) ∧
    (∀ i, i < h.size → m' i = m i ∧ b i = a i)

theorem realize {n g ps c v} (env : Many h g ps) (base : Closed h) (back : Backed h m)
    (ok : Valid m a f) (ev : evalAt n g c = .ok v) :
    Result h m a f v ((eval n ps c).run h) (run n ps c h) := by
  obtain ⟨p,all,step,grow,rep⟩ := (joint n).1 env c v ev
  let stop := max h.size (limit p)
  let out := all.shrink stop
  obtain ⟨left,right⟩ := grow.slice (Nat.le_max_left h.size (limit p))
  have size : out.size = stop := by
    exact Array.size_shrink.trans (Nat.min_eq_left (Nat.max_le.mpr ⟨grow.size,rep.bound⟩))
  obtain ⟨peak,issued,up,bk,own,old⟩ := grow.allocate back ok
  obtain ⟨m',b,down,final,kept⟩ :=
    right.reclaim bk (a := issued) fun i l => own i (Nat.le_trans left.size l)
  obtain ⟨valid,frame,_⟩ := traceValid (appendTrace up down) ok
  refine ⟨p,all,out,peak,issued,m',b,step,by unfold run; rw [step]; rfl,
    left,right,size,rep.cut (left.closed base) (Nat.le_max_right _ _),up,bk,down,final,valid,?_,frame,?_⟩
  · intro i l r
    rw [(kept i r).2]
    exact own i l (Nat.lt_of_lt_of_le r right.size)
  · intro i lt
    obtain ⟨x,y⟩ := kept i (Nat.lt_of_lt_of_le lt left.size)
    exact ⟨x.trans (old i lt).1,y.trans (old i lt).2⟩

-- Returning a borrowed pointer (or no pointer) restores the exact input
-- array. The address may still be used after the whole suffix is gone.
theorem Result.borrowed {v raw p out} (r : Result h m a f v raw (.ok (p,out)))
    (old : limit p ≤ h.size) : out = h ∧ Rep h v p := by
  obtain ⟨q,_,endStore,_,_,_,_,_,e,grow,_,size,rep,_⟩ := r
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

open OneContext

-- The existing typed termination proof supplies the very same value and
-- depth. No second induction on typing, recursion or normalization.
theorem evalCodeRuns {D : Fams} (T : Table D) {is r g ps}
    (built : Built D is) (whole : Whole is) (loaded : Loaded D is r g)
    {t A u} (issued : TermOK D (scope is) t A u) (asks : ∀ i, Reads t i → r.getD i false = true)
    (env : Many h g ps) (base : Closed h) (back : Backed h m) (ok : Valid m a f) :
    ∃ code, Runs (fun n => genAt (families D.sig) n (scope is).sub (is.map (·.mode.live)) t) (· = code) ∧
    ∃ v, Holds D true v ((scope is).at_ t) ∧ ∃ n, ∀ k ≥ n,
      evalAt k g code = .ok v ∧
      Result h m a f v ((eval k ps code).run h) (run k ps code h) := by
  have fits : ∀ i b, (is.map Item.mode)[i]? = some b → used u i → b.live = true := by
    intro i b e d
    exact fitsLive (u := fun _ => u i) (issued.budget i ⟨b,.univ 0⟩
      (by simp only [Scope.frame,namesOf,List.getElem?_map,e,Option.map_some])) d
  obtain ⟨code,_,n,gen⟩ := genRuns T.ready issued.admit (built.stands T).formed
    ⟨_,issued.typed⟩ (is.map (·.mode.live))
  refine ⟨code,⟨code,rfl,n,gen⟩,liftRuns ?_ env base back ok⟩
  obtain ⟨v,hv,k,ev⟩ := evalInRuns T built whole loaded issued.typed issued.admit asks fits
  refine ⟨v,hv,max n k,fun j hj => ?_⟩
  have done := ev j (by omega)
  simp only [evalIn] at done
  simp only [gen j (by omega)] at done
  exact done

-- A complete region can also be returned after the last observation.
-- No pointer produced by that observation may escape this boundary.
theorem Result.close {v raw answer} (r : Result h m a f v raw answer)
    (ok : Valid m a f) :
    ∃ p out m' b final rights, answer = .ok (p,out) ∧ Rep out v p ∧
      Trace m a m' b ∧ Trace m' b final rights ∧ Backed h final ∧ Valid final rights f ∧
      ∀ i, i < h.size → final i = m i ∧ rights i = a i := by
  obtain ⟨p,_,out,_,_,m',b,_,result,grow,_,_,rep,up,_,down,back,_,own,_,old⟩ := r
  obtain ⟨final,rights,release,bk,kept⟩ := grow.reclaim back own
  have tr := appendTrace up down
  refine ⟨p,out,m',b,final,rights,result,rep,tr,release,bk,
    (traceValid (appendTrace tr release) ok).1,?_⟩
  intro i l
  exact ⟨(kept i l).1.trans (old i l).1,(kept i l).2.trans (old i l).2⟩

theorem closed {D : Fams} (T : Table D) {t A u} (issued : TermOK D (scope []) t A u) :
    ∃ code, Runs (fun n => genAt (families D.sig) n (scope []).sub [] t) (· = code) ∧
    ∃ v, Holds D true v ((scope []).at_ t) ∧ ∃ n, ∀ k ≥ n,
      evalAt k [] code = .ok v ∧ Result #[] empty noneHeld noneHeld v
        ((eval k [] code).run #[]) (run k [] code #[]) := by
  have l : Loaded D [] (Surface.Machine.free t) [] :=
    ⟨rfl,by simp,by simp⟩
  exact evalCodeRuns T .nil (by simp [Whole]) l issued (fun _ a => a) .nil
    (by intro i b e; simp at e) (by simp [Backed,empty]) initial

#print axioms realize
#print axioms Result.borrowed
#print axioms Result.close
#print axioms closed
#print axioms evalCodeRuns
end AutoRegion.Joint
