import Regions
import Ownership

namespace AutoRegion
open Regions

inductive Reach (h : Heap) : Ref → Ref → Prop where
  | here : Reach h p p
  | next : h p = some n → q ∈ n.edges → Reach h q r → Reach h p r

variable {h : Heap} {p : Ref}

-- A caller can forget exactly the cells outside its conservative summary.
-- Their storage may even be overwritten immediately, including by the next call.
theorem unchanged {h' : Heap} (same : ∀ r, Reach h p r → h' r = h r)
    (path : List Nat) : read h' p path = read h p path := by
  induction path generalizing p with
  | nil => simp [Regions.read,same p .here]
  | cons i is ih =>
    simp only [Regions.read,same p .here]
    cases hp : h p with
    | none => rfl
    | some node =>
      cases edge : node.edges[i]? with
      | none => simp [edge]
      | some r =>
        simpa [edge] using ih (p := r) fun _ sub =>
          same _ (.next hp (List.mem_of_getElem? edge) sub)

end AutoRegion

/-! Two independent obligations: authority over the affected storage and
preservation of every old observation. All sets here are proof predicates. -/
namespace AutoRegion.Authority
open Regions

abbrev RootSet := Ref → Prop
abbrev Block := Ref → Prop

def Visible (h : Heap) (roots : RootSet) (q : Ref) :=
  ∃ p, roots p ∧ Reach h p q

def Apart (h : Heap) (roots : RootSet) (s : Block) :=
  ∀ q, Visible h roots q → ¬ s q

def Outside (s : Block) (h h' : Heap) := ∀ q, ¬ s q → h' q = h q
def Same (roots : RootSet) (h h' : Heap) :=
  ∀ p, roots p → ∀ path, Regions.read h' p path = Regions.read h p path

variable {h h' : Heap} {roots : RootSet} {s : Block} {p q : Ref}

theorem preserve (a : Apart h roots s) (e : Outside s h h') : Same roots h h' :=
  fun p hp path => unchanged (fun q r => e q (a q ⟨p,hp,r⟩)) path

-- Separation survives an arbitrary sequence of changes confined to the
-- same block. The continuation's roots must remain fixed.
theorem stable (a : Apart h roots s) (e : Outside s h h') : Apart h' roots s := by
  rintro q ⟨p,hp,path⟩
  have vis : Visible h roots p := ⟨p,hp,.here⟩
  clear hp
  induction path with
  | here => exact a _ vis
  | next load edge _ ih =>
    rw [e _ (a _ vis)] at load
    obtain ⟨x,hx,r⟩ := vis
    apply ih
    refine ⟨x,hx,?_⟩
    clear hx
    induction r with
    | here => exact .next load edge .here
    | next l m _ sub => exact .next l m (sub load)

def erase (h : Heap) (s : Block) [DecidablePred s] : Heap :=
  fun p => if s p then none else h p

theorem erasedOutside [DecidablePred s] : Outside s h (erase h s) :=
  by intro q ne; simp [erase,ne]

-- If even one live cell on a path is erased, some previously successful
-- prefix of the path now fails. Use the first erased cell.
theorem lost [DecidablePred s] (ok : OK h) (live : Present h p)
    (r : Reach h p q) (hit : s q) :
    ∃ path v, Regions.read h p path = some v ∧ Regions.read (erase h s) p path = none := by
  induction r with
  | @here p =>
    obtain ⟨n,e⟩ := live
    exact ⟨[],n.value,by simp [Regions.read,e],by simp [Regions.read,erase,hit]⟩
  | @next p n x q e m _ ih =>
    by_cases bad : s p
    · exact ⟨[],n.value,by simp [Regions.read,e],by simp [Regions.read,erase,bad]⟩
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨path,v,before,after⟩ := ih (ok p n e x m).2 hit
    refine ⟨i::path,v,by simp [Regions.read,e,atI,before],?_⟩
    have keep : erase h s p = some n := (erasedOutside p bad).trans e
    simp [Regions.read,keep,atI,after]

theorem eraseIff [DecidablePred s] (ok : OK h) (live : ∀ p, roots p → Present h p) :
    Same roots h (erase h s) ↔ Apart h roots s := by
  refine ⟨?_,fun a => preserve a erasedOutside⟩
  rintro same q ⟨p,hp,r⟩ hit
  obtain ⟨path,v,before,after⟩ := lost ok (live p hp) r hit
  rw [same p hp path,before] at after
  contradiction

theorem robustIff (ok : OK h) (live : ∀ p, roots p → Present h p) :
    (∀ h', Outside s h h' → Same roots h h') ↔ Apart h roots s := by
  classical
  exact ⟨fun k => (eraseIff ok live).mp (k _ erasedOutside),fun a _ => preserve a⟩

-- Global well-formedness quantifies over unreachable cells too.
def Closed (h : Heap) (s : Block) :=
  ∀ p n, h p = some n → ¬ s p → ∀ q ∈ n.edges, ¬ s q

theorem okIff [DecidablePred s] (ok : OK h) : OK (erase h s) ↔ Closed h s := by
  constructor
  · intro after p n e keep q m bad
    obtain ⟨_,loaded⟩ := (after p n ((erasedOutside p keep).trans e) q m).2
    simp [erase,bad] at loaded
  · intro closed p n e q m
    by_cases bad : s p
    · simp [erase,bad] at e
    rw [erasedOutside p bad] at e
    obtain ⟨le,t,old⟩ := ok p n e q m
    exact ⟨le,t,(erasedOutside q (closed p n e bad q m)).trans old⟩

theorem apartOfClosed (closed : Closed h s) (outside : ∀ p, roots p → ¬ s p) :
    Apart h roots s := by
  rintro q ⟨p,hp,r⟩
  have now := outside p hp
  clear hp
  induction r with
  | here => exact now
  | next e m _ ih => exact ih (closed _ _ e now _ m)

-- This is the stronger invariant required by the current Regions model.
theorem fullIff [DecidablePred s] (ok : OK h) (live : ∀ p, roots p → Present h p) :
    (OK (erase h s) ∧ Same roots h (erase h s)) ↔
      Closed h s ∧ ∀ p, roots p → ¬ s p := by
  rw [okIff ok,eraseIff ok live]
  exact ⟨fun ⟨c,a⟩ => ⟨c,fun p hp => a p ⟨p,hp,.here⟩⟩,
    fun ⟨c,out⟩ => ⟨c,apartOfClosed c out⟩⟩

-- Region depth is one *sufficient* certificate of closure.
theorem suffixClosed (ok : OK h) (k : Nat) : Closed h (fun p => k ≤ p.depth) := by
  intro p n e keep r m hit
  exact keep (Nat.le_trans hit (ok p n e r m).1)

namespace Ledger
open Research.Ownership

abbrev Group := Addr → Prop
def HoldsAll (a : Rights) (B : Group) := ∀ i, B i → ∃ k, a i = some k

variable {M : Research.Ownership.Heap} {a f : Rights} {B : Group} [DecidablePred B]

def retire (M : Research.Ownership.Heap) (B : Group) [DecidablePred B] :=
  fun i => if B i then (free M i) i else M i

def returnAll (a : Rights) (B : Group) [DecidablePred B] :=
  fun i => if B i then none else a i

theorem retireIff (valid : Valid M a f)
    (occupied : ∀ i, B i → ∃ k, active M i = some k) :
    Valid (retire M B) (returnAll a B) f ↔ HoldsAll a B := by
  constructor
  · intro after i member
    obtain ⟨k,hk⟩ := occupied i member
    rcases valid i with ⟨_,other⟩|⟨_,mine⟩
    · have eq : f i = some k := other.trans hk
      have stuck := (Join.exclusive (Join.comm after) eq).2
      simp [active,retire,member,free,put] at stuck
    · exact ⟨k,mine.trans hk⟩
  · intro mine i
    by_cases yes : B i
    · obtain ⟨k,hk⟩ := mine i yes
      simpa [retire,returnAll,active,yes,put] using release valid hk i
    · simpa [retire,returnAll,active,yes] using valid i

-- loc is an abstract placement. Every alias in the affected address
-- class must be included, even if logical references have different depths.
theorem releaseIff {graph : Regions.Heap} (loc : Ref → Addr) (valid : Valid M a f)
    (occupied : ∀ i, B i → ∃ k, active M i = some k)
    (ok : OK graph) (live : ∀ p, roots p → Present graph p) :
    (Valid (retire M B) (returnAll a B) f ∧
      Same roots graph (erase graph (fun q => B (loc q)))) ↔
    (HoldsAll a B ∧ Apart graph roots (fun q => B (loc q))) :=
  and_congr (retireIff valid occupied) (eraseIff ok live)

-- With global heap validity, it suffices to check roots and incoming edges.
theorem fullReleaseIff {graph : Regions.Heap} (loc : Ref → Addr) (valid : Valid M a f)
    (occupied : ∀ i, B i → ∃ k, active M i = some k)
    (ok : OK graph) (live : ∀ p, roots p → Present graph p) :
    (Valid (retire M B) (returnAll a B) f ∧
      OK (erase graph (fun q => B (loc q))) ∧
      Same roots graph (erase graph (fun q => B (loc q)))) ↔
    (HoldsAll a B ∧ Closed graph (fun q => B (loc q)) ∧ ∀ p, roots p → ¬ B (loc p)) :=
  and_congr (retireIff valid occupied) (fullIff ok live)

-- Separation of the ledger alone only protects cells covered by f.
omit [DecidablePred B] in
theorem covered {graph : Regions.Heap} {loc : Ref → Addr} (valid : Valid M a f) (mine : HoldsAll a B)
    (frame : ∀ q, Visible graph roots q → ∃ k, f (loc q) = some k) :
    Apart graph roots (fun q => B (loc q)) := by
  intro q reach member
  obtain ⟨_,l⟩ := mine (loc q) member
  obtain ⟨_,r⟩ := frame q reach
  exact noDouble valid l r

end Ledger

end AutoRegion.Authority
