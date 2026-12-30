import AuthorityCore
import Yuta.Kernel.OneContext.Consumption

/-! Interpret a checked use in an immutable graph with exclusive outer
cells. Placement invariants and rights are ghost state. Only the slot lookup and the
physical operation need to run, after loading the shell and saving its fields. -/
namespace AutoRegion.IssuedMemory
open UK2 UK3 OneContext Regions Authority
open Research.Ownership (Addr Rights Valid Join put)
open YutaUsage (Mode)
/-- The second channel counts the uses at run time. -/
def used (u : Uses) (i : Nat) := (u i).get 1 ≠ 0

private theorem addNone : ∀ x y : YutaUsage.Q, x + y = 0 → x = 0 ∧ y = 0 := by
  intro x y; cases x <;> cases y <;> decide
private theorem mulNone : ∀ x y : YutaUsage.Q, x * y = 0 → x = 0 ∨ y = 0 := by
  intro x y; cases x <;> cases y <;> decide

theorem used.left {u v i} (h : used u i) : used (plus u v) i := fun e => h (addNone _ _ e).1
theorem used.right {u v i} (h : used v i) : used (plus u v) i := fun e => h (addNone _ _ e).2

theorem liveWeight {b : Mode} : b.live = true ↔ b.weight.get 1 ≠ 0 := by
  cases b with
  | index | copied => decide
  | pass b => cases b <;> decide

theorem used.scale {b : Mode} {u i} (l : b.live = true) (h : used u i) : used (times b.weight u) i := by
  intro e
  rcases mulNone _ _ e with e | e
  · exact liveWeight.mp l e
  · exact h e
theorem fitsLive {b : Mode} {u : Uses} (f : YutaUsage.Fits b (u 0)) (h : used u 0) : b.live = true := by
  refine liveWeight.mpr fun e => h ?_
  have k := (f 1).2
  rw [e] at k
  revert k
  show YutaUsage.rank ((u 0).get 1) ≤ 0 → (u 0).get 1 = 0
  generalize (u 0).get 1 = q
  cases q <;> decide
abbrev Mem := Research.Ownership.Heap
abbrev Env := Nat → Option Ref
abbrev Place := Ref → Addr

variable {D : Fams} {S : Scope} {t : Expr} {env : Env} {loc : Place}
  {h : Regions.Heap} {m : Mem} {a f : Rights} {u v : Uses}

def Holds (S : Scope) (env : Env) (loc : Place) (u : Uses) (x : Addr) :=
  ∃ i p, S.names[i]? = some (.pass .linear) ∧ used u i ∧ env i = some p ∧ loc p = x

-- Exact ownership of the linear, boxed slots. Shared cells can be held
-- by the frame. Neither shared roots nor fields need be pairwise disjoint.
def Assigned (S : Scope) (env : Env) (loc : Place) (u : Uses) (a : Rights) :=
  ∀ x, (∃ g, a x = some g) ↔ Holds S env loc u x

structure Fits (S : Scope) (env : Env) (loc : Place) (u : Uses)
    (h : Regions.Heap) (m : Mem) (a f : Rights) : Prop where
  valid : Valid m a f
  assigned : Assigned S env loc u a
  ok : OK h
  stored : ∀ p n, h p = some n → (m (loc p)).value = some n.value
  live : ∀ i p, used u i → env i = some p → Present h p
  privateRoot : ∀ i p, S.names[i]? = some (.pass .linear) → used u i → env i = some p →
    ∀ j q, used u j → env j = some q → loc q = loc p → j = i
  fields : ∀ p n, h p = some n → ∀ q ∈ n.edges, ¬ Holds S env loc u (loc q)

-- A sum in the checker induces an actual separating split of tickets.
-- This also applies to weighted premises and shifted bodies, in the
-- context where they are charged. No inverse address map is computed.
private theorem split {total : Uses}
    (w : Fits S env loc total h m a f) (e : total = plus u v)
    (last : ∀ i, S.names[i]? = some (.pass .linear) → Last total i) :
    ∃ l b, Join l b a ∧ Assigned S env loc u l ∧ Assigned S env loc v b := by
  classical
  have route (x) : Holds S env loc total x ↔
      Holds S env loc u x ∨ Holds S env loc v x := by
    constructor
    · rintro ⟨i,p,lin,d,atP,rfl⟩
      by_cases left : used u i
      · exact .inl ⟨i,p,lin,left,atP,rfl⟩
      refine .inr ⟨i,p,lin,fun right => d ?_,atP,rfl⟩
      unfold used at left
      rw [e]
      change (u i).get 1 + (v i).get 1 = 0
      rw [Classical.byContradiction left,right]; rfl
    · rw [e]
      rintro (⟨i,p,l,d,g,x⟩|⟨i,p,l,d,g,x⟩)
      · exact ⟨i,p,l,d.left,g,x⟩
      · exact ⟨i,p,l,d.right,g,x⟩
  have disjoint (x) : Holds S env loc u x → ¬ Holds S env loc v x := by
    rintro ⟨i,p,l,d,g,rfl⟩ ⟨j,q,_,b,k,eq⟩
    have same := w.privateRoot i p l (e.symm ▸ d.left (v := v)) g j q
      (e.symm ▸ b.right (u := u)) k eq
    subst j
    exact b ((last i l _ _ e d).2)
  refine ⟨fun x => if Holds S env loc u x then a x else none,
    fun x => if Holds S env loc u x then none else a x,?_,?_,?_⟩
  · intro x; dsimp only; split <;> simp
  · intro x; by_cases yes : Holds S env loc u x <;>
      simp [yes,w.assigned x,route x]
  · intro x; by_cases yes : Holds S env loc u x
    · simp [yes,disjoint x yes]
    · simp [yes,w.assigned x,route x]

-- The only runtime input besides the statically selected operand is
-- the address environment. Logical references appear only in the model.
def target (operand : Option Nat) (addresses : Nat → Option Addr) : Option Addr :=
  operand.bind addresses

noncomputable abbrev placed (env : Env) (loc : Place) (i : Nat) := (env i).map loc

def retire (m : Mem) (x : Option Addr) : Mem :=
  x.elim m (Research.Ownership.free m)

noncomputable def residual (a : Rights) (x : Option Addr) : Rights :=
  x.elim a (fun p => put a p none)

-- The continuation may use the fields already loaded from the shell,
-- and all remaining demanded slots, including reusable aliases.
def roots (env : Env) (v : Uses) (h : Regions.Heap) (q : Ref) :=
  (∃ i, used v i ∧ env i = some q) ∨ ∃ p n, h p = some n ∧ q ∈ n.edges

theorem target_iff {z} :
    target (S.consume t) (placed env loc) = some z ↔
      ∃ i p, subject t = some i ∧
        S.names[i]? = some (.pass .linear) ∧ env i = some p ∧ loc p = z := by
  simp only [target,placed,Option.map_eq_some_iff,Option.bind_eq_some_iff,Scope.consume_iff]
  grind

-- Physical permission is a restriction of the logical linear slots.
-- Both contexts are static. A name may end without returning its cell.
def Permits (P S : Scope) :=
  ∀ j : Nat, P.names[j]? = some (.pass .linear) → S.names[j]? = some (.pass .linear)

theorem Permits.pick {P : Scope} (perm : Permits P S) {i}
    (e : P.consume t = some i) : S.consume t = some i := by
  obtain ⟨sub,l⟩ := Scope.consume_iff.mp e
  exact Scope.consume_iff.mpr ⟨sub,perm i l⟩

private theorem chosen {T : Scope} (perm : Permits S T)
    (part : u = plus ((T.consume t).elim UK3.zero delta) v)
    {z} (e : target (S.consume t) (placed env loc) = some z) :
    ∃ i p, S.consume t = some i ∧ S.names[i]? = some (.pass .linear) ∧
      used u i ∧ env i = some p ∧ loc p = z := by
  simp only [target,placed,Option.map_eq_some_iff,Option.bind_eq_some_iff] at e
  obtain ⟨i,pick,p,g,eq⟩ := e
  refine ⟨i,p,pick,(Scope.consume_iff.mp pick).2,?_,g,eq⟩
  rw [part,perm.pick pick]
  apply used.left
  simp [used,delta]

-- A successful lookup loads the actual payload and holds the current
-- generation. A shared ticket in the external frame cannot authorize it.
theorem load {A : Expr} {bill : Uses} (r : TermOK D S t A bill) (w : Fits S env loc bill h m a f)
    {z} (e : target (S.consume t) (placed env loc) = some z) :
    ∃ p n, loc p = z ∧ h p = some n ∧ (m z).value = some n.value ∧
      a z = some (m z).gen ∧ f z = none := by
  obtain ⟨i,p,_,l,d,g,rfl⟩ := chosen (S := S) (t := t) (T := S) (fun _ => id) r.partition e
  obtain ⟨n,atP⟩ := w.live i p d g
  obtain ⟨k,ticket⟩ := (w.assigned _).mpr ⟨i,p,l,d,g,rfl⟩
  exact ⟨p,n,rfl,atP,w.stored p n atP,
    by rw [(Research.Ownership.current w.valid ticket).1,ticket],
    (Join.exclusive w.valid ticket).1⟩

-- The logical scope T accounts for usage, the physical view S selects
-- the address. Last allows zero demand for already transferred slots.
theorem Fits.discharge {T : Scope} (w : Fits S env loc u h m a f)
    (perm : Permits S T) (part : u = plus ((T.consume t).elim UK3.zero delta) v)
    (last : ∀ i, T.names[i]? = some (.pass .linear) → Last u i) :
    let x := target (S.consume t) (placed env loc)
    let gone := fun p => x = some (loc p)
    let h' := erase h gone
    Fits S env loc v h' (retire m x) (residual a x) f ∧
    Research.Ownership.Trace m a (retire m x) (residual a x) ∧
    Apart h (roots env v h) gone ∧ Same (roots env v h) h h' ∧
    (∀ p, gone p → h' p = none) := by
  intro x gone h'
  have sub {i} (d : used v i) : used u i := by
    rw [part]; exact d.right
  have mine {z} (hit : x = some z) : Holds S env loc u z := by
    obtain ⟨i,p,_,l,d,g,k⟩ := chosen perm part hit
    exact ⟨i,p,l,d,g,k⟩
  have edge {p n q} (load : h p = some n) (mem : q ∈ n.edges) : ¬ gone q :=
    fun hit => w.fields p n load q mem (mine hit)
  have slot {j q} (d : used v j) (g : env j = some q) : ¬ gone q := by
    intro hit
    obtain ⟨i,p,pick,l,b,k,eq⟩ := chosen perm part hit
    have same := w.privateRoot i p l b k j q (sub d) g eq.symm
    subst j
    exact d ((last i (perm i l)).residual (rest := v) (by simpa [perm.pick pick] using part))
  have closed : Closed h gone := fun _ _ load _ _ mem => edge load mem
  have safe : Apart h (roots env v h) gone := by
    apply apartOfClosed closed
    rintro q (⟨i,d,g⟩|⟨p,n,load,mem⟩)
    · exact slot d g
    · exact edge load mem
  have trace : Research.Ownership.Trace m a (retire m x) (residual a x) := by
    cases eq : x with
    | none => exact .done
    | some z =>
      obtain ⟨_,ticket⟩ := (w.assigned z).mpr (mine eq)
      exact .more (.dispose ticket) .done
  have outside {p n} (g : h' p = some n) : ¬ gone p ∧ h p = some n := by
    by_cases e : gone p
    · simp [h',erase,e] at g
    · exact ⟨e,(erasedOutside p e).symm.trans g⟩
  refine ⟨⟨?_,?_,(okIff w.ok).mpr closed,?_,?_,?_,?_⟩,trace,
    safe,preserve safe erasedOutside,fun p e => by simp [h',erase,e]⟩
  · exact (Research.Ownership.traceValid trace w.valid).1
  · intro z
    have stays : (∃ g, residual a x z = some g) ↔
        (∃ g, a z = some g) ∧ x ≠ some z := by
      cases hx : x with
      | none => simp [residual]
      | some y => by_cases e : z = y <;> simp [residual,Research.Ownership.put,e,eq_comm (a := y)]
    rw [stays,w.assigned]
    constructor
    · rintro ⟨⟨i,p,l,d,g,rfl⟩,ne⟩
      have keep : T.consume t ≠ some i := by
        intro hit
        have pick : S.consume t = some i := Scope.consume_iff.mpr ⟨(Scope.consume_iff.mp hit).1,l⟩
        exact ne (by simp [x,target,placed,pick,g])
      have zeroAt : ((T.consume t).elim UK3.zero delta) i = 0 := by
        cases e : T.consume t with
        | none => rfl
        | some j =>
          have ne : j ≠ i := fun eq => keep (e.trans (congrArg some eq))
          simp [delta,ne]
      rw [part] at d
      exact ⟨i,p,l,by simpa [used,plus,zeroAt,YutaUsage.Rig.za] using d,g,rfl⟩
    · rintro ⟨i,p,l,d,g,rfl⟩
      exact ⟨⟨i,p,l,sub d,g,rfl⟩,slot d g⟩
  · intro p n load
    obtain ⟨ne,old⟩ := outside load
    change x ≠ some (loc p) at ne
    cases hx : x with
    | none => exact w.stored _ _ old
    | some y =>
      rw [hx] at ne
      have diff : loc p ≠ y := fun eq => ne (congrArg some eq.symm)
      simpa [retire,Research.Ownership.free,Research.Ownership.put,diff] using w.stored p n old
  · intro i p d g
    obtain ⟨n,load⟩ := w.live i p (sub d) g
    exact ⟨n,(erasedOutside p (slot d g)).trans load⟩
  · exact fun i p l d g j q b => w.privateRoot i p l (sub d) g j q (sub b)
  · rintro p n load q mem ⟨i,b,l,d,g,eq⟩
    exact w.fields p n (outside load).2 q mem ⟨i,b,l,sub d,g,eq⟩

theorem conserve {A : Expr} {bill : Uses} (r : TermOK D S t A bill) (w : Fits S env loc bill h m a f) :
    let x := target (S.consume t) (placed env loc)
    let gone := fun p => x = some (loc p)
    let h' := erase h gone
    Fits S env loc (S.remaining t bill) h' (retire m x) (residual a x) f ∧
    Research.Ownership.Trace m a (retire m x) (residual a x) ∧
    Apart h (roots env (S.remaining t bill) h) gone ∧ Same (roots env (S.remaining t bill) h) h h' ∧
    (∀ p, gone p → h' p = none) := by
  exact w.discharge (t := t) (T := S) (fun _ => id) r.partition fun _ l => linearLast r.budget l

-- Moving a fragment into the frame does not give it to the other side.
private theorem restrict {b c : Rights} (w : Fits S env loc u h m a f)
    (sub : ∀ i, used v i → used u i) (j : Join b c a)
    (pay : Assigned S env loc v b) :
    ∃ f', Join c f f' ∧ Fits S env loc v h m b f' := by
  refine ⟨fun x => (c x).or (f x),?_,⟨?_,pay,w.ok,w.stored,
    fun i p d => w.live i p (sub i d),
    fun i p l d g k q e => w.privateRoot i p l (sub i d) g k q (sub k e),?_⟩⟩
  · intro x
    cases eq : c x with
    | none => exact .inl ⟨rfl,by simp [eq]⟩
    | some g => exact .inr ⟨(Join.exclusive w.valid (j.comm.exclusive eq).2).1,by simp [eq]⟩
  · intro x
    rcases j x with ⟨z,k⟩|⟨z,k⟩ <;>
      rcases w.valid x with ⟨e,g⟩|⟨e,g⟩ <;> simp [z,k,e,g] <;> grind
  · rintro p n load q mem ⟨i,b,l,d,g,eq⟩
    exact w.fields p n load q mem ⟨i,b,l,sub i d,g,eq⟩

-- This works under beta as well: only a physical owner's usage must
-- have a last read. Borrowed names may be split without giving a ticket.
theorem Fits.separate {total : Uses} (w : Fits S env loc total h m a f)
    (e : total = plus u v) (last : ∀ i, S.names[i]? = some (.pass .linear) → Last total i) :
    ∃ l b fl fb, Join l b a ∧ Join b f fl ∧ Join l f fb ∧
      Fits S env loc u h m l fl ∧ Fits S env loc v h m b fb := by
  obtain ⟨l,b,j,left,right⟩ := split w e last
  obtain ⟨fl,jl,wl⟩ := restrict w (fun i d => e.symm ▸ d.left (v := v)) j left
  obtain ⟨fb,jb,wb⟩ := restrict w (fun i d => e.symm ▸ d.right (u := u)) j.comm right
  exact ⟨l,b,fl,fb,j,jl,jb,wl,wb⟩

-- Reapply to either child by associating the rest of the original bill.
-- At the root the default remainder is zero.
theorem separate {A : Expr} {bill : Uses} (r : TermOK D S t A bill) {total : Uses} (w : Fits S env loc total h m a f)
    (e : total = plus u v) (rest : Uses := zero)
    (cover : bill = plus total rest := by simp) :
    ∃ l b fl fb, Join l b a ∧ Join b f fl ∧ Join l f fb ∧
      Fits S env loc u h m l fl ∧ Fits S env loc v h m b fb := by
  refine w.separate e ?_
  rintro i l before after eq paid
  rw [eq,plusAssoc] at cover
  obtain ⟨one,dead⟩ := linearLast r.budget l _ _ cover paid
  exact ⟨one,Classical.byContradiction fun usedAfter =>
    used.left (u := after) (v := rest) usedAfter dead⟩

-- The four accounts of a usage split need no separate memory analysis.
-- The observation masks must still be supplied by the evaluation proof.
theorem four {A : Expr} {bill : Uses} (r : TermOK D S t A bill) (w : Fits S env loc bill h m a f)
    {k next now ghost : Uses}
    (e : bill = plus (plus (plus k next) now) ghost) :
    ∃ all mid ak an aw ag, Join all ag a ∧ Join mid aw all ∧ Join ak an mid ∧
      Assigned S env loc k ak ∧ Assigned S env loc next an ∧
      Assigned S env loc now aw ∧ Assigned S env loc ghost ag := by
  obtain ⟨all,ag,_,_,j,_,_,wa,wg⟩ := separate r w e
  obtain ⟨mid,aw,_,_,l,_,_,wm,ww⟩ := separate r wa rfl ghost e
  obtain ⟨ak,an,_,_,s,_,_,wk,wn⟩ := separate r wm rfl (plus now ghost)
    (e.trans (plusAssoc _ _ _))
  exact ⟨all,mid,ak,an,aw,ag,j,l,s,wk.assigned,wn.assigned,ww.assigned,wg.assigned⟩

-- Allocation at the just retired address always succeeds. Existing
-- observations survive arbitrary replacement there, not just erasure.
theorem reuse {A : Expr} {bill : Uses} (r : TermOK D S t A bill) (w : Fits S env loc bill h m a f)
    {z} (hit : target (S.consume t) (placed env loc) = some z) (value : Nat) :
    ∃ m' b, Research.Ownership.alloc (retire m (some z)) (residual a (some z)) z value =
        some (m',b) ∧ Valid m' b f ∧ (m' z).value = some value ∧
      b z = some ((m z).gen + 1) ∧ b z ≠ a z ∧
      ∀ p, Visible h (roots env (S.remaining t bill) h) p → m' (loc p) = m (loc p) := by
  have post := conserve r w
  dsimp only at post
  rw [hit] at post
  obtain ⟨after,_,safe,_,_⟩ := post
  obtain ⟨_,_,_,_,_,ticket,_⟩ := load r w hit
  have init : ∃ m' b, Research.Ownership.alloc (retire m (some z)) (residual a (some z))
      z value = some (m',b) := by
    simp [Research.Ownership.alloc,retire,Research.Ownership.free,Research.Ownership.put]
  obtain ⟨m',b,step⟩ := init
  obtain ⟨ok,new,ne⟩ := Research.Ownership.reuse w.valid ticket step
  obtain ⟨_,_,val,rest⟩ := Research.Ownership.allocValid after.valid step
  refine ⟨m',b,step,ok,val,new,
    ticket.symm ▸ ne,?_⟩
  intro p reachable
  have diff : loc p ≠ z := fun eq => safe p reachable (congrArg some eq.symm)
  exact (rest _ diff).1.trans (by simp [retire,Research.Ownership.free,Research.Ownership.put,diff])

#print axioms target_iff
#print axioms load
#print axioms separate
#print axioms four
#print axioms Fits.discharge
#print axioms conserve
#print axioms reuse
end AutoRegion.IssuedMemory
