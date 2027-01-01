import Yuta.Ownership_TransportMemory
import Yuta.Surface_Direct

/-! One local memory operation per live rule. This is a specification of
the boundary after loading operands, not an interpreter for child code. -/
namespace AutoRegion.IssuedMemory
open Yuta.Term Yuta.Metatheory Yuta.Admission Regions Authority
open Research.Ownership (Addr Rights Join Trace alloc write)
open Surface.Machine (Code Emits used)
private abbrev lin : YutaUsage.Grant := .linear

variable {D : Fams} {S P : Scope} {t ty : Expr} {c : Code}
  {env : Env} {loc : Place} {h : Regions.Heap} {m : Mem} {a f : Rights}
  {u v total : Uses}

-- The destination and payload come from the allocator and the value
-- representation. Neither logical references nor rights are arguments.
-- The local action looks at the written rule. The returned root
-- instead uses this same projection after visible substitution.
def builds (t : Expr) := decide (Surface.Machine.Root.head t = .fresh)

def update (box : Bool) (operand : Option Nat) (addresses : Nat → Option Addr)
    (m : Mem) (dest : Addr) (value : Nat) : Option Mem :=
  if box then
    if (m dest).value.isSome then none else some (write m dest value)
  else some (retire m (target operand addresses))

-- Used only to prove correspondence with the emitted instruction.
def constructs : Code → Bool
  | .fn .. | .pair .. | .node .. => true
  | _ => false

theorem instruction (e : Emits D.sig S (S.names.map (·.live)) t c)
    (perm : Permits P S) :
    builds t = constructs c ∧
    (∀ i, P.consume t = some i ↔ c.takes i ∧ P.names[i]? = some lin) := by
  refine ⟨?_,fun _ => perm.emitted e⟩
  cases e <;> try rfl
  split <;> rfl

private theorem Fits.children {rest frame : Rights} {p : Ref} {n : Node}
    (w : Fits P env loc total h m a f) (part : total = plus u v)
    (last : ∀ i, P.names[i]? = some lin → Last total i)
    (keep : Fits P env loc v h m rest frame)
    (edges : ∀ q ∈ n.edges, q.depth ≤ p.depth ∧ roots env u h q) :
    ∀ q ∈ n.edges, q.depth ≤ p.depth ∧ Present h q ∧ rest (loc q) = none := by
  intro q member
  obtain ⟨depth,source⟩ := edges q member
  refine ⟨depth,?_,?_⟩
  · rcases source with ⟨i,d,g⟩ | ⟨r,k,load,edge⟩
    · exact w.live i q (part.symm ▸ d.left (v := v)) g
    · exact (w.ok _ _ load _ edge).2
  cases z : rest (loc q) with
  | none => rfl
  | some gen =>
    have hit := (keep.assigned _).mp ⟨gen,z⟩
    rcases source with ⟨i,d,g⟩ | ⟨r,k,load,edge⟩
    · obtain ⟨j,b,l,e,k,same⟩ := hit
      have id := w.privateRoot j b l (part.symm ▸ e.right (u := u)) k
        i q (part.symm ▸ d.left (v := v)) g same.symm
      subst i
      exact (e (last _ l u v part d).2).elim
    · exact (keep.fields _ _ load _ edge hit).elim

-- Transfer the inputs used by the value to the frame. No edge of the
-- new shell can point to an exclusive ticket of the continuation.
theorem Fits.enclose (w : Fits P env loc total h m a f)
    (part : total = plus u v) (last : ∀ i, P.names[i]? = some lin → Last total i)
    {p : Ref} {n : Node} (edges : ∀ q ∈ n.edges, q.depth ≤ p.depth ∧ roots env u h q)
    (vacant : (m (loc p)).value = none) :
    ∃ inputs rest frame next, Join inputs rest a ∧ Join inputs f frame ∧
      Assigned P env loc u inputs ∧ Assigned P env loc v rest ∧
      Trace m rest (write m (loc p) n.value) next ∧
      Fits (P.put lin (.univ 0)) (push (some p) env) loc (Yuta.Metatheory.push 1 v)
        (add h p n) (write m (loc p) n.value) next frame := by
  obtain ⟨inputs,rest,_,frame,j,_,jf,taken,keep⟩ := w.separate part last
  have step : alloc m rest (loc p) n.value =
      some (write m (loc p) n.value,Research.Ownership.put rest (loc p) (some (m (loc p)).gen)) := by
    simp [alloc,vacant,write]
  refine ⟨inputs,rest,frame,_,j,jf,taken.assigned,keep.assigned,.more (.issue step) .done,?_⟩
  apply keep.fresh (n := n) rfl (by change YutaUsage.Q.once ≠ .none; decide) step
  exact w.children part last keep edges

/-- Logical effect of the single physical replacement, independent of
the representation of the payload. -/
def renew (m : Mem) (a : Rights) (z : Addr) :=
  Research.Ownership.put (Research.Ownership.put a z none) z (some ((m z).gen+1))

theorem refill (m : Mem) (a : Rights) (z : Addr) (value : Nat) :
    alloc (Research.Ownership.free m z) (Research.Ownership.put a z none) z value =
      some (write (Research.Ownership.free m z) z value,renew m a z) := by
  simp [alloc,Research.Ownership.free,Research.Ownership.put,write,renew]

/-- Consume and rebuild at the same physical address. The children are
read before discharge, so even edges of the old shell are admissible. -/
theorem Fits.reissue {i : Nat} {p : Ref} {n : Node} {T : Scope} {d : YutaUsage.D}
    (w : Fits P env loc total h m a f)
    (pick : P.consume t = some i) (atSlot : env i = some p)
    (part : total = plus (delta i) v) (last : ∀ j, P.names[j]? = some lin → Last total j)
    (names : T.names = lin :: P.names) (head : d.get 1 ≠ 0)
    (edges : ∀ q ∈ n.edges, q.depth ≤ p.depth ∧ Present h q ∧ a (loc q) = none) :
    let z := loc p
    let h' := erase h (fun q => some z = some (loc q))
    let m' := write (Research.Ownership.free m z) z n.value
    let b := renew m a z
    Trace m a m' b ∧ Fits T (push (some p) env) loc (Yuta.Metatheory.push d v) (add h' p n) m' b f := by
  have paid : used total i := part.symm ▸ used.left (by simp [used,delta])
  obtain ⟨k,ticket⟩ := (w.assigned (loc p)).mpr
    ⟨i,p,(Scope.consume_iff.mp pick).2,paid,atSlot,rfl⟩
  have old := (w.discharge (T := P) (t := t) (v := v) (fun _ => id)
    (by rw [pick]; exact part) last).1
  rw [show target (P.consume t) (placed env loc) = some (loc p) by simp [target,pick,placed,atSlot]] at old
  have step := refill m a (loc p) n.value
  refine ⟨.more (.dispose ticket) (.more (.issue step) .done),
    old.fresh (v := Yuta.Metatheory.push d v) (n := n) names head step ?_⟩
  intro q mem
  obtain ⟨depth,⟨node,load⟩,shared⟩ := edges q mem
  have ne : loc q ≠ loc p := by intro e; rw [e,ticket] at shared; contradiction
  exact ⟨depth,⟨node,by simp [erase,Ne.symm ne,load]⟩,by simpa [residual,Research.Ownership.put,ne] using shared⟩

/-- The residual demand splits into constructor inputs and names still
needed by the caller. Only the former transfer their tickets. Both
ordinary binding and substitution extend the same list of modes. -/
theorem Fits.rebuild {i : Nat} {p : Ref} {n : Node} {T : Scope}
    {spent kept : Uses}
    (w : Fits P env loc total h m a f)
    (pick : P.consume t = some i) (atSlot : env i = some p)
    (part : total = plus (delta i) (plus spent kept))
    (last : ∀ j, P.names[j]? = some lin → Last total j)
    (names : T.names = lin :: P.names)
    (edges : ∀ r ∈ n.edges, r.depth ≤ p.depth ∧ roots env spent h r) :
    let z := loc p
    ∃ inputs rest frame,
      Join inputs rest a ∧ Join inputs f frame ∧ Assigned P env loc spent inputs ∧
      let next := renew m rest z
      Trace m rest (write (Research.Ownership.free m z) z n.value) next ∧
      Fits T (push (some p) env) loc (Yuta.Metatheory.push 1 kept)
        (add (erase h (fun r => some z = some (loc r))) p n)
        (write (Research.Ownership.free m z) z n.value) next frame := by
  have bill : total = plus spent (plus (delta i) kept) := by
    rw [part,← plusAssoc,plusComm (delta i) spent,plusAssoc]
  obtain ⟨inputs,rest,_,frame,j,_,jf,taken,keep⟩ := w.separate bill last
  exact ⟨inputs,rest,frame,j,jf,taken.assigned,
    keep.reissue (n := n) pick atSlot rfl (partLast last (bill.trans (plusComm _ _)))
      names (by decide) (w.children bill last keep edges)⟩

abbrev Operation := (Nat → Option Addr) → Mem → Addr → Nat → Option Mem

def operation (P : Scope) (t : Expr) : Operation :=
  update (builds t) (P.consume t)

-- A continuation may already own other inputs. Include them in the last-use test.
def Post (P S : Scope) (t : Expr) (u v : Uses) (op : Operation)
    (env : Env) (loc : Place) (h : Regions.Heap) (m : Mem) (a f : Rights) : Prop :=
    if builds t then
      ∀ (p : Ref) (n : Node), (∀ q ∈ n.edges, q.depth ≤ p.depth ∧ roots env u h q) →
        (m (loc p)).value = none →
        ∃ m' inputs rest frame next,
          op (placed env loc) m (loc p) n.value = some m' ∧
          Join inputs rest a ∧ Join inputs f frame ∧
          Assigned P env loc u inputs ∧ Assigned P env loc v rest ∧ Trace m rest m' next ∧
          Fits (P.put lin (.univ 0)) (push (some p) env) loc (Yuta.Metatheory.push 1 v)
            (add h p n) m' next frame
    else
      let x := target (P.consume t) (placed env loc)
      let gone := fun p => x = some (loc p)
      ∃ rem, u = plus ((S.consume t).elim zero delta) rem ∧
        (∀ i, S.consume t = some i → ¬ used (plus rem v) i) ∧
        (∀ dest value, op (placed env loc) m dest value =
          some (retire m x)) ∧
        Fits P env loc (plus rem v) (erase h gone) (retire m x) (residual a x) f ∧
        Trace m a (retire m x) (residual a x) ∧
        Apart h (roots env (plus rem v) h) gone ∧
        Same (roots env (plus rem v) h) h (erase h gone) ∧
        (∀ p, gone p → erase h gone p = none)

/-- Split a live premise while keeping the caller's demand intact.
No independent budget for the premise is needed. -/
theorem partitionUse (ad : Admit D S true t u) (part : total = plus u v) :
    ∃ rem, u = plus ((S.consume t).elim zero delta) rem ∧
      total = plus ((S.consume t).elim zero delta) (plus rem v) := by
  suffices ∃ rem, u = plus ((S.consume t).elim zero delta) rem by
    obtain ⟨rem,e⟩ := this
    exact ⟨rem,e,by rw [part,e,plusAssoc]⟩
  cases hit : S.consume t with
  | none => exact ⟨u,(zeroPlus u).symm⟩
  | some i => exact ad.useSplit (Scope.consume_iff.mp hit).1

theorem localRule (ad : Admit D S true t u) (perm : Permits P S)
    (w : Fits P env loc total h m a f) (part : total = plus u v)
    (last : ∀ i, S.names[i]? = some lin → Last total i) :
    Post P S t u v (operation P t) env loc h m a f := by
  unfold Post operation
  split
  next box =>
    intro p n edges vacant
    obtain ⟨inputs,rest,frame,next,j⟩ :=
      w.enclose part (fun i l => last i (perm i l)) edges vacant
    exact ⟨write m (loc p) n.value,inputs,rest,frame,next,by simp [update,box,vacant],j⟩
  next skip =>
    obtain ⟨rem,e,all⟩ := partitionUse ad part
    refine ⟨rem,e,?_,fun _ _ => by simp [update,skip],w.discharge (t := t) perm all last⟩
    intro i hit read
    rw [hit] at all
    exact read ((last i (Scope.consume_iff.mp hit).2).residual all)

-- A successful live premise, including a child that could not pass the
-- entire enclosing budget on its own. No second walk or issue is needed.
theorem premise (r : WalkWith.Visit D S t) {bill : Sparse}
    (paid : (r.good.use true).run = some bill) (perm : Permits P S) :
    let code := r.code.get.code (S.names.map (·.live))
    Yuta.Typing.Types D.sig S.ctx (S.at_ t) r.good.ty ∧
    Admit D S true t bill.den ∧ Emits D.sig S (S.names.map (·.live)) t code ∧
    builds t = constructs code ∧
    (∀ i, P.consume t = some i ↔ code.takes i ∧ P.names[i]? = some lin) ∧
    ∀ {env loc h m a f total v}, Fits P env loc total h m a f →
      total = plus bill.den v → (∀ i, S.names[i]? = some lin → Last total i) →
      Post P S t bill.den v (operation P t) env loc h m a f := by
  have e := r.code.get.emits (S.names.map (·.live))
  have ad := ((r.good.use true).iff_run bill.den).mp (by rw [paid]; rfl)
  exact ⟨r.good.eq ▸ r.good.typed,ad,e,(instruction e perm).1,(instruction e perm).2,
    fun w part last => localRule ad perm w part last⟩

-- A code projection and its local operation, both selected statically.
-- Partially apply update here so the closure captures just the two
-- selectors. Partially applying operation instead retains P and t.
def generate (r : Issued D S t) (P : Scope) (_ : Permits P S) : Code × Operation :=
  (r.output.code (S.names.map (·.live)),update (builds t) (P.consume t))

theorem derive (r : Issued D S t) (perm : Permits P S) :
    let pair := generate r P perm
    Yuta.Typing.Types D.sig S.ctx (S.at_ t) r.ty ∧
    Admit D S true t r.cost.den ∧ Yuta.Typing.Budget S.frame r.cost.den ∧
    Emits D.sig S (S.names.map (·.live)) t pair.1 ∧
    builds t = constructs pair.1 ∧
    (∀ i, P.consume t = some i ↔ pair.1.takes i ∧ P.names[i]? = some lin) ∧
    ∀ {env loc h m a f}, Fits P env loc (fun _ => 1) h m a f →
      Post P S t r.cost.den zero pair.2 env loc h m a f := by
  have e := r.output.emits (S.names.map (·.live))
  obtain ⟨box,op⟩ := instruction e perm
  refine ⟨r.typed,r.admit,r.budget,e,box,op,?_⟩
  intro env loc h m a f registered
  have w := registered.register (u := r.cost.den) fun i l => by
    have one := (r.budget i ⟨lin,.univ 0⟩ (by simp [Scope.frame,perm i l])).exact rfl
    unfold used; rw [one]; decide
  exact localRule r.admit perm w (plusZero _).symm fun _ l => linearLast r.budget l

open Surface.Machine

-- Execution of the value machine and the local heap guarantee refer to
-- exactly the same issued term. This does not identify a Value with a Ref.
theorem checkedRule (T : Table D) (M : Module D) (whole : Whole M.items)
    (ok : TermOK D M.scope t ty u) (perm : Permits P M.scope) :
    ∃ r, Direct.issue T.ready M.known t = .ok r ∧
      Executes (fun n => Direct.run T.ready M whole n r)
        (Surface.Machine.Holds D true · (M.scope.at_ t)) ∧
      ∀ {env loc h m a f}, Fits P env loc (fun _ => 1) h m a f →
        Post P M.scope t r.cost.den zero (generate r P perm).2 env loc h m a f := by
  obtain ⟨r,issue⟩ := Direct.issue_complete T.ready M.known ok
  exact ⟨r,issue,Direct.execute T M whole r,(derive r perm).2.2.2.2.2.2⟩


-- Even without choosing a logical node or proving its edge layout yet,
-- every successful physical operation preserves the caller's cells.
theorem traceOfPost {m' : Mem} {dest value}
    (post : Post P S t u v (operation P t) env loc h m a f)
    (step : operation P t (placed env loc) m dest value = some m') :
    ∃ b, Trace m a m' b := by
  by_cases box : builds t = true
  · simp only [operation,update,box,ite_true] at step
    split at step
    · contradiction
    next vacant =>
      cases step
      refine ⟨Research.Ownership.put a dest (some (m dest).gen),.more (.issue (p := dest) (v := value) ?_) .done⟩
      simp [alloc,vacant,write]
  · unfold Post at post
    rw [ite_eq_right box] at post
    obtain ⟨_,_,_,run,_,trace,_⟩ := post
    cases Option.some.inj (step.symm.trans (run dest value))
    exact ⟨_,trace⟩

theorem generatedSafe (r : Issued D S t) (perm : Permits P S)
    (registered : Fits P env loc (fun _ => 1) h m a f) {dest value m'}
    (step : (generate r P perm).2 (placed env loc) m dest value = some m') :
    ∃ b, Trace m a m' b ∧ Research.Ownership.Valid m' b f ∧
      (∀ i k, f i = some k → m' i = m i) ∧ (∀ i, (m i).gen ≤ (m' i).gen) := by
  have post := (derive r perm).2.2.2.2.2.2 registered
  obtain ⟨b,trace⟩ := traceOfPost post step
  exact ⟨b,trace,Research.Ownership.traceValid trace registered.valid⟩

#print axioms Fits.enclose
#print axioms generatedSafe
#print axioms premise
#print axioms derive
#print axioms checkedRule
end AutoRegion.IssuedMemory
