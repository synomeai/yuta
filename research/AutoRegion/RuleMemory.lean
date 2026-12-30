import TransportMemory

/-! One local memory operation per live rule. This is a specification of
the boundary after loading operands, not an interpreter for child code. -/
namespace AutoRegion.IssuedMemory
open UK2 UK3 OneContext Regions Authority
open Research.Ownership (Addr Rights Join Trace alloc write)
private abbrev lin : YutaUsage.Mode := .pass .linear

variable {D : Fams} {S P : Scope} {t ty : Expr}
  {env : Env} {loc : Place} {h : Regions.Heap} {m : Mem} {a f : Rights}
  {u v total : Uses}

-- The destination and payload come from the allocator and the value
-- representation. Neither logical references nor rights are arguments.
def builds : Expr → Bool
  | .lam .. | .pack .. | .intro .. => true
  | _ => false

def update (box : Bool) (operand : Option Nat) (addresses : Nat → Option Addr)
    (m : Mem) (dest : Addr) (value : Nat) : Option Mem :=
  if box then
    if (m dest).value.isSome then none else some (write m dest value)
  else some (retire m (target operand addresses))

-- Transfer the inputs used by the value to the frame. No edge of the
-- new shell can point to an exclusive ticket of the continuation.
theorem Fits.enclose (w : Fits P env loc total h m a f)
    (part : total = plus u v) (last : ∀ i, P.names[i]? = some lin → Last total i)
    {p : Ref} {n : Node} (edges : ∀ q ∈ n.edges, q.depth ≤ p.depth ∧ roots env u h q)
    (vacant : (m (loc p)).value = none) :
    ∃ inputs rest frame next, Join inputs rest a ∧ Join inputs f frame ∧
      Assigned P env loc u inputs ∧ Assigned P env loc v rest ∧
      Trace m rest (write m (loc p) n.value) next ∧
      Fits (P.put lin (.univ 0)) (push (some p) env) loc (UK3.push 1 v)
        (add h p n) (write m (loc p) n.value) next frame := by
  obtain ⟨inputs,rest,_,frame,j,_,jf,taken,keep⟩ := w.separate part last
  have step : alloc m rest (loc p) n.value =
      some (write m (loc p) n.value,Research.Ownership.put rest (loc p) (some (m (loc p)).gen)) := by
    simp [alloc,vacant,write]
  refine ⟨inputs,rest,frame,_,j,jf,taken.assigned,keep.assigned,.more (.issue step) .done,?_⟩
  apply keep.fresh (n := n) rfl (by change YutaUsage.Q.once ≠ .none; decide) step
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
          Fits (P.put lin (.univ 0)) (push (some p) env) loc (UK3.push 1 v)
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
    have demand : ∃ rem, u = plus ((S.consume t).elim zero delta) rem := by
      cases hit : S.consume t with
      | none => exact ⟨u,(zeroPlus u).symm⟩
      | some i => exact ad.useSplit (Scope.consume_iff.mp hit).1
    obtain ⟨rem,e⟩ := demand
    have all := part.trans ((congrArg (fun z => plus z v) e).trans (plusAssoc _ _ _))
    refine ⟨rem,e,?_,fun _ _ => by simp [update,skip],w.discharge (t := t) perm all last⟩
    intro i hit read
    rw [hit] at all
    exact read ((last i (Scope.consume_iff.mp hit).2).residual all)

-- A successful live premise, including a child that could not pass the
-- entire enclosing budget on its own. No second walk or issue is needed.
theorem premise (r : Good D S t) {bill : Sparse}
    (paid : (r.use true).run = some bill) (perm : Permits P S) :
    Param.Types D.sig S.ctx (S.at_ t) r.ty ∧ Admit D S true t bill.den ∧
    ∀ {env loc h m a f total v}, Fits P env loc total h m a f →
      total = plus bill.den v → (∀ i, S.names[i]? = some lin → Last total i) →
      Post P S t bill.den v (operation P t) env loc h m a f := by
  have ad := ((r.use true).iff_run bill.den).mp (by rw [paid]; rfl)
  exact ⟨r.eq ▸ r.typed,ad,fun w part last => localRule ad perm w part last⟩

theorem derive (r : TermOK D S t ty u) (perm : Permits P S)
    (registered : Fits P env loc (fun _ => 1) h m a f) :
    Post P S t u zero (operation P t) env loc h m a f := by
  have w := registered.register (u := u) fun i l => by
    have one := (r.budget i ⟨lin,.univ 0⟩ (by simp [Scope.frame,perm i l])).exact rfl
    unfold used; rw [one]; decide
  exact localRule r.admit perm w (plusZero _).symm fun _ l => linearLast r.budget l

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

theorem generatedSafe (r : TermOK D S t ty u) (perm : Permits P S)
    (registered : Fits P env loc (fun _ => 1) h m a f) {dest value m'}
    (step : operation P t (placed env loc) m dest value = some m') :
    ∃ b, Trace m a m' b ∧ Research.Ownership.Valid m' b f ∧
      (∀ i k, f i = some k → m' i = m i) ∧ (∀ i, (m i).gen ≤ (m' i).gen) := by
  have post := derive r perm registered
  obtain ⟨b,trace⟩ := traceOfPost post step
  exact ⟨b,trace,Research.Ownership.traceValid trace registered.valid⟩

#print axioms Fits.enclose
#print axioms generatedSafe
#print axioms premise
#print axioms derive
end AutoRegion.IssuedMemory
