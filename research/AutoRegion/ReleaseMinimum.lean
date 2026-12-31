import Yuta.Ownership.JointUse
import Yuta.Kernel.Minimality

/-! Least initial tickets for a ledger change and for preserving every
physical Transition boundary. Ledger microsteps may differ. -/
namespace AutoRegion.Joint.Release
open Research.Ownership
open Yuta.Minimality (Least required)
variable {m n : Heap} {a b f : Rights} {p : Addr} {g : Gen}

private def slice {α : Type} (keep : Addr → Bool) (base cur : Addr → α) :=
  fun i => if keep i then cur i else base i

private theorem slice_put {α : Type} (k : Addr → Bool) (base cur : Addr → α)
    (i : Addr) (x : α) :
    slice k base (put cur i x) =
      if k i then put (slice k base cur) i x else slice k base cur := by
  funext j
  by_cases e : j = i <;> cases h : k i <;> simp [slice,put,e,h]

variable (k : Addr → Bool) (base : Heap)

private theorem store (h : a p = some g) (v : Nat) :
    Trace (slice k base m) (slice k noneHeld a)
      (slice k base (write m p v)) (slice k noneHeld a) := by
  rw [write,slice_put]
  cases e : k p with
  | false => exact .done
  | true =>
    have t : slice k noneHeld a p = some g := by simp [slice,e,h]
    simpa [write,slice,e] using
      (Trace.more (.store (h := slice k base m) (v := v) t) .done)

private theorem replayStep (s : Step m a n b) (valid : Valid m a f) :
    Trace (slice k base m) (slice k noneHeld a)
      (slice k base n) (slice k noneHeld b) := by
  cases s with
  | store t => exact store k base t _
  | swap l r ne =>
    obtain ⟨v,w,eq⟩ := exchangeWrites valid l r ne
    rw [eq]
    exact appendTrace (store k base l w) (store k base r v)
  | @dispose _ _ _ p t =>
    rw [free,slice_put,slice_put]
    cases e : k p with
    | false => exact .done
    | true =>
      rename_i tag
      have tk : slice k noneHeld a p = some tag := by simp [slice,e,t]
      simpa [free,slice,e] using (Trace.more (.dispose (h := slice k base m) tk) .done)
  | @issue m a p v _ _ allocates =>
    unfold alloc at allocates
    split at allocates
    · contradiction
    next vacant =>
      cases allocates
      rw [slice_put,slice_put]
      cases e : k p with
      | false => exact .done
      | true => exact .more (.issue (p := p) (v := v) (by simp [alloc,slice,e,vacant])) .done

/-- Freeze all omitted cells and drop their tickets. -/
private theorem replay (run : Trace m a n b) (valid : Valid m a f) :
    Trace (slice k base m) (slice k noneHeld a)
      (slice k base n) (slice k noneHeld b) := by
  induction run with
  | done => exact .done
  | more s _ ih => exact appendTrace (replayStep k base s valid) (ih (preserves s valid).1)

def possible (m n : Heap) (a : Rights) :=
  ∃ f b, Valid m a f ∧ Trace m a n b

def owns (a : Rights) (x : Addr × Gen) := a x.1 = some x.2

def minimum (m n : Heap) : Rights := fun i => if m i = n i then none else active m i

/-- Only the original generation matters when one occupied address
changes. The cell may be freed or immediately reused. -/
theorem minimum_single (live : (m p).value ≠ none) (changed : m p ≠ n p)
    (same : ∀ i, i ≠ p → n i = m i) :
    minimum m n = ticket p (m p).gen := by
  funext i
  by_cases eq : i = p
  · subst i
    obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp live
    simp [minimum,changed,ticket,put,active,h]
  · simp [minimum,same i eq,ticket,put,eq,noneHeld]

theorem minimum_renewed (live : (m p).value ≠ none) :
    minimum m (renewed m p) = ticket p (m p).gen := by
  apply minimum_single live
  · intro eq
    have bad := congrArg Cell.gen eq
    simp [renewed,write,free,put] at bad
  · intro i ne; simp [renewed,write,free,put,ne]

theorem necessary (h : possible m n a) (changed : m p ≠ n p) (live : active m p = some g) :
    a p = some g := by
  obtain ⟨f,b,valid,run⟩ := h
  rcases valid p with ⟨_,frame⟩ | ⟨_,mine⟩
  · exact (changed ((traceValid run valid).2.1 p g (frame.trans live)).symm).elim
  · exact mine.trans live

/-- Only initially occupied cells can be put aside. A generation cannot
decrease, so a retained cell stays present at every physical boundary. -/
private noncomputable def needed (m n : Heap) (i : Addr) :=
  decide (m i ≠ n i ∨ (m i).value = none)

private theorem initialCut (run : Trace m a n b) (valid : Valid m a f) :
    slice (needed m n) noneHeld a = minimum m n := by
  funext i
  cases l : active m i with
  | none =>
    have z : a i = none := by
      rcases valid i with ⟨z,_⟩ | ⟨_,z⟩; exact z; exact z.trans l
    simp [slice,minimum,noneHeld,z,l]
  | some g =>
    by_cases e : m i = n i
    · have live : (m i).value ≠ none := by intro v; simp [active,v] at l
      simp [slice,needed,minimum,noneHeld,← e,live]
    · simp [slice,needed,minimum,e,l,necessary ⟨f,b,valid,run⟩ e l]

theorem least (run : Trace m a n b) (valid : Valid m a f) :
    Least (possible m n) owns (minimum m n) := by
  let keep := needed m n
  have r := replay keep m run valid
  have eq := initialCut run valid
  rw [show slice keep noneHeld a = _ from eq,show slice keep m m = m by funext i; simp [slice],
    show slice keep m n = n by funext i; by_cases e : m i = n i <;> simp [slice,keep,needed,e]] at r
  refine ⟨⟨fun i => if m i = n i then active m i else none,_,?_,r⟩,?_⟩
  · intro i
    by_cases e : m i = n i <;> simp [minimum,e]
  · rintro c h ⟨i,j⟩ hit
    change minimum m n i = some j at hit
    unfold minimum at hit
    split at hit
    · contradiction
    next e => exact necessary h e hit

/-- One fixed external frame, and one projection of rights for the entire
run. Every physical segment, including empty ones, must still be safe on
the identical stores and ledgers. Adjacent segments share projected rights. -/
def safe (h : Store) (m : Heap) (s : Store) (n : Heap) (a : Rights) :=
  ∃ F out, Valid m a F ∧ Transition h m a s n out ∧ ∀ {c d f}, Valid m c f → Transition h m c s n d →
    ∃ cut : Rights → Rights, cut c = a ∧
      ∀ {u x r v y t}, Transition h m c u x r → Transition u x r v y t →
        Transition v y t s n d →
        Valid x (cut r) F ∧ Transition u x (cut r) v y (cut t) ∧ Valid y (cut t) F

variable {h s : Store}

private theorem fixed {u x r} (start : Backed h m) (valid : Valid m a f)
    (pre : Transition h m a u x r) (post : Transition u x r s n b) :
    slice (needed m n) m x = x := by
  funext i
  unfold slice needed
  split
  · rfl
  next e =>
    simp [ne_eq] at e
    have lt : i < h.size := by
      apply Classical.byContradiction; intro bad
      exact e.2 (by simp [start i,bad])
    obtain ⟨ok,_,lo⟩ := traceValid pre.trace valid
    have hi := (traceValid post.trace ok).2.2 i
    rw [← e.1] at hi
    have same := Nat.le_antisymm hi (lo i)
    have read := (pre.keep (Array.getElem?_eq_getElem lt)
      (by intro _ eq; cases eq; exact same)).1
    have now := (Array.getElem?_eq_some_iff.mp read).choose
    change Cell.mk (m i).gen (m i).value = Cell.mk (x i).gen (x i).value
    rw [same,start i,pre.backed i,ite_eq_left lt,ite_eq_left now]

theorem safeLeast (start : Backed h m)
    (valid : Valid m a f) (run : Transition h m a s n b) :
    Least (safe h m s n) owns (minimum m n) := by
  have lower := least run.trace valid
  rw [lower.strengthen (other := safe h m s n)
    (fun _ ⟨F,out,ok,whole,_⟩ => ⟨F,out,ok,whole.trace⟩)]
  obtain ⟨F,out,init,tr⟩ := lower.1
  refine ⟨F,out,init,⟨tr,run.backed,run.closed,run.keep⟩,?_⟩
  intro c d frame ok whole
  let cut := slice (needed m n) noneHeld
  have first := initialCut whole.trace ok
  refine ⟨cut,first,?_⟩
  intro u x r v y t pre mid post
  have left := fixed start ok pre (mid.trans post (traceValid pre.trace ok).1)
  have right := fixed start ok (pre.trans mid ok) post
  have beginRun := replay (needed m n) m pre.trace ok
  have here : slice (needed m n) m m = m := by funext i; simp [slice]
  rw [here,left,first] at beginRun
  have vx := (traceValid beginRun init).1
  have seg := replay (needed m n) m mid.trace (traceValid pre.trace ok).1
  rw [left,right] at seg
  exact ⟨vx,⟨seg,mid.backed,mid.closed,mid.keep⟩,(traceValid seg vx).1⟩

theorem safe_iff (start : Backed h m) (valid : Valid m a f)
    (run : Transition h m a s n b) (i : Addr × Gen) :
    required (safe h m s n) owns i ↔ required (possible m n) owns i :=
  (safeLeast start valid run).required_congr (least run.trace valid) i

/-- At a backed boundary, the ledger value is always the index itself.
Thus a changed occupied cell loses its old ticket, even on reuse. -/
theorem required_iff {lo hi : Nat} (run : Trace m a n b) (valid : Valid m a f)
    (start : BackedSize lo m) (finish : BackedSize hi n) (p : Addr) (g : Gen) :
    required (possible m n) owns (p,g) ↔ active m p = some g ∧ active n p ≠ some g := by
  rw [← (least run valid).iff_required (p,g)]
  change minimum m n p = some g ↔ _
  by_cases e : m p = n p
  · simp [minimum,e,active]
  rw [minimum,ite_eq_right e]
  refine ⟨fun live => ⟨live,fun later => e ?_⟩,And.left⟩
  simp only [active,start p,finish p] at live later
  split at live <;> split at later <;> try contradiction
  rename_i old now
  have same := Option.some.inj (live.trans later.symm)
  have value : (m p).value = (n p).value := by rw [start,finish,ite_eq_left old,ite_eq_left now]
  change Cell.mk (m p).gen (m p).value = Cell.mk (n p).gen (n p).value
  rw [value, show (m p).gen = (n p).gen from same]

open Yuta.Admission Surface.Machine in
/-- Certification is about the particular physical view, not just the
logical mode. The slot must be boxed, granted and actually demanded. -/
theorem issued {D : Fams} {S P : Scope} {t : Yuta.Term.Expr} {ps : List Ptr} {h out : Store}
    (q : Issued D S t) (perm : IssuedMemory.Permits P S)
    (fit : Layout P ps q.cost.den h m a f) (start : Backed h m)
    (step : Transition h m a out n b) (p : Addr) (g : Gen) :
    required (safe h m out n) owns (p,g) ↔
      (∃ i, S.names[i]? = some (.linear) ∧ P.names[i]? = some (.linear) ∧
        used q.cost.den i ∧ ps[i]?.getD none = some p) ∧
      (m p).gen = g ∧ active n p ≠ some g := by
  rw [safe_iff start fit.valid step,required_iff step.trace fit.valid start step.backed]
  constructor
  · rintro ⟨live,lost⟩
    have e : m p ≠ n p := fun eq => lost (by unfold active at *; rwa [← eq])
    have tk := necessary ⟨f,b,fit.valid,step.trace⟩ e live
    obtain ⟨i,r,l,d,atI,rfl⟩ := (fit.assigned p).mp ⟨g,tk⟩
    obtain ⟨z,hit,rfl⟩ := Option.map_eq_some_iff.mp atI
    exact ⟨⟨i,perm i l,l,d,hit⟩,(current fit.valid tk).1,lost⟩
  · rintro ⟨⟨i,_,l,d,hit⟩,rfl,lost⟩
    obtain ⟨j,tk⟩ := (fit.assigned p).mpr ⟨i,ref p,l,d,by simp [slots,hit],rfl⟩
    exact ⟨(fit.valid.exclusive tk).2.trans (congrArg some (current fit.valid tk).1.symm),lost⟩

open Yuta.Admission IssuedMemory in
/-- For one discharge, the operand selected by the typing derivation
already determines the least grant before the operation runs. -/
theorem consumption {D : Fams} {S : Scope} {t : Yuta.Term.Expr}
    {env : Env} {loc : Place} {h : Regions.Heap}
    (q : Issued D S t) (fit : Fits S env loc q.cost.den h m a f) :
    let x := target q.consume (placed env loc)
    Least (possible m (retire m x)) owns
      (x.elim noneHeld fun i => ticket i (m i).gen) := by
  have result := least (conserve q fit).2.1 fit.valid
  suffices eq : minimum m (retire m (target q.consume (placed env loc))) =
      (target q.consume (placed env loc)).elim noneHeld (fun i => ticket i (m i).gen) by
    rwa [eq] at result
  cases e : target q.consume (placed env loc) with
  | none => funext i; simp [retire,minimum,noneHeld,Option.elim]
  | some z =>
    obtain ⟨_,_,_,_,live,_⟩ := IssuedMemory.load q fit e
    change minimum m (Research.Ownership.free m z) = ticket z (m z).gen
    apply minimum_single (by rw [live]; simp)
    · intro eq
      have bad := congrArg Cell.gen eq
      simp [free,Research.Ownership.put] at bad
    · intro i ne; simp [free,Research.Ownership.put,ne]

#print axioms safeLeast
#print axioms safe_iff
#print axioms least
#print axioms required_iff
#print axioms issued
#print axioms consumption

end AutoRegion.Joint.Release
