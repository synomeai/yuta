import JointInitial
import Yuta.Kernel.Dependencies

/-! Reuse an open executable after linking and filling its interface.
The destination provides its own declarations, heap and physical grants. -/
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Admission Surface.Machine
variable {D : Fams} {S : Scope} {t a : Expr} {r : Ren} {xs : List Item}

def relink (P : Scope) (width : Nat) (r : Ren) (q : Issued D S t) : Entry :=
  let grant := ((subject t).map r.to).filter fun i => P.names[i]? == some (.pass .linear)
  make grant (plan width (r.pull q.cost.den)) (q.output.returnRoot.rename r)
    (q.output.build (S.names.map (·.live)) (r.then .same) (k := .closure) ops)

theorem relink_eq {r : Ren} {S' : Scope}
    {q : Issued D S t} {q' : Issued D S' (Yuta.Metatheory.run r.sub t)}
    (moved : Yuta.Admission.Issued.Transports r q q') (P : Scope) :
    relink P S'.names.length r q = link P q' := by
  have eq := congrArg (fun f : Native.Fragment => f.atSlots .same (k := .closure) ops)
    moved.fragment
  change q'.output.build _ .same (k := .closure) ops =
    q.output.build _ (r.then .same) (k := .closure) ops at eq
  unfold relink link linkOutput Scope.consume
  rw [DirectHeap.subject_rename,moved.2.1,eq]
  have same : q'.output.freshElim = q.output.freshElim := by
    rw [Bool.eq_iff_iff,q'.output.freshElim_iff,q.output.freshElim_iff,freshRename]
  unfold Direct.Output.returnRoot Direct.Output.root
  rw [same,moved.2.2.2.1]
  split <;> rfl

/-- Only the old executable and the destination module are runtime inputs.
Reindex the sparse bill before the ordinary module loader selects entries. -/
def reuseAssembly (m : Yuta.Admission.Module D) (r : Ren) (q : Issued D S t) :=
  assembleWith m (Direct.demand (q.cost.reindex r 0))
    (fun P => relink P m.scope.names.length r q)

/-- One witness connects the emitting checker, the value executable and the
physical executable. The fresh checker occurs only in the specification. -/
def Reused (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D) (r : Ren)
    (q : Issued D S t) (a : Expr) : Prop :=
  ∃ next, Direct.checked T.ready m.known (Yuta.Metatheory.run r.sub t) (Yuta.Metatheory.run r.sub a) = some next ∧
    Issued.Transports r q next ∧
    next.output.emit (m.scope.names.map (·.live)) =
      (q.output.emit (S.names.map (·.live))).rename r ∧
    (∀ P, relink P m.scope.names.length r q = link P next) ∧
    (Whole m.items → SafeRun D m.scope (Yuta.Metatheory.run r.sub t) next.ty next.cost.den (reuseAssembly m r q))

theorem filling_iff (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D)
    (built : Built D xs) (ext : Extends D r S (scope xs)) (fill : Filling D xs m.items)
    {k : Known D S} {q : Issued D S t} (hit : Direct.checked T.ready k t a = some q) :
    Reused T m r q a ↔
      ∀ i mode, r.back i = none → (scope xs).names[i]? = some mode → YutaUsage.Fits mode 0 := by
  have moved := (fill.transport T built
    (fun U => Extends D r S U ∧ U.names = (scope xs).names)
    (by
      intro U V f h
      exact ⟨h.1.follow T.ready f,by cases f; exact h.2⟩) ⟨ext,rfl⟩).2
  rw [← m.eq] at moved
  have transfer := Direct.checked_transport_iff T.ready k m.known moved.1 hit
  rw [moved.2] at transfer
  refine ⟨fun ⟨next,e,tr,_⟩ => transfer.mp ⟨next,e,tr⟩,fun free => ?_⟩
  obtain ⟨next,e,tr⟩ := transfer.mpr free
  refine ⟨next,e,tr,tr.fragment,relink_eq tr,fun whole => ?_⟩
  apply safeRun T m whole next _ (relink_eq tr)
  rw [tr.2.1,← Sparse.denReindex]
  exact Direct.demand_iff _

/-- The actual reviser supplies both the open interface and all filling steps. -/
theorem revise_reuse_iff (T : Yuta.Admission.Table D) (start : Linked D xs)
    (late : List Item) (h : Prepared D (late ++ xs))
    {k : Known D (scope (late ++ xs))} {q : Issued D (scope (late ++ xs)) t}
    (hit : Direct.checked T.ready k t a = some q)
    {bs l} (edited : start.revise T late h bs = some l) :
    Reused T l.out (along start.ren late) q a ↔
      ∀ i mode, (along start.ren late).back i = none →
        (scope (renamed start.ren late ++ start.out.items)).names[i]? = some mode →
        YutaUsage.Fits mode 0 := by
  obtain ⟨built,ext⟩ := start.over T late h
  exact filling_iff T l.out built ext (start.revise_filling T late h bs edited) hit

theorem Reused.valid {T : Yuta.Admission.Table D} {m : Yuta.Admission.Module D} {q : Issued D S t}
    (ok : Reused T m r q a) (whole : Whole m.items) :
    (runAssembly (reuseAssembly m r q)).valid := by
  obtain ⟨_,_,_,_,_,safe⟩ := ok
  exact (safe whole).valid

def runReused {T : Yuta.Admission.Table D} (m : Yuta.Admission.Module D) (r : Ren) (q : Issued D S t)
    (ok : Reused T m r q a) (whole : Whole m.items) : Result :=
  (runAssembly (reuseAssembly m r q)).get (ok.valid whole)

#print axioms filling_iff
#print axioms revise_reuse_iff
end AutoRegion.Joint.Closure.IssuedRun
