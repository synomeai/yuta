import research.MeaningAcceptanceBoundary

namespace Yuta.Computation.Original
open Surface Reread UK3 Contracts
open UK2 hiding Val cost
open Meaning (Val evalAt applyAt)
open OneContext.Moves (Ev)

variable {a : List Module} {ws : List Val} {f : Val} {R : Spec}

/-- The exact demand made by a finite spine of applications. -/
def demand (a : List Module) : List Val → Spec → Spec
  | [],R => R
  | x::xs,R => Arrow a (AtValue x) (fun _ => demand a xs R)

theorem demanded : Client a (demand a ws R) ws R := by
  induction ws with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

theorem demand_iff : demand a ws R f ↔
    ∃ o, Meaning.Comp.gives (applyAt a · f ws) o ∧ R o := by
  refine ⟨demanded.progress,?_⟩
  induction ws generalizing f with
  | nil =>
    rintro ⟨o,⟨n,ap⟩,post⟩
    dsimp only at ap
    rw [applyNil] at ap
    cases ap
    exact post
  | cons x xs ih =>
    rintro ⟨o,⟨n,ap⟩,post⟩ z hz
    cases (show z = x from hz)
    dsimp only at ap
    cases f with
    | fn =>
      obtain ⟨i,v,_,h,k⟩ := applySplit ap
      exact ⟨v,⟨_,h⟩,ih ⟨o,⟨i,k⟩,post⟩⟩
    | proof =>
      rw [applyProof] at ap
      cases ap
      exact ⟨.proof,⟨0,applyProof⟩,ih ⟨_,⟨0,applyProof⟩,post⟩⟩
    | pair | con => cases n <;> cases ap

theorem weakest {P} (client : Client a P ws R) (valid : P f) :
    demand a ws R f := demand_iff.mpr (client.progress valid)

/-- Once comparison holds, the weakest *source* obligation is also
necessary and sufficient for the combined observation. -/
theorem Covered.exactDemand {w r} (c : Covered w a) (member : r ∈ entries w a)
    {xs : List Expr} {A p} (sig : signature w r = some A)
    (args : Suits w.env.kernel.fams.sig (marksOf (pieces w a)) a ws
      (xs.map (placed w.env.kernel)) A)
    (start : Meaning.Runs a r.home [] (.name p r.name []) f) :
    let d := w.env.kernel
    let t := xs.foldl Expr.app (.global r.target)
    demand a ws R f ↔ ∃ B o, source a r.home r.name p ws o ∧ R o ∧
      (∀ K, At d.fams.sig (marksOf (pieces w a)) a K o (placed d t) B) ∧
      ∀ ty, Ev (placed d ty) B → d.accepts t ty = true →
        Machine.Runs (fun i => Machine.loadAt d.families i d.module.items (d.entry t))
          (Realizes d (marksOf (pieces w a)) a (placed d ty) o (placed d t)) := by
  constructor
  · intro live
    exact c.totalCalls member start live A sig ws xs R demanded args
  · rintro ⟨_,o,⟨g,n,l,ev,ap⟩,post,_⟩
    cases Meaning.Runs.unique start ⟨n,ev⟩
    exact demand_iff.mpr ⟨o,⟨l,ap⟩,post⟩

/-- A name may already evaluate to a closure in the open program. Its
applications are required to satisfy the client's contract only *after*
filling. Neither the results of applications nor a Coverage certificate
are inputs. The comparison uses the linked source, including law erasure. -/
theorem acceptedClient {all ms : List Module} {b : Built} (H : Tables)
    (written : b.world.written all = .ok ms) (ok : everythingWith H all b = .ok ())
    (whole : Whole b.world) (ext : Extends a (sourceOf ms b.world))
    {m x r p} (entry : meant? [wholePiece ms b.world] m x = some r)
    (start : Meaning.Runs a m [] (.name p x []) f)
    {P} (client : Client (sourceOf ms b.world) P ws R) (valid : P f)
    {us} (args : Suits b.world.env.kernel.fams.sig
      (marksOf (Worlds.pieces (sites ms b {}))) (sourceOf ms b.world)
      ws us (r.val.1.map.act r.val.2.ty)) :
    ∃ B o, source (sourceOf ms b.world) m x p ws o ∧ R o ∧
      ∀ K, At b.world.env.kernel.fams.sig (marksOf (Worlds.pieces (sites ms b {})))
        (sourceOf ms b.world) K o (us.foldl .app (r.val.1.map.glob r.val.2.key)) B := by
  obtain ⟨n,h⟩ := start
  have run := (ext.steps n).1 _ _ _ _ h
  obtain ⟨o,⟨i,ap⟩,post⟩ := demand_iff.mp (weakest client valid)
  obtain ⟨B,go⟩ := uniform args
  exact ⟨B,o,⟨f,n,i,run,ap⟩,post,go (acceptedWith H written ok whole entry run) ap⟩

/-- The stronger certificate for the original source additionally gives
the machine result. An open closure may make new calls after linking. -/
theorem Covered.clientAfterLink {w r b} (c : Covered w b) (ext : Extends a b)
    (member : r ∈ entries w b) {xs : List Expr} {A p} (sig : signature w r = some A)
    (args : Suits w.env.kernel.fams.sig (marksOf (pieces w b)) b ws
      (xs.map (placed w.env.kernel)) A)
    (start : Meaning.Runs a r.home [] (.name p r.name []) f)
    {P} (client : Client b P ws R) (valid : P f) :
    let d := w.env.kernel
    let t := xs.foldl Expr.app (.global r.target)
    ∃ B o, source b r.home r.name p ws o ∧ R o ∧
      (∀ K, At d.fams.sig (marksOf (pieces w b)) b K o (placed d t) B) ∧
      ∀ ty, Ev (placed d ty) B → d.accepts t ty = true →
        Machine.Runs (fun i => Machine.loadAt d.families i d.module.items (d.entry t))
          (Realizes d (marksOf (pieces w b)) b (placed d ty) o (placed d t)) := by
  obtain ⟨n,h⟩ := start
  exact (c.exactDemand member sig args ⟨n,(ext.steps n).1 _ _ _ _ h⟩).mp (weakest client valid)

/-- Every leaf is a checked entry of the completed world. The obligation
on a supplied function is its source contract, never a machine run. -/
def Provided (ms : List Module) (b : Built) (x : String) (v : Val)
    (t A : Expr) (P : Spec) : Prop :=
  let d := b.world.env.kernel
  P v ∧ ∃ m r p ty,
    meant? [wholePiece ms b.world] m x = some r ∧
    Meaning.Runs (sourceOf ms b.world) m [] (.name p x []) v ∧
    d.accepts (.global r.val.2.key) ty = true ∧
    t = placed d (.global r.val.2.key) ∧ A = placed d ty ∧
    Ev t (r.val.1.map.glob r.val.2.key) ∧ Ev A (r.val.1.map.act r.val.2.ty)

/-- Every finite call constructed from provided names has a source result
and a machine result satisfying the same contract. No obligation for a
compound call is assumed. Names and marks are those of acceptedWith. -/
theorem acceptedAssembly {all ms : List Module} {b : Built} (H : Tables)
    (written : b.world.written all = .ok ms) (ok : everythingWith H all b = .ok ())
    (whole : Whole b.world) {t A P}
    (call : Assembly b.world.env.kernel (marksOf (Worlds.pieces (sites ms b {})))
      (sourceOf ms b.world) (Provided ms b) t A P) :
    let d := b.world.env.kernel
    let M := marksOf (Worlds.pieces (sites ms b {}))
    let src := sourceOf ms b.world
    ∃ v z, Trace d M src (Provided ms b) call v z ∧ Live d M src A P v t z := by
  apply assemble call
  rintro x v u B Q ⟨contract,m,r,p,ty,entry,⟨n,start⟩,typed,rfl,rfl,term,type⟩
  have rel := fun K => (acceptedWith H written ok whole entry start K).conv term type
  obtain ⟨z,h,_⟩ := realize_load (List.all_eq_true.mp whole) typed rel
  exact ⟨z,contract,h⟩

#print axioms acceptedAssembly
#print axioms acceptedClient
#print axioms Covered.clientAfterLink
end Yuta.Computation.Original
