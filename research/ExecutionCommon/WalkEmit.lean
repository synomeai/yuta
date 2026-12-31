import RulesOnly
import ResourceAlgebra

/-! The resource target already emits both sequential fragments and parallel
lanes. Its generic correctness proof also applies to open terms. -/
namespace WalkEmit
open UK2 UK3 Param OneContext
open Yuta.Memory (TreeAt Program Frag)
variable {D : Fams} {S : Scope} {s : Sig} {g : Ctx} {t : Expr}

abbrev Code := Fused.Code ResourceAlgebra.backend
abbrev target := ResourceAlgebra.source

def Code.frag (c : Code s g t) (r : Fused.Renaming) : Frag :=
  (c.gen r : ResourceAlgebra.Piece).frag

theorem Code.lowerAt (c : Code s g t) {z} (er : TreeAt (flat s) g t z) :
    z.lower = c.frag id := by
  rw [Code.frag, ← c.atId er, ResourceAlgebra.Spec.correct]
  rfl

variable {d : Surface.Kernel} {a : Expr}

abbrev Output (d : Surface.Kernel) (t a : Expr) :=
  {_r : Fused.EntryResult target d t a // Whole d.module.items ∧ d.accepts t a = true}

abbrev Cache := Fused.SourceCache target
abbrev cache := Fused.prepareSource target

def compileWith (c : Cache d) (t a : Expr) : Option (Output d t a) :=
  match h : Fused.sourceWith d c t a with
  | none => none
  | some r => some ⟨r,c.whole,(Fused.sourceWith_ok c t a).mp (by rw [h]; rfl)⟩

theorem cached (c : Cache d) :
    (compileWith c t a).isSome = true ↔ d.accepts t a = true := by
  rw [← Fused.sourceWith_ok c]
  unfold compileWith
  split <;> simp_all

def compile (d : Surface.Kernel) (t a : Expr) : Option (Output d t a) :=
  if w : d.module.items.all (·.body.isSome) then
    compileWith (cache d (List.all_eq_true.mp w)) t a
  else none

theorem accepts :
    (compile d t a).isSome = true ↔ Whole d.module.items ∧ d.accepts t a = true := by
  unfold compile
  split
  · rename_i h
    exact (cached _).trans (and_iff_right (List.all_eq_true.mp h)).symm
  · rename_i h
    exact iff_of_false (by intro z; cases z) (fun q => h (List.all_eq_true.mpr q.1))

def compute (o : Output d t a) (n : Nat) := UK2.computeAt n o.val.out
def order (o : Output d t a) := M1.Direct.body (.eval [] o.val.out)
def programs (o : Output d t a) := (o.val.term.gen id : ResourceAlgebra.Piece).lanes
def program (o : Output d t a) := (Code.frag o.val.term id).program
def run (o : Output d t a) := Arena.Pop.evaluateWith (Arena.Live.retire d.fams.sig) (program o)

-- This comparison runs only in Prop. In particular it does not call walk
-- again in the generated code. Good.out is the exact source projection.
theorem original (o : Output d t a) :
    let n : Known d.fams (scope d.module.items) := d.module.eq ▸ d.module.known
    ∃ info, OneContext.walk d.log.tabled.table.2.ready n (d.entry t) = .yes info ∧
      info.out = o.val.out ∧ (info.use true).run.map Sparse.den = some o.val.usage.den := by
  intro n
  cases h : OneContext.walk d.log.tabled.table.2.ready n (d.entry t) with
  | no bad => exact (bad ⟨⟨_,o.val.checked.typed⟩,_,_,o.val.checked.admit⟩).elim
  | yes g => exact ⟨g,rfl,g.eq.trans o.val.eq.symm,((g.use true).iff_run _).mpr o.val.checked.admit⟩

def input (o : Output d t a) : RulesOnly.Input d t a :=
  ⟨o.val.out,o.property.1,o.property.2,o.val.eq⟩

def normal (o : Output d t a) := M1.Total.nf o.val.out (RulesOnly.strong (input o))

-- For any context, a compiled fragment agrees with direct emission.
theorem fragment (tab : Tabled D) (ctx : Formed D.sig g) (j : Has D.sig g t)
    (c : Code D.sig g t) {u} (sp : Spends (flat D.sig) g t u) :
    c.frag id = (Direct.emit (Generate.ready tab) ctx t j).val := by
  obtain ⟨tr,p⟩ := Yuta.Memory.erasePaid (by simp [flat,tab.table.2.closed]) sp
  have same : tr.lower = c.frag id := c.lowerAt p.tree
  exact same.symm.trans ((Direct.emit (Generate.ready tab) ctx t j).property
    (fun _ _ k => ⟨_,k,.refl _⟩) p.tree.lower)

theorem projections (o : Output d t a) :
    program o = RulesOnly.program (input o) ∧
    (∀ n, programs o n = RulesOnly.programs (input o) n) ∧
    compute o = RulesOnly.compute (input o) ∧ order o = RulesOnly.order (input o) := by
  obtain ⟨u,tr,_,paid,eq,all⟩ := RulesOnly.paid (input o)
  have tree : TreeAt (flat d.fams.sig) (scope d.module.items).ctx (Generate.Entry d t) tr := by
    rw [wholeCtx o.property.1,Generate.Entry,← o.val.eq]
    exact paid.tree
  have gen := o.val.term.atId tree
  refine ⟨?_,?_,rfl,rfl⟩
  · rw [eq]
    exact congrArg Frag.program (Code.lowerAt o.val.term tree).symm
  · intro n
    rw [programs,← gen,ResourceAlgebra.Spec.correct,all]; rfl

open Arena Arena.Pop Yuta.Memory Yuta.Memory.Model
theorem serial (o : Output d t a) :
    programs o 0 = [program o] ∧
    (∃ hist b f, SoundBook d.fams.sig b ∧
      Conserve.Conserved (program o) hist (shareAt d.fams.sig b.ty) f) ∧
    ∃ s v y, OwnedStore s ∧ Conserve.Scoped s v ∧
      Live.ResultOf d.fams.sig (program o) s v y ∧ Star o.val.out y ∧ Star y (normal o) ∧
      (∃ n, ∀ m ≥ n, run o m = some (s,v)) ∧
      (∃ n, ∀ m ≥ n, compute o m = .ok (normal o)) := by
  obtain ⟨p,ps,_⟩ := projections o
  unfold run
  rw [ps,p]
  exact RulesOnly.serial (input o)

theorem parallel (o : Output d t a) (n : Nat) :
    let ps := programs o n
    DerivationIR.SafePool d.fams.sig ps ps.length := by
  rw [(projections o).2.1 n]
  exact RulesOnly.execute (input o) n
-- The exact payload certified by the demand checker is shared by every
-- choice of depth. There is no schedule or heap traversal in the bill.
theorem realized {c : Cache d} {o : Output d t a} (hit : compileWith c t a = some o) :
    let n : Known d.fams (scope d.module.items) := d.module.eq ▸ d.module.known
    ∃ info, WalkWith.walkBoth d.log.tabled.table.2.ready n (d.entry t) = .yes info ∧
      (Fused.realize (src := target) info c.env).run =
        some (o.val.usage,o.val.term) ∧
      compute o = (fun fuel => UK2.computeAt fuel info.out) ∧
      (∃ hist b f, SoundBook d.fams.sig b ∧
        Conserve.Conserved (program o) hist (shareAt d.fams.sig b.ty) f) ∧
      ∀ depth, let ps := programs o depth
               DerivationIR.SafePool d.fams.sig ps ps.length := by
  have source : Fused.sourceWith d c t a = some o.val := by
    unfold compileWith at hit
    split at hit <;> first | contradiction | cases hit; assumption
  unfold Fused.sourceWith at source
  split at source <;> try contradiction
  split at source <;> try contradiction
  rename_i eq
  have chk := Fused.check_realized eq
  obtain ⟨info,visit,out,_,bill,term⟩ := chk
  have same := Option.some.inj source
  subst_vars
  refine ⟨info,visit,?_,?_,(serial o).2.1,parallel o⟩
  · exact (Fused.realize_some (src := target) _ _ _ _).mpr ⟨bill,o.val.checked.budget,term⟩
  · rw [out]; rfl

-- The reconstruction function and job list occur only in this proposition.
open Weave in
theorem parallelResult (o : Output d t a) (depth : Nat) :
    let ps := programs o depth
    ∃ js f, Weave.Plan d.fams [o.val.out] js f ∧ ps = js.map DerivationIR.leaf ∧
      ∃ len out, ∃ ys : Fin js.length → Expr,
        let cut := Live.retire d.fams.sig
        let jobs := fun i : Fin js.length => DerivationIR.code ps i.val
        (∃ w : List (Event len), Linear w) ∧ Guarantee cut jobs len out ∧
        (∀ u v : List (Event len), Linear (u ++ v) → DerivationIR.Placed (play cut jobs u)) ∧
        (∀ i : Fin js.length, Weave.Represents d.fams.sig js[i] (out i) (ys i)) ∧
        ∃ y, f (List.ofFn ys) = [y] ∧ Star o.val.out y ∧ Star y (normal o) := by
  rw [(projections o).2.1 depth]
  exact RulesOnly.parallel (input o) depth

theorem success (o : Output d t a) {m n s v nf}
    (cpu : compute o m = .ok nf) (machine : run o n = some (s,v)) :
    OwnedStore s ∧ Conserve.Scoped s v ∧ ∃ y,
      Live.ResultOf d.fams.sig (program o) s v y ∧ Star o.val.out y ∧ Star y nf := by
  unfold run at machine
  rw [(projections o).1] at machine ⊢
  exact RulesOnly.success (input o) cpu machine

-- No dependence on closed roots here. Apply the existing physical split to
-- the masks of the two actual generators, including under binders.
open Arena.Conserve Arena.Partition
theorem partition {b σ r u v e} {f : Nat → List Nat} (L : Owner.Tickets)
    (tab : Tabled D) (ctx : Formed D.sig g)
    (j : Has D.sig g t) (k : Has D.sig g e)
    (l : Spends (flat D.sig) g t u) (h : Spends (flat D.sig) g e v)
    (x : Code D.sig g t) (y : Code D.sig g e)
    (stock : Stock D.sig b g σ r (plus u v) (fun i =>
      (x.frag id).uses i || (y.frag id).uses i))
    (nd : (rights f r).Nodup) :
    let a := (x.frag id).uses
    let z := (y.frag id).uses
    let total := pick L (due f (plus u v) r)
    let left := pick L (due f u r)
    let right := pick L (due f v r)
    (∀ i, a i = true → z i = true → ∃ x, r[i]? = some (some x) ∧ x.mode = reuse) ∧
    Research.Ownership.Join total (pick L (rights f (burn z (burn a r)))) (pick L (rights f r)) ∧
    Research.Ownership.Join left right total ∧ Research.Ownership.Join right left total := by
  rw [fragment tab ctx j x l,fragment tab ctx k y h] at stock ⊢
  exact RulesOnly.partition L tab ctx j k l h stock nd

-- Local equations for the actual code generator. Depth is selected by
-- the consumer, after the checking and ownership premises have been fixed.
open ResourceAlgebra in
theorem pairLanes {a x y b c A B} (j : Join a (.sigma b c A B))
    (l : Code s g x) (r : Code s g y) (ρ : Fused.Renaming) (n : Nat) :
    let z : Piece := (target.pair j l r).gen ρ
    z.lanes 0 = [lane [z.frag]] ∧
    z.lanes (n+1) =
      (if b.live then (l.gen ρ : Piece).lanes n else [lane []]) ++
      (if c.live then (r.gen ρ : Piece).lanes n else [lane []]) := by
  refine ⟨rfl,?_⟩
  cases hb : b.live <;> cases hc : c.live <;>
    simp [target,source,Fused.runtime,Fused.pair,Fused.Algebra.generators,Fused.Algebra.inputs,backend,ResourceAlgebra.build,divide,children,ResourceAlgebra.scatter,hb,hc]

open ResourceAlgebra in
theorem appLane {f x k b a e} (ok : Tidy s) (j : Types s g f (.pi k b a e))
    (l : Code s g f) (r : Code s g x) (ρ : Fused.Renaming) (n : Nat) :
    let z : Piece := (target.application ok j l r).gen ρ
    z.lanes n = [lane [z.frag]] := by rfl

-- Invert the parent's actual demand. Neither child needs a separately
-- supplied typing or usage derivation. The input environment may alias.
open ResourceAlgebra in
theorem pairSplit {a x y A B b σ r w} {f : Nat → List Nat} (L : Owner.Tickets)
    (tab : Tabled D) (ctx : Formed D.sig g) (typed : Has D.sig g (.pack a x y))
    (j : Join a (.sigma linear linear A B))
    (pay : Spends (flat D.sig) g (.pack a x y) w)
    (l : Code D.sig g x) (h : Code D.sig g y)
    (stock : Stock D.sig b g σ r w (fun i => (l.frag id).uses i || (h.frag id).uses i))
    (nd : (rights f r).Nodup) :
    let z : Piece := (target.pair j l h).gen id
    (∀ n, z.lanes (n+1) = (l.gen id : Piece).lanes n ++ (h.gen id : Piece).lanes n) ∧
    (∀ i, (l.frag id).uses i = true → (h.frag id).uses i = true →
      ∃ a, r[i]? = some (some a) ∧ a.mode = reuse) ∧
    ∃ u v, Spends (flat D.sig) g x u ∧ Spends (flat D.sig) g y v ∧ w = plus u v ∧
      Research.Ownership.Join (pick L (due f u r)) (pick L (due f v r)) (pick L (due f w r)) ∧
      Research.Ownership.Join (pick L (due f v r)) (pick L (due f u r)) (pick L (due f w r)) := by
  refine ⟨fun n => (pairLanes j l h id n).2,?_⟩
  obtain ⟨_,_,_,_,_,_,tx,ty⟩ := packNeeds typed
  cases pay with
  | pack meet args =>
    rw [flatAct] at meet
    obtain ⟨rfl,rfl,_⟩ := (j.symm.trans meet).sigma
    cases args with
    | cons px rest =>
      cases rest with
      | cons py tail =>
        cases tail
        have unit (u : Uses) : times linear.weight u = u := funext fun _ => YutaUsage.Rig.om _
        simp only [unit,plusZero] at stock ⊢
        have parts := partition L tab ctx ⟨_,tx⟩ ⟨_,ty⟩ (px rfl) (py rfl) l h stock nd
        exact ⟨parts.1,_,_,px rfl,py rfl,rfl,parts.2.2⟩

#print axioms pairSplit
#print axioms OneContext.WalkWith.forgetWalk
#print axioms accepts
#print axioms original
#print axioms projections
#print axioms serial
#print axioms parallel
#print axioms realized
#print axioms parallelResult
#print axioms success
#print axioms partition
end WalkEmit
