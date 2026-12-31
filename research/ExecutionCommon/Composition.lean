import ResourceAlgebra
import OwnedOrder

/-! A single construction spine. A sequential boundary seals its inputs.
An introduction keeps only its constructor and children until demand. -/
namespace Composition
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop
open YutaUsage (Grant)
open ResourceAlgebra (Piece)

inductive Head where
  | pair (b c : Grant)
  | node (k : String) (i : Nat) (ms : List Grant)

def Head.modes : Head → List Grant
  | .pair b c => [b,c]
  | .node _ _ ms => ms

def Head.op : Head → Op
  | .pair b c => .pack b c
  | .node k i ms => .intro k i ms

inductive Plan where
  | seq (f : Frag)
  | beside (h : Head) (xs : List Plan)

def Plan.seal : Plan → Frag
  | .seq f => f
  | .beside h xs => .make h.op (xs.map Plan.seal)

-- At a cut, emit just that subtree. No parent fragment is constructed
-- for expanded nodes. Erased positions have no program steps.
def spread (go : Plan → List Program) : List Grant → List Plan → List Program
  | [],_ => []
  | m::ms,xs =>
    if m.live then match xs with
      | [] => []
      | x::rest => go x ++ spread go ms rest
    else ⟨[],[]⟩ :: spread go ms xs

def emit : Nat → Plan → List Program
  | 0,p => [p.seal.program]
  | _+1,.seq f => [f.program]
  | n+1,.beside h xs =>
    if h.modes.isEmpty then [(Plan.beside h xs).seal.program]
    else spread (emit n) h.modes xs

def backend : Fused.Algebra where
  Term := Plan
  Args := List Plan
  Arms := List Frag.Arm
  Result := Plan
  var i := .seq (.var i)
  imm := .seq .imm
  fn _ b _ t := .seq (.fn b t.seal)
  call f xs := .seq (.call f.seal (xs.map Plan.seal))
  pair b c := .beside (.pair b c)
  node k i ms := .beside (.node k i ms)
  split b c x t := .seq (.split b c x.seal t.seal)
  dispatch k x bs := .seq (.dispatch k x.seal bs)
  nil := []
  cons := List.cons
  empty := []
  branch ms bits x xs := ⟨ms,bits,x.seal⟩ :: xs
  finish := id

def compile (d : Surface.Kernel) (x a : Expr) : Option Plan :=
  Fused.compileRuntime backend d x a

def joint := Fused.compileFor backend

namespace Spec
noncomputable def view (p : Plan) : Piece := ⟨p.seal,fun n => emit n p⟩

theorem fields (n : Nat) (ms : List Grant) (xs : List Plan) :
    spread (emit n) ms xs = ResourceAlgebra.children n ms (xs.map view) := by
  unfold ResourceAlgebra.children
  induction ms generalizing xs with
  | nil => rfl
  | cons m ms ih =>
    cases h : m.live
    · simp only [spread,ResourceAlgebra.scatter,h,Bool.false_eq_true,↓reduceIte,ih]; rfl
    · cases xs <;> simp only [List.map,spread,ResourceAlgebra.scatter,h,↓reduceIte,ih] <;> rfl

theorem seq (f : Frag) : view (.seq f) = ResourceAlgebra.single f := by
  unfold view ResourceAlgebra.single
  simp only [Plan.seal]
  congr 1
  funext n; cases n <;> simp only [emit,Plan.seal] <;> rfl

theorem beside (h : Head) (xs : List Plan) :
    view (.beside h xs) =
      ResourceAlgebra.build (.make h.op (xs.map Plan.seal)) h.modes (xs.map view) := by
  unfold view ResourceAlgebra.build
  simp only [Plan.seal]
  congr 1
  funext n
  cases n with
  | zero => simp only [emit,Plan.seal]; rfl
  | succ n => simp only [emit,fields,Plan.seal]; rfl

theorem fusion (t : Tree) :
    ResourceAlgebra.backend.eval t = view (backend.eval t) := by
  induction t using Tree.rec
    (motive_2 := fun xs => ResourceAlgebra.backend.args xs = List.map view (backend.args xs))
    (motive_3 := fun bs => ResourceAlgebra.backend.arms bs = backend.arms bs) <;>
    intros <;> simp only [Fused.Algebra.eval,Fused.Algebra.args,Fused.Algebra.arms, *]
  all_goals
    simp only [backend,ResourceAlgebra.backend,List.map_cons,List.map_nil,seq,beside,List.map_map]
  all_goals rfl
end Spec

variable {d : Surface.Kernel} {x a : Expr} {p : Plan}

-- The old pair of outputs exists only on the specification side.
theorem projection (d : Surface.Kernel) (x a : Expr) :
    ResourceAlgebra.compile d x a = (compile d x a).map Spec.view := by
  change Fused.compileRuntime ResourceAlgebra.backend d x a =
    (Fused.compileRuntime backend d x a).map Spec.view
  rw [Fused.runtime_eq,Fused.runtime_eq]
  cases Generate.generate d x a with
  | none => rfl
  | some t => exact congrArg some (Spec.fusion t)

theorem projects (hit : compile d x a = some p) :
    ResourceAlgebra.compile d x a = some (Spec.view p) := by
  rw [projection,hit]; rfl

theorem joint_eq {o} (hit : joint d x a = some o) :
    compile d x a = some o.payload := by
  change Fused.compileFor backend d x a = some o at hit
  change Fused.compileRuntime backend d x a = _
  rw [← Fused.runtime_projection,hit]; rfl

open Arena.Flow Arena.Conserve Arena.Partition
open Research.Ownership (Join)

theorem mask {sig g t tr u} (c : Fused.Code backend sig g t)
    (paid : Paid (Param.flat sig) g t tr u) :
    Mask u (c.gen id : Plan).seal.uses := by
  apply c.mask (fun z : Plan => z.seal.uses) _ paid
  intro z
  change (Spec.view (backend.eval z)).frag.uses = _
  rw [← Spec.fusion]
  exact ResourceAlgebra.reads z

-- Works for open siblings. The ledger is restricted, never duplicated.
theorem partition {sig b g σ r u v t z t' z'} {f : Nat → List Nat} (L : Owner.Tickets)
    (l : Fused.Code backend sig g t) (h : Fused.Code backend sig g t')
    (pl : Paid (Param.flat sig) g t z u) (pr : Paid (Param.flat sig) g t' z' v)
    (stock : Stock sig b g σ r (plus u v)
      (fun i => (l.gen id : Plan).seal.uses i || (h.gen id : Plan).seal.uses i))
    (nd : (rights f r).Nodup) :
    let mid := burn (l.gen id : Plan).seal.uses r
    let rest := burn (h.gen id : Plan).seal.uses mid
    let total := due f (plus u v) r
    Join (pick L total) (pick L (rights f rest)) (pick L (rights f r)) ∧
    Join (pick L (due f u r)) (pick L (due f v r)) (pick L total) ∧
    Join (pick L (due f v r)) (pick L (due f u r)) (pick L total) ∧
    ∀ i, (l.gen id : Plan).seal.uses i = true → (h.gen id : Plan).seal.uses i = true →
      ∃ x, r[i]? = some (some x) ∧ x.mode = reuse := by
  have left := mask l pl
  have right := mask h pr
  have shared := (Conserve.siblings left right stock).1
  obtain ⟨frame,parts⟩ := Partition.context (L := L) left right stock nd
  rw [Conserve.unaffected right shared] at parts
  exact ⟨frame,parts,parts.comm,shared⟩

open Weave DerivationIR

def memory (sig : Param.Sig) (depth : Nat) (plan : Plan)
    (ids : List (Fin (emit depth plan).length)) :=
  DerivationIR.read (launch sig (emit depth plan) ids)

theorem execute (hit : compile d x a = some p) (depth : Nat) :
    let ps := emit depth p
    ∃ len : Fin ps.length → Nat, ∃ out : Fin ps.length → Weave.State,
      (∃ w : List (Event len), Linear w) ∧
      ∀ u v : List (Event len), Linear (u ++ v) →
        launch d.fams.sig ps ((u ++ v).map Sigma.fst) = (fun i => some (out i)) ∧
        Placed (launch d.fams.sig ps (u.map Sigma.fst)) :=
  ResourceAlgebra.execute (projects hit) depth

theorem rounds (hit : compile d x a = some p) (depth : Nat) :
    let ps := emit depth p
    let cut := Live.retire d.fams.sig
    let jobs := fun i : Fin ps.length => code ps i.val
    ∃ len : Fin ps.length → Nat, (∃ w : List (Event len), Linear w) ∧
      ∀ u w v : List (Event len), Linear (u ++ w ++ v) → (w.map Sigma.fst).Nodup →
        let next := ResourceAlgebra.batch cut jobs (play cut jobs u) (w.map Sigma.fst)
        next = play cut jobs (u ++ w) ∧ Placed next ∧
        ∃ heap rights, Research.Ownership.Valid heap rights Research.Ownership.noneHeld ∧
          ∀ k, (memory d.fams.sig depth p ((u ++ w).map Sigma.fst) k).isSome ↔
            ∃ g, rights k = some g :=
  ResourceAlgebra.rounds (projects hit) depth

-- Serial emission is exactly the zero cut, including block numbering.
theorem zero (q : Plan) : emit 0 q = [q.seal.program] := by
  rfl

theorem unified (hit : compile d x a = some p) :
    ∃ r : DerivationIR.IR d x a, emit 0 p = [r.output.program] ∧
      (∀ n, emit n p = r.plan n) ∧
      ∃ h b f, SoundBook d.fams.sig b ∧
        Conserve.Conserved p.seal.program h (shareAt d.fams.sig b.ty) f := by
  obtain ⟨r,all,serial,law⟩ := ResourceAlgebra.serial (projects hit)
  exact ⟨r,(zero p).trans (congrArg List.singleton serial),all,law⟩

#print axioms projection
#print axioms joint_eq
#print axioms partition
#print axioms unified
#print axioms execute
#print axioms rounds
end Composition
