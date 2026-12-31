import DerivationIR
import KernelAlgebra

/-! Produce fragments and a depth-indexed schedule in the same source visit.
The Tree and the standalone splitter occur only in the correctness proof. -/
namespace ResourceAlgebra
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop
open YutaUsage (Grant)

-- The same choice of whole code or lanes, independent of instruction format.
structure Scheduled (F J : Type) where
  frag : F
  lanes : Nat → List J

abbrev Piece := Scheduled Frag Program
abbrev Piece.frag (p : Piece) := Scheduled.frag p

-- Use the same argument convention for every lane. Erased fields take
-- zero steps but retain their position in the logical result.
def lane (xs : List Frag) : Program :=
  let (ops,bs) := Frag.args xs [] []
  ⟨ops,bs⟩

def single (f : Frag) : Piece := ⟨f,fun _ => [lane [f]]⟩

-- Both instruction formats keep the same logical positions and split depth.
@[specialize lanes] def scatter {P J : Type} (lanes : P → Nat → List J) (empty : J)
    (depth : Nat) : List Grant → List P → List J
  | [],_ => []
  | m::ms,xs =>
    if m.live then match xs with
      | [] => []
      | x::rest => lanes x depth ++ scatter lanes empty depth ms rest
    else empty :: scatter lanes empty depth ms xs

@[inline] def divide {P J : Type} (whole : Unit → J)
    (parts : Nat → List Grant → List P → List J) (ms : List Grant) (xs : List P) :
    Nat → List J
  | 0 => [whole ()]
  | n+1 => if ms.isEmpty then [whole ()] else parts n ms xs

def children := scatter Scheduled.lanes (P := Piece) (lane [])

def build (f : Frag) (ms : List Grant) (xs : List Piece) : Piece :=
  ⟨f,divide (fun _ => lane [f]) children ms xs⟩

def backend : Fused.Algebra where
  Term := Piece
  Args := List Piece
  Arms := List Frag.Arm
  Result := Piece
  var i := single (.var i)
  imm := single .imm
  fn _ b _ t := single (.fn b t.frag)
  call f xs := single (.call f.frag (xs.map Piece.frag))
  pair b c xs := build (.make (.pack b c) (xs.map Piece.frag)) [b,c] xs
  node k i ms xs := build (.make (.intro k i ms) (xs.map Piece.frag)) ms xs
  split b c x t := single (.split b c x.frag t.frag)
  dispatch k x bs := single (.dispatch k x.frag bs)
  nil := []
  cons := List.cons
  empty := []
  branch ms bits x xs := ⟨ms,bits,x.frag⟩ :: xs
  finish := id

def source := Fused.runtime backend

def compile (d : Surface.Kernel) (x a : Expr) : Option Piece :=
  Fused.compileRuntime backend d x a

def Piece.run (p : Piece) (sig : Param.Sig) := evaluateWith (Live.retire sig) p.frag.program
def Piece.inputs (p : Piece) (r : Rho) := selectEnv p.frag.uses r
def Piece.remaining (p : Piece) (r : Rho) := burn p.frag.uses r

-- Erasure and standalone scheduling serve as independent specifications.
namespace Spec
noncomputable def image (t : Tree) : Piece := ⟨t.lower,fun n => DerivationIR.splitAt n t⟩
noncomputable def images : Trees → List Piece
  | .nil => []
  | .cons x xs => image x :: images xs

theorem fragments (ts : Trees) : (images ts).map Piece.frag = ts.lower := by
  induction ts using Trees.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True) with
  | cons x xs _ ih => simp [images,image,Trees.lower,ih]
  | _ => first | trivial | rfl

theorem groups (n : Nat) (ms : List Grant) (ts : Trees) :
    children n ms (images ts) = DerivationIR.scatter (DerivationIR.splitAt n) ms ts := by
  unfold children
  induction ms generalizing ts with
  | nil => rfl
  | cons m ms ih =>
    cases h : m.live
    · simp only [scatter,DerivationIR.scatter,h,Bool.false_eq_true,↓reduceIte,ih]; rfl
    · cases ts <;> simp only [images,scatter,DerivationIR.scatter,h,↓reduceIte,ih] <;> rfl

theorem correct (t : Tree) : backend.eval t = image t := by
  induction t using Tree.rec
    (motive_2 := fun xs => backend.args xs = images xs)
    (motive_3 := fun arms => backend.arms arms = arms.lower) <;>
    intros <;> simp only [Fused.Algebra.eval,Fused.Algebra.args,Fused.Algebra.arms, *]
  all_goals first | rfl | skip
  all_goals
    simp only [backend,fragments,image,Tree.lower,single,build]
    congr 1
    funext n
    cases n <;> simp [divide,DerivationIR.splitAt,groups] <;> rfl

end Spec

open Arena.Flow
variable {d : Surface.Kernel} {x a : Expr} {p : Piece}

theorem reads (z : Tree) : (backend.eval z : Piece).frag.uses = z.reads := by
  rw [Spec.correct]
  exact z.use

theorem dependencies {sig g t tr u} (c : Fused.Code backend sig g t)
    (paid : Paid (Param.flat sig) g t tr u) :
    Mask u (c.gen id : Piece).frag.uses :=
  c.mask (fun z : Piece => z.frag.uses) reads paid

theorem transfer {sig g t tr u b σ r} {f : Nat → List Nat}
    (c : Fused.Code backend sig g t) (paid : Paid (Param.flat sig) g t tr u)
    (st : Stock sig b g σ r u tr.reads)
    (empty : ∀ i, shareAt sig b.ty i → f i = []) :
    let z : Piece := c.gen id
    Conserve.rights f (z.inputs r) = Conserve.due f u r ∧
    (Conserve.due f u r ++ Conserve.rights f (z.remaining r)).Perm (Conserve.rights f r) := by
  rw [← c.atId paid.tree]
  simp only [Piece.inputs,Piece.remaining,reads]
  exact Conserve.ofStock paid.tracks st empty

theorem agrees (r : DerivationIR.IR d x a) : compile d x a = some (Spec.image r.tree) := by
  obtain ⟨whole,ok,_⟩ := r.valid
  obtain ⟨_,_,paid⟩ := r.paid
  obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp ((Fused.source_ok source d x a).mpr ⟨whole,ok⟩)
  have eq : backend.finish (backend.eval r.tree) = Fused.SourceResult.emit (alg := backend) o :=
    Fused.emit_ok (alg := backend) o.term (by rw [wholeCtx whole]; exact paid.tree)
  rw [Spec.correct] at eq
  unfold compile Fused.compileRuntime
  unfold source at h
  rw [h]
  exact congrArg some eq.symm

theorem witness (hit : compile d x a = some p) :
    ∃ r : DerivationIR.IR d x a, p = Spec.image r.tree := by
  obtain ⟨o,h,_⟩ := Option.map_eq_some_iff.mp hit
  have ok := (Fused.source_ok source d x a).mp (Option.isSome_iff_exists.mpr ⟨o,h⟩)
  have spec := Fused.specFor Fused.Algebra.structured d x a
  cases e : Fused.compileFor Fused.Algebra.structured d x a <;> rw [e] at spec
  · exact (spec ok).elim
  · rename_i z
    let r : DerivationIR.IR d x a := ⟨z,e⟩
    exact ⟨r,Option.some.inj (hit.symm.trans (agrees r))⟩

-- The joint output has exactly the standalone resources.
def joint := Fused.compileFor backend

theorem joint_eq {o} (h : joint d x a = some o) : compile d x a = some o.payload := by
  change Fused.compileFor backend d x a = some o at h
  change Fused.compileRuntime backend d x a = _
  rw [← Fused.runtime_projection,h]; rfl

theorem serial (hit : compile d x a = some p) :
    ∃ r : DerivationIR.IR d x a, (∀ n, p.lanes n = r.plan n) ∧
      p.frag.program = r.output.program ∧
      ∃ h b f, SoundBook d.fams.sig b ∧
        Conserve.Conserved p.frag.program h (shareAt d.fams.sig b.ty) f := by
  obtain ⟨r,rfl⟩ := witness hit
  obtain ⟨_,_,_,h,_,b,f,_,_,_,book,_,law⟩ := Fused.conserved r.accepted
  refine ⟨r,fun _ => rfl,DerivationIR.serial r,h,b,f,book,?_⟩
  change Conserve.Conserved r.tree.lower.program _ _ _
  rw [DerivationIR.serial r]
  exact law

open Weave DerivationIR

theorem execute (hit : compile d x a = some p) (depth : Nat) :
    let ps := p.lanes depth
    ∃ len : Fin ps.length → Nat, ∃ out : Fin ps.length → Weave.State,
      (∃ w : List (Event len), Linear w) ∧
      ∀ u v : List (Event len), Linear (u ++ v) →
        launch d.fams.sig ps ((u ++ v).map Sigma.fst) = (fun i => some (out i)) ∧
        Placed (launch d.fams.sig ps (u.map Sigma.fst)) := by
  obtain ⟨r,rfl⟩ := witness hit
  exact DerivationIR.execute r depth

variable {n : Nat} (cut : Cut) (jobs : Fin n → Program)
  (pool : Fin n → Option Weave.State)

-- Simultaneous update from a single snapshot. No order between lanes.
def batch (ids : List (Fin n)) := fun i =>
  if i ∈ ids then (pool i).bind (tick cut (jobs i).blocks) else pool i

theorem batch_eq (ids : List (Fin n)) (uniq : ids.Nodup) :
    ids.foldl (turn cut jobs) pool = batch cut jobs pool ids := by
  induction ids generalizing pool with
  | nil => funext i; simp [batch]
  | cons i ids ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp uniq
    rw [List.foldl_cons,ih _ rest]
    funext j
    by_cases e : i = j
    · subst j; simp [batch,no,turn,setLane]
    · simp [batch,turn,setLane,e,Ne.symm e]

theorem frame_other (i j : Fin n) (ne : i ≠ j) (k : Nat) :
    DerivationIR.read (turn cut jobs pool i) (address j k) =
      DerivationIR.read pool (address j k) := by
  simp [DerivationIR.read,(decode j k).1,(decode j k).2,j.isLt,turn,setLane,ne]


-- Physical view after any requested prefix, indexed by the emitted width.
def Piece.memory (z : Piece) (sig : Param.Sig) (depth : Nat)
    (ids : List (Fin (z.lanes depth).length)) :=
  DerivationIR.read (launch sig (z.lanes depth) ids)

-- A schedule prefix followed by one parallel round inherits the same
-- generation-indexed ownership invariant as a serialized execution.
theorem rounds (hit : compile d x a = some p) (depth : Nat) :
    let ps := p.lanes depth
    let cut := Live.retire d.fams.sig
    let jobs := fun i : Fin ps.length => code ps i.val
    ∃ len : Fin ps.length → Nat, (∃ w : List (Event len), Linear w) ∧
      ∀ u w v : List (Event len), Linear (u ++ w ++ v) → (w.map Sigma.fst).Nodup →
        let next := batch cut jobs (play cut jobs u) (w.map Sigma.fst)
        next = play cut jobs (u ++ w) ∧ Placed next ∧
        ∃ heap rights, Research.Ownership.Valid heap rights Research.Ownership.noneHeld ∧
          ∀ k, (p.memory d.fams.sig depth ((u ++ w).map Sigma.fst) k).isSome ↔
            ∃ g, rights k = some g := by
  obtain ⟨len,_,possible,ok⟩ := execute hit depth
  refine ⟨len,possible,?_⟩
  intro u w v lin uniq
  have safe := (ok (u ++ w) v lin).2
  obtain ⟨heap,rights,valid,present,_⟩ := ledger safe
  refine ⟨?_,?_,heap,rights,valid,present⟩
  all_goals dsimp only [play,drive]
  · rw [List.map_append,List.foldl_append,batch_eq _ _ _ _ uniq]
  unfold launch drive at safe
  rw [List.map_append,List.foldl_append,batch_eq _ _ _ _ uniq] at safe
  exact safe

#print axioms dependencies
#print axioms transfer
#print axioms joint_eq
#print axioms serial
#print axioms execute
#print axioms rounds
#print axioms frame_other
end ResourceAlgebra
