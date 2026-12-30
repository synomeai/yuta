import Fused
import Conserve

/-! Use the same retirement policy as Conserve, on the output of one
fused check. The reference compiler appears only in proofs. -/
namespace Fused
open UK2 UK3 Yuta.Memory Yuta.Memory.Model Arena Arena.Pop

-- Preserving reads is stable under extending the output. There is no
-- condition on the additional interpretation, even if it discards variables.
theorem Algebra.product_reads (A B : Algebra) (read : A.Term → ReadsAt)
    (preserve : ∀ z, read (A.eval z) = z.reads) (z : Tree) :
    read ((A.product B).eval z).1 = z.reads := by
  rw [Algebra.product_eval]
  exact preserve z

theorem Algebra.machine_reads (z : Tree) :
    (Algebra.machine.eval z : Frag).uses = z.reads := by
  rw [Algebra.lower,Tree.use]

namespace Code
open Arena.Conserve
variable {alg : Algebra} {s : Param.Sig} {g h : Ctx} {t : Expr} {u : Uses}
  {b : Book} {σ : UK3.Sub} {r : Rho} {f : Nat → List Nat} {ρ : Renaming}

-- This condition concerns reads only. Scheduling, extra results and finish
-- are unrestricted. The usage and the stock refer to the target context.
theorem tracks (c : Code alg s g t) (read : alg.Term → ReadsAt)
    (preserve : ∀ z, read (alg.eval z) = z.reads)
    (maps : Param.Maps s (sub ρ) g h) (closed : (Param.flat s).slots = [])
    (sp : Param.Spends (Param.flat s) h (UK3.run (sub ρ) t) u) :
    Mask u (read (c.gen ρ)) := by
  obtain ⟨z,paid⟩ := erasePaid closed sp
  rw [← c.correct maps paid.tree,preserve]
  exact paid.tracks

theorem conserve (c : Code alg s g t) (read : alg.Term → ReadsAt)
    (preserve : ∀ z, read (alg.eval z) = z.reads)
    (maps : Param.Maps s (sub ρ) g h) (closed : (Param.flat s).slots = [])
    (sp : Param.Spends (Param.flat s) h (UK3.run (sub ρ) t) u)
    (st : Stock s b h σ r u (read (c.gen ρ)))
    (empty : ∀ i, shareAt s b.ty i → f i = []) :
    burn (read (c.gen ρ)) r = residual u r ∧
    rights f (selectEnv (read (c.gen ρ)) r) = due f u r ∧
    (due f u r ++ rights f (burn (read (c.gen ρ)) r)).Perm (rights f r) :=
  let ok := c.tracks read preserve maps closed sp
  ⟨burn_eq ok st,ofStock ok st empty⟩

-- If Paid is already available, neither closedness nor another erasure
-- witness is needed. In particular this works in an open caller context.
theorem mask (c : Code alg s g t) (read : alg.Term → ReadsAt)
    (preserve : ∀ z, read (alg.eval z) = z.reads)
    {z} (paid : Paid (Param.flat s) g t z u) : Mask u (read (c.gen id)) := by
  rw [← c.atId paid.tree,preserve]
  exact paid.tracks
end Code

#print axioms Code.conserve

def evaluate (d : Surface.Kernel) (result : Option Output) (fuel : Nat) :
    Option (Store × Value) :=
  (result.map Output.program).bind fun p => evaluateWith (Live.retire d.fams.sig) p fuel

def execute (d : Surface.Kernel) (x a : Expr) (fuel : Nat) :=
  evaluate d (compile d x a) fuel

theorem agreement (d : Surface.Kernel) (x a : Expr) (n : Nat) :
    execute d x a n = Conserve.execute d x a n := by
  unfold execute evaluate
  rw [compile_eq]; rfl

theorem cached_agreement {d : Surface.Kernel} (cache : Cache d) (x a : Expr) (n : Nat) :
    evaluate d (compileWith d cache x a) n = Conserve.execute d x a n := by
  unfold evaluate
  rw [cached_eq]; rfl

-- Construct the ownership premise directly from the same checked output.
theorem preparedProgram {d x a o} (hit : compile d x a = some o) :
    ∃ u z, Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Paid (Param.flat d.fams.sig) [] (Generate.Entry d x) z u ∧
      z.lower.program = o.program ∧ Arena.Prepared d x a z := by
  obtain ⟨whole,ok,_⟩ := certified hit
  obtain ⟨u,z,sp,p,eq⟩ := paidProgram hit
  exact ⟨u,z,sp,p,eq,whole,ok,_,u,.refl,p⟩

-- The source usage indexes names. The existential bill below indexes
-- the expanded term. Conserve accounts for rights on the latter.
theorem conserved {d x a o} (hit : compile d x a = some o) :
    Valid d x a o ∧ ∃ u tree h v b f,
      Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Paid (Param.flat d.fams.sig) [] (Generate.Entry d x) tree u ∧
      tree.lower.program = o.program ∧ SoundBook d.fams.sig b ∧
      Path (shareAt d.fams.sig b.ty) o.program.blocks (start o.program) ⟨h,[⟨linear,v⟩],[]⟩ ∧
      Conserve.Conserved o.program h (shareAt d.fams.sig b.ty) f :=
  by
    obtain ⟨u,z,sp,p,eq,entry⟩ := preparedProgram hit
    obtain ⟨h,v,_,b,f,book,_,_,run,law⟩ := Conserve.checked entry
    exact ⟨(certified hit).2.2,u,z,h,v,b,f,sp,p,eq,book,eq ▸ run,eq ▸ law⟩

theorem success {d x a n s v} (hit : execute d x a n = some (s,v)) :
    Conserve.Scoped s v ∧ ∃ o w nf, compile d x a = some o ∧
      Live.ResultOf d.fams.sig o.program s v w ∧
      Star (Generate.Entry d x) w ∧ Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d x) = .ok nf) := by
  unfold execute evaluate at hit
  obtain ⟨p,gen,run⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨o,h,rfl⟩ := Option.map_eq_some_iff.mp gen
  obtain ⟨_,_,_,_,eq,entry⟩ := preparedProgram h
  rw [← eq] at run
  obtain ⟨sc,w,nf,rep⟩ := Conserve.successFrom entry run
  exact ⟨sc,o,w,nf,h,by rw [← eq]; exact rep⟩

theorem terminates (d : Surface.Kernel) (x a : Expr) :
    (∃ s v n, ∀ m ≥ n, execute d x a m = some (s,v)) ↔
      OneContext.Whole d.module.items ∧ d.accepts x a = true := by
  rw [← acceptedFor .machine]
  unfold execute evaluate compile
  cases hit : compileFor .machine d x a with
  | none => simp; exact fun _ _ n => ⟨n,Nat.le_refl n⟩
  | some o =>
    obtain ⟨_,_,_,_,eq,entry⟩ := preparedProgram hit
    obtain ⟨s,v,_,_,⟨n,done⟩,_⟩ := Live.checked entry
    exact ⟨fun _ => rfl,fun _ => ⟨s,v,n,by simpa [eq] using done⟩⟩

#print axioms agreement
#print axioms cached_agreement
#print axioms conserved
#print axioms success
#print axioms terminates
end Fused
