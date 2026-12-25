import research.B55.Refinement

namespace B55
open B54.World
open YutaRun (Code Value)
open YutaRun.Meaning (Runs)
open B53 (Term)

-- A sequence of n asks. Both alternatives continue with the same job.
def chain : Nat → Job
  | 0 => .done
  | n+1 => seqJ once (chain n)

def ctor (b : YutaUsage.Mode) : Term 0 := .lam .once b (.ref K) (hole once)
def shared : Nat → Term 0
  | 0 => source .done
  | n+1 => .app (ctor B53.many) (shared n)

def method : Code := .lam true (.pair (B54.selector 2 1) (B54.fields [.slot 0,.slot 0]))
def compact : Nat → Code
  | 0 => code .done
  | n+1 => .app method (compact n)

def nodes : Code → Nat
  | .slot _ | .absent => 1
  | .lam _ b => nodes b + 1
  | .app x y | .pair x y | .split x y => nodes x + nodes y + 1

theorem expandedSize (n : Nat) : nodes (code (chain n)) + 9 = 16 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : nodes (code (chain (n+1))) = 9 + 2*nodes (code (chain n)) := by
      simp [chain,once,seqJ,code,B54.fields,B54.endFields,nodes]
      rw [show nodes (B54.selector 2 1) = 3 from rfl]
      omega
    rw [eq,Nat.pow_succ]; omega

theorem compactSize (n : Nat) : nodes (compact n) = 7 + 13*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 12 + nodes (compact n) + 1 = _
    omega

theorem requests (n : Nat) (rs : List Bool) (s g : Nat) :
    (spec (chain n) rs s g).log = rs.take n ∧
    ((spec (chain n) rs s g).complete = true ↔ n ≤ rs.length) := by
  induction n generalizing rs s g with
  | zero => simp [chain,spec]
  | succ n ih =>
    cases rs with
    | nil => simp [chain,once,seqJ,spec]
    | cons b rs => cases b <;> simp [chain,once,seqJ,spec,record,ih]

-- The selector captures the previous value in this VM. The two slot reads
-- are legitimate only for reusable pure descriptions. No ticket is in cap.
def result : Nat → Value
  | 0 => val .done
  | n+1 =>
    let t := result n
    .pair (.closure true (.lam true (.slot 0)) [t]) (.pair t (.pair t stop))

theorem liveResult (n : Nat) : YutaRun.Meaning.live (result n) = true := by cases n <;> rfl

theorem evalCompact (n : Nat) : Runs [] (compact n) (result n) := by
  induction n with
  | zero => exact evaluated .done
  | succ n ih =>
    have ref : Runs [result n] (.slot 0) (result n) := .slot rfl (liveResult n)
    exact .app .lam ih (liveResult n) (.pair .lam (.pair ref (.pair ref (.pair .absent .absent))))

theorem readResult (n : Nat) :
    readJob (result (n+1)) = .ok (.ask (result n) (result n)) := by rfl

theorem resultSpec (n : Nat) (rs : List Bool) (s g : Nat) :
    drive (result n) rs s g = .ok (spec (chain n) rs s g) := by
  induction n generalizing rs s g with
  | zero => exact agreement .done rs s g
  | succ n ih =>
    rw [drive,readResult]
    cases rs with
    | nil => rfl
    | cons b rs => cases b <;> simp [bind,Except.bind,ih,chain,once,seqJ,spec,pure,Except.pure]

theorem retained (n : Nat) : Eventually (low (compact n)) (spec (chain n)) := by
  obtain ⟨m,h⟩ := (evalCompact n).eventually
  refine ⟨m,fun k hk rs s g => ?_⟩
  rw [low,h k hk]
  exact resultSpec n rs s g

end B55

namespace B55
open B54.World
open B53 (IR Info infer)
def branch : IR := .lam true (.node K ⟨1,by decide⟩ (fun _ => .var 0))
def ci : Info 0 := ⟨.pi .once B53.many (.ref K) (.ref K),Fin.elim0,branch⟩
def compactIR : Nat → IR
  | 0 => ir .done
  | n+1 => .app branch (compactIR n)
def summary (n : Nat) : Info 0 := ⟨.ref K,Fin.elim0,compactIR n⟩

def child : Info 1 := ⟨.ref K,fun i => if (0 : Fin 1) == i then 1 else 0,.var 0⟩
def j : YutaRun.Direct.Tag K.decl := ⟨1,by decide⟩
def branchInfo : Info 1 :=
  ⟨.ref K,fun i => (List.finRange (YutaRun.Direct.row K.decl j).length).foldl
    (fun d _ => d + child.use i) 0,.node K j (fun _ => .var 0)⟩

theorem bodyOK (b : YutaUsage.Mode) :
    infer table true (env.push b (.ref K)) (hole once) = .ok branchInfo := by
  have hk : B53.valid table K = .ok () := by simp [B53.valid,table,K,B53.natK]; rfl
  have eq : B53.same (n := 1) (.ref K) (.ref K) = .ok () := by simp [B53.same]; rfl
  rw [once,hole,infer,hk,allOK _ _ (fun _ => child)]
  · rfl
  · intro i
    have f : (YutaRun.Direct.row K.decl ⟨1,by decide⟩).get i = .child := by revert i; decide
    rw [f]
    simp only [ite_self,hole,infer]
    exact show (do
      let _ ← B53.same (n := 1) (.ref K) (.ref K)
      pure child) = .ok child from by rw [eq]; rfl

theorem ctorOK : infer table true env (ctor B53.many) = .ok ci := by
  have hk : B53.valid table K = .ok () := by simp [B53.valid,table,K,B53.natK]; rfl
  have red : B53.reduce 40 (B53.Term.ref (n := 0) K) = .ref K := by simp [B53.reduce,B53.sweep]
  have lvl : B53.level (n := 0) (.univ 0) = .ok 0 := by simp [B53.level,B53.reduce,B53.sweep]; rfl
  have hu : B53.bindUse true B53.many (branchInfo.use 0) = .ok () := by
    have fit : YutaUsage.Fits B53.many (branchInfo.use 0) := by decide
    simp [B53.bindUse,fit]; rfl
  rw [ctor,infer,infer,hk,bodyOK]
  simp [bind,Except.bind,pure,Except.pure,red,B53.checkMode,lvl,hu,ci]
  exact ⟨rfl,funext fun i => Fin.elim0 i,rfl⟩

theorem sharedInference (n : Nat) : infer table true env (shared n) = .ok (summary n) := by
  induction n with
  | zero => exact inference .done
  | succ n ih =>
    have red : B53.reduce 40 ci.ty = ci.ty := by simp [ci,B53.reduce,B53.sweep]
    have eq : B53.same (n := 0) (.ref K) (.ref K) = .ok () := by simp [B53.same]; rfl
    rw [shared,infer,ctorOK]
    simp only [bind,Except.bind,pure,Except.pure,red]
    change (do
      let a ← infer table true env (shared n)
      let _ ← B53.same a.ty (.ref K)
      pure (⟨.ref K,fun i => ci.use i + B53.many.weight * a.use i,
          .app branch a.ir⟩ : Info 0)) = _
    rw [ih]
    simp [summary,eq,bind,Except.bind,pure,Except.pure,compactIR]
    funext i
    exact Fin.elim0 i

theorem compactLower (n : Nat) : B54.lower (compactIR n) = some (compact n) := by
  induction n with
  | zero => exact lowered .done
  | succ n ih =>
    rw [compactIR,B54.lower,ih]
    rfl

theorem compileShared (n : Nat) : B54.compile table (shared n) = .ok (compact n) := by
  unfold B54.compile
  rw [show infer table true ⟨Fin.elim0,Fin.elim0⟩ (shared n) = .ok (summary n) from sharedInference n]
  simp [summary,compactLower,pure,Except.pure,bind,Except.bind]

end B55

namespace B55
open B54.World

-- Cost is a separate contract: exact report, no increase in syntax tree size.
def Improves (j : Job) (new old : YutaRun.Code) :=
  Eventually (low new) (spec j) ∧ Eventually (low old) (spec j) ∧ nodes new ≤ nodes old

theorem trans {j : Job} {x y z : YutaRun.Code}
    (a : Improves j x y) (b : Improves j y z) : Improves j x z :=
  ⟨a.1,b.2.1,Nat.le_trans a.2.2 b.2.2⟩

theorem cheaper (n : Nat) : nodes (compact n) ≤ nodes (code (chain n)) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := expandedSize n
    have b := expandedSize (n+1)
    rw [Nat.pow_succ] at b
    rw [compactSize] at ih ⊢
    omega

theorem sharing (n : Nat) :
    B54.compile table (source (chain n)) = .ok (code (chain n)) ∧
    B54.compile table (shared n) = .ok (compact n) ∧
    Improves (chain n) (compact n) (code (chain n)) :=
  ⟨compiled _,compileShared n,retained n,(compiler _).2,cheaper n⟩

-- One logical linear input cannot be stored twice even if the consumer
-- subsequently follows one branch only.
theorem rejectLinear :
    B53.infer table true env (ctor B53.lin) = .error "binder usage" := by
  have hk : B53.valid table K = .ok () := by simp [B53.valid,table,K,B53.natK]; rfl
  have lvl : B53.level (n := 0) (.univ 0) = .ok 0 := by simp [B53.level,B53.reduce,B53.sweep]; rfl
  have hu : B53.bindUse true B53.lin (branchInfo.use 0) = .error "binder usage" := by
    have fit : ¬ YutaUsage.Fits B53.lin (branchInfo.use 0) := by decide
    simp [B53.bindUse,fit]; rfl
  have lin : B53.checkMode (n := 0) B53.lin (.ref K) = .ok () := by rfl
  rw [ctor,B53.infer,B53.infer,hk,bodyOK]
  simp [bind,Except.bind,pure,Except.pure,lin,lvl,hu]
end B55
