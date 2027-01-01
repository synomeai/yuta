import Yuta.Kernel_EvaluationUnification
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.EvaluationModel.Handoff
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory

abbrev Inspect := Bool → Expr → E Info

-- Fixed inspector and ambient resource frame throughout the handoff.
structure State where
  seen : List Expr
  remaining : Ctx
  spent : Uses

def start (fields : Ctx) : State := ⟨[],fields,zero⟩

def step (i : Inspect) (s : State) (xs : List Expr) : E State := do
  let u ← checkArgsFrom i true s.seen (s.remaining.take xs.length) xs
  return ⟨xs.reverse ++ s.seen,s.remaining.drop xs.length,plus s.spent u⟩

def run (i : Inspect) (s : State) : List (List Expr) → E State
  | [] => .ok s
  | xs :: more => do run i (← step i s xs) more

def completes (i : Inspect) (g : Ctx) (s : State) (ys : List Expr) :=
  ∃ v, checkArgsFrom i true s.seen s.remaining ys = .ok v ∧
    InBudget g (plus s.spent v)

theorem arity {i : Inspect} {seen xs : List Expr} {bs : Ctx} {u : Uses}
    (ok : checkArgsFrom i true seen bs xs = .ok u) : bs.length = xs.length := by
  induction bs generalizing seen xs u with
  | nil => cases xs <;> first | rfl | contradiction
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [checkArgsFrom,bindOK,pureOK] at ok
      obtain ⟨_,_,_,_,_,h,_⟩ := ok
      exact congrArg Nat.succ (ih h)

theorem stepExact {i : Inspect} {s t : State} {xs : List Expr}
    (h : step i s xs = .ok t) (g : Ctx) (ys : List Expr) :
    completes i g s (xs ++ ys) ↔ completes i g t ys := by
  simp only [step,bindOK,pureOK] at h
  obtain ⟨u,hu,rfl⟩ := h
  unfold completes
  dsimp only
  conv => lhs; arg 1; ext; lhs; lhs; arg 4; rw [← List.take_append_drop xs.length s.remaining]
  constructor
  · rintro ⟨w,hw,budget⟩
    obtain ⟨a,v,ha,hv,rfl⟩ := (Unification.cutArgs _ _ _ _ _ _ _ (arity hu) _).mp hw
    rw [hu] at ha
    cases ha
    exact ⟨v,hv,by rw [plusAssoc]; exact budget⟩
  · rintro ⟨v,hv,budget⟩
    exact ⟨plus u v,(Unification.cutArgs _ _ _ _ _ _ _ (arity hu) _).mpr
      ⟨u,v,hu,hv,rfl⟩,by rw [← plusAssoc]; exact budget⟩

theorem runExact {i : Inspect} {s t : State} {chunks : List (List Expr)}
    (h : run i s chunks = .ok t) (g : Ctx) (ys : List Expr) :
    completes i g s (chunks.flatten ++ ys) ↔ completes i g t ys := by
  induction chunks generalizing s with
  | nil => cases h; rfl
  | cons xs more ih =>
    simp only [run,bindOK] at h
    obtain ⟨mid,a,b⟩ := h
    rw [List.flatten_cons,List.append_assoc]
    exact (stepExact a g _).trans (ih b)

theorem full {i : Inspect} {fields : Ctx} {t : State} {chunks : List (List Expr)}
    (h : run i (start fields) chunks = .ok t) (g : Ctx) (ys : List Expr) :
    (∃ u, checkArgs i true fields (chunks.flatten ++ ys) = .ok u ∧ InBudget g u) ↔
      completes i g t ys := by
  simpa only [completes,start,zeroPlus,checkArgs] using runExact h g ys

theorem progress {i : Inspect} {s : State} {g : Ctx} {xs ys : List Expr}
    (h : completes i g s (xs ++ ys)) : ∃ t, step i s xs = .ok t := by
  obtain ⟨w,hw,_⟩ := h
  have len := arity hw
  rw [List.length_append] at len
  have split : (s.remaining.take xs.length).length = xs.length := by
    rw [List.length_take,len]; omega
  rw [← List.take_append_drop xs.length s.remaining] at hw
  obtain ⟨u,_,hu,_,_⟩ := (Unification.cutArgs _ _ _ _ _ _ _ split _).mp hw
  simp only [step,bindOK,pureOK]
  exact ⟨_,u,hu,rfl⟩

-- Includes failures at any intermediate stage.
theorem stagedIff (i : Inspect) (g : Ctx) (s : State) (chunks : List (List Expr))
    (ys : List Expr) :
    completes i g s (chunks.flatten ++ ys) ↔
      ∃ t, run i s chunks = .ok t ∧ completes i g t ys := by
  constructor
  · induction chunks generalizing s with
    | nil => exact fun h => ⟨s,rfl,h⟩
    | cons xs more ih =>
      rw [List.flatten_cons,List.append_assoc]
      intro h
      obtain ⟨mid,a⟩ := progress h
      obtain ⟨t,b,c⟩ := ih mid ((stepExact a g _).mp h)
      exact ⟨t,by rw [run,bindOK]; exact ⟨mid,a,b⟩,c⟩
  · rintro ⟨t,h,ok⟩
    exact (runExact h g ys).mpr ok

#print axioms stagedIff
#print axioms full

def settle (i : Inspect) (g : Ctx) (s : State) (ys : List Expr) :=
  Yuta.ProjectChecking.finish g false (do return plus s.spent (← checkArgsFrom i true s.seen s.remaining ys))

-- A spent upper bound can already refute every possible continuation.
def underCap (g : Ctx) (u : Uses) :=
  ∀ j : Fin g.length, ∀ c, YutaUsage.rank ((u j.val).get c) ≤
    YutaUsage.rank ((g.get j).mode.weight.get c)

theorem deadEnd {g : Ctx} {s : State} (over : ¬ underCap g s.spent)
    (i : Inspect) (ys : List Expr) : ¬ completes i g s ys := by
  rintro ⟨v,_,ok⟩
  apply over
  intro j c
  refine Nat.le_trans ?_ (ok j c).2
  have le : ∀ a b : YutaUsage.Q, YutaUsage.rank a ≤ YutaUsage.rank (a+b) := by
    intro a b; cases a <;> cases b <;> decide
  exact le _ _

theorem settleExact (i : Inspect) (g : Ctx) (s : State) (ys : List Expr) :
    (settle i g s ys).isOk = true ↔ completes i g s ys := by
  unfold settle completes
  cases h : checkArgsFrom i true s.seen s.remaining ys with
  | error msg => simp [Yuta.ProjectChecking.finish,Bind.bind,Except.bind,Except.isOk,Except.toBool]
  | ok v =>
    simp [Yuta.ProjectChecking.finish,Bind.bind,Except.bind,pure,Except.pure]
    split
    · rename_i hfit
      exact ⟨fun _ => hfit,fun _ => rfl⟩
    · rename_i hfit
      exact ⟨by intro hbad; contradiction,fun hbad => (hfit hbad).elim⟩

def resumeCheck (i : Inspect) (g : Ctx) (s : State) (chunks : List (List Expr))
    (ys : List Expr) := do
  let t ← run i s chunks
  settle i g t ys

theorem executable (i : Inspect) (g : Ctx) (fields : Ctx) (chunks : List (List Expr))
    (ys : List Expr) :
    (resumeCheck i g (start fields) chunks ys).isOk =
      (Yuta.ProjectChecking.finish g false (checkArgs i true fields (chunks.flatten ++ ys))).isOk := by
  have eq := stagedIff i g (start fields) chunks ys
  rw [← settleExact] at eq
  have base : settle i g (start fields) (chunks.flatten ++ ys) =
      Yuta.ProjectChecking.finish g false (checkArgs i true fields (chunks.flatten ++ ys)) := by
    unfold settle start checkArgs
    dsimp only
    cases checkArgsFrom i true [] fields (chunks.flatten ++ ys) <;>
      simp [Bind.bind,Except.bind,pure,Except.pure]
  rw [← base]
  apply Bool.eq_iff_iff.mpr
  rw [eq]
  unfold resumeCheck
  cases run i (start fields) chunks <;>
    simp [Bind.bind,Except.bind,Except.isOk,Except.toBool]
  exact settleExact _ _ _ _

#print axioms executable
#print axioms deadEnd
#print axioms settleExact

def trial : E Unit := do
  let bit := fam "B" []
  let d ← equality (← declareData {} "B" ⟨[],List.replicate 2 ⟨[],[]⟩⟩) "EqB" bit
  let b : Binder := ⟨lin,bit⟩
  let g := [b,b]
  let i := fun live => infer d 511 live g
  let x := var 0
  let y := var 1
  let law := Binder.index (fam "EqB" [var 1,var 1])
  let fields := [b,b,law]
  let frame := resources d g
  let s ← step i (start fields) [x]
  let p := reflAt "EqB" x
  discard <| settle i frame s [y,p]
  reject "forgot earlier usage" "binder usage" (settle i frame {s with spent := zero} [y,p])
  let extra ← step i (start [b,b,b]) [x]
  reject "reuse across handoff" "binder usage" (settle i frame extra [x,y])
  discard <| settle i frame {extra with spent := zero} [x,y]
  -- Identical demand after both permutations, different required proof.
  let xy ← run i (start fields) [[x],[y]]
  let yx ← run i (start fields) [[y],[x]]
  discard <| settle i frame xy [p]
  reject "wrong substitution" "type mismatch" (settle i frame yx [p])
  discard <| settle i frame yx [reflAt "EqB" y]
  let over ← step i (start [b,b,b]) [x,x]
  reject "already over limit" "binder usage" (settle i frame over [y])
  -- With only one remaining slot and two unused bits, a constant prefix is locally valid.
  let zeroBit := intro "B" 0 []
  let partialState ← step i (start [b,b]) [zeroBit]
  for last in [x,y,zeroBit] do
    reject "no completion in pool" "binder usage" (settle i frame partialState [last])
  for a in [x,y] do
    for c in [x,y] do
      for w in [x,y] do
        let e := reflAt "EqB" w
        let args := [a,c,e]
        let expected := a != c && a == w
        let direct := Yuta.ProjectChecking.finish frame false (checkArgs i true fields args)
        unless direct.isOk == expected do throw "unexpected direct decision"
        for chunks in [[],[[a]],[[a,c]],[[a],[c]],[[a],[c],[e]],[args],[[],[a,c],[],[e]]] do
          let result := resumeCheck i frame (start fields) chunks (args.drop chunks.flatten.length)
          unless result.isOk == expected do throw "unexpected staged decision"

#eval show IO Unit from do
  IO.ofExcept trial
  IO.println "UK-H2: 8 assignments × 7 handoffs and resource/substitution controls passed"

end Yuta.EvaluationModel.Handoff
