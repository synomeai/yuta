import research.ProgramMachine
import research.MachineObservation
import research.EnvironmentNormalization

namespace Yuta.ProgramEvaluation.Meaning
open Yuta.Term Yuta.Observation Yuta.Metatheory

-- A source evaluator for first-order terms. The selected source arm is
-- opened at runtime. It receives the row's retained fields in declaration
-- order. The route table, instructions and generated arms are not inputs.
def supply (key : String) (recur : View → E View) :
    List (Field × Bool) → List View → Frame → E Frame
  | [],[],g => .ok g
  | [],_::_,_ => throw "field arity"
  | (f,r)::fs,vs,g => do
    if !(f.binding key).mode.live then
      supply key recur fs vs (if r then none::none::g else none::g)
    else
      let v::tail := vs | throw "field arity"
      if r then
        let w ← recur v
        supply key recur fs tail (some w::(if (keep (f.binding key).mode).live then some v else none)::g)
      else supply key recur fs tail (some v::g)

def routes (k : String) (fs : List (Field × Bool)) :=
  fs.map (fun (f,r) => route k f r)

theorem fieldsAgree (key : String) (recur : View → E View)
    (fs : List (Field × Bool)) (vs : List View) (g : Frame) :
    pushFields recur (routes key fs) vs g = supply key recur fs vs g := by
  induction fs generalizing vs g with
  | nil => cases vs <;> rfl
  | cons f fs ih =>
    obtain ⟨x,b⟩ := f
    cases b <;> cases h : (x.binding key).mode.live <;>
      cases l : (keep (x.binding key).mode).live <;> cases vs <;>
      simp [supply,routes,route,h,l,pushFields] <;>
      simp [← ih,routes,route]

abbrev Choices := List (Row × List Bool × Expr)

mutual
def interpret (d : Env) : Nat → Frame → Expr → E View
  | 0,_,_ => throw "execution budget exhausted"
  | _+1,g,.var i => do
    let some (some x) := g[i]? | throw "dead or missing slot"
    return x
  | n+1,g,.intro k j xs => Yuta.Metatheory.Observation.node d (interpret d n g) k j xs
  | n+1,g,.app (.lam _ b _ t) x => do
    if b.live then
      let v ← interpret d n g x
      interpret d n (some v::g) t
    else interpret d n (none::g) t
  | n+1,g,.elim k bits m bs x => do
    let f ← family d k
    inspectTree d n g k m (f.rows.zip (bits.zip bs)) (← interpret d n g x)
  | _,_,_ => throw "outside first-order fragment"

def inspectTree (d : Env) : Nat → Frame → String → Expr → Choices → View → E View
  | 0,_,_,_,_,_ => throw "execution budget exhausted"
  | n+1,g,k,m,choices,.node name j vs => do
    unless k == name do throw "wrong family"
    let some (row,rs,b) := choices[j]? | throw "unknown tag"
    let scope ← branchScope k row rs m
    let body ← peel scope.ctx.reverse b
    let env ← supply k (inspectTree d n g k m choices) (row.fields.zip rs) vs g
    interpret d n env body
  | _+1,_,_,_,_,.pair _ => throw "expected constructor"
end

abbrev Arm := List Route × Code

def generateArm (d : Env) (n : Nat) (g : List Bool) (k : String) (m : Expr)
    (a : Row × List Bool × Expr) : E Arm := do
  let (row,r,b) := a
  let s ← branchScope k row r m
  let body ← peel s.ctx.reverse b
  let code ← gen d n (s.ctx.map (fun a => a.mode.live) ++ g) body
  return (routes k (row.fields.zip r),code)

private theorem index {α β : Type} {xs : List α} {ys : List β} {f : α → E β}
    (h : xs.mapM f = .ok ys) (j : Nat) :
    (xs[j]? = none ∧ ys[j]? = none) ∨
      ∃ x y, xs[j]? = some x ∧ ys[j]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys j with
  | nil => cases h; exact .inl ⟨by simp,by simp⟩
  | cons a as ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨b,v,bs,w,rfl⟩ := h
    cases j with
    | zero => exact .inr ⟨_,_,rfl,rfl,v⟩
    | succ i => exact ih w i

def Sim (d : Env) (n : Nat) :=
  ∀ {g t c}, gen d n g t = .ok c → ∀ i env, eval i env c = interpret d i env t

theorem dispatchAgree {d n g k m choices arms} (ih : Sim d n)
    (ok : List.mapM (generateArm d n g k m) choices = .ok arms)
    (i : Nat) (env : Frame) :
    dispatch i env k (arms.map Prod.fst) (arms.map Prod.snd) =
      inspectTree d i env k m choices := by
  induction i with
  | zero => funext v; rfl
  | succ i rec =>
    funext v
    cases v with
    | pair => rfl
    | node name j vs =>
      rw [dispatch.eq_def,inspectTree.eq_def]
      rcases index ok j with ⟨a,b⟩ | ⟨⟨row,r,t⟩,arm,a,b,h⟩
      · simp only [List.getElem?_map,a,b,Option.map_none]
      · simp only [generateArm,bindOK,pureOK] at h
        obtain ⟨s,h,body,v,c,w,rfl⟩ := h
        simp only [List.getElem?_map,a,b,Option.map_some,h,v,Bind.bind,Except.bind]
        rw [rec,fieldsAgree]
        simp only [ih w]

private theorem generatedFields {d n g xs ys} (ih : Sim d n)
    (ok : List.mapM (gen d n g) xs = .ok ys) (i : Nat) (env : Frame) :
    ys.mapM (eval i env) = xs.mapM (interpret d i env) := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at ok
    obtain ⟨y,h,ys,l,rfl⟩ := ok
    rw [List.mapM_cons,List.mapM_cons,ih h,rec l]

-- All source forms accepted by gen. No termination, typing, success of
-- execution, or relation between generation and execution fuel is assumed.
theorem simulate (d : Env) (n : Nat) : Sim d n := by
  induction n with
  | zero => intro g t c h; contradiction
  | succ n ih =>
    intro g t c h i env
    cases i with
    | zero => rfl
    | succ i =>
      cases t <;> try contradiction
      case var j =>
        rw [gen] at h
        split at h
        · cases h; rfl
        · contradiction
      case intro k j xs =>
        rw [gen] at h
        simp only [bindOK] at h
        obtain ⟨f,found,h⟩ := h
        split at h
        · rename_i row there
          split at h
          · rename_i arity
            simp only [bindOK,pureOK] at h
            obtain ⟨ys,m,rfl⟩ := h
            rw [eval.eq_def,interpret.eq_def]
            simp only [Observation.node,found,there,arity,ite_true,Bind.bind,Except.bind,generatedFields ih m]
          · contradiction
        · contradiction
      case app a x =>
        cases a <;> try contradiction
        case lam _ b _ t =>
          rw [gen] at h
          split at h
          · rename_i yes
            simp only [bindOK,pureOK] at h
            obtain ⟨_,v,_,w,rfl⟩ := h
            rw [eval.eq_def,interpret.eq_def]
            simp only [yes,ite_true,ih v,ih w]
          · rename_i no
            simp only [bindOK,pureOK] at h
            obtain ⟨_,w,rfl⟩ := h
            rw [eval.eq_def,interpret.eq_def]
            simp only [no,Bool.false_eq_true,ite_false,ih w]
      case elim k bits m bs x =>
        rw [gen] at h
        simp only [bindOK] at h
        obtain ⟨f,found,h⟩ := h
        split at h
        · simp only [bindOK,pureOK] at h
          obtain ⟨cs,arms,_,scrut,rfl⟩ := h
          have sim := dispatchAgree (g := g) (k := k) (m := m)
            (choices := f.rows.zip (bits.zip bs)) (arms := cs) ih arms i env
          rw [eval.eq_def,interpret.eq_def]
          simp only [found,Bind.bind,Except.bind,ih scrut,sim]
        · contradiction

theorem compileSound {d n k b a fn c} (h : compile d n (.lam k b a fn) = .ok c)
    (i : Nat) (v : View) : run c i v = interpret d i [some v] fn := by
  simp only [compile] at h
  split at h
  · exact simulate d n (g := [true]) h i _
  · contradiction

#print axioms fieldsAgree
#print axioms dispatchAgree
#print axioms simulate
#print axioms compileSound
end Yuta.ProgramEvaluation.Meaning
