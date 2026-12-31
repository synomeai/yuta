import research.ValueProjection
import research.NormalizationReplay

namespace Yuta.ProgramEvaluation
open Yuta.Term Yuta.Observation

-- A route describes one source field, not one runtime slot. A recursive
-- argument binds the recursive answer, and its original too if it may be
-- used many times.
inductive Route where
  | kept | erased | recurse | both | erasedChild
  deriving Repr, BEq, DecidableEq

inductive Code where
  | slot (i : Nat)
  | node (key : String) (tag : Nat) (args : List Code)
  | bind (x body : Code)
  | skip (body : Code)
  | elim (key : String) (routes : List (List Route)) (arms : List Code) (x : Code)
  deriving Repr, BEq

abbrev Frame := List (Option View)

def pushFields (recur : View → E View) : List Route → List View → Frame → E Frame
  | [],[],g => .ok g
  | .kept::rs,x::xs,g => pushFields recur rs xs (some x::g)
  | .erased::rs,xs,g => pushFields recur rs xs (none::g)
  | .recurse::rs,x::xs,g => do
    let answer ← recur x
    pushFields recur rs xs (some answer::none::g)
  | .both::rs,x::xs,g => do
    let answer ← recur x
    pushFields recur rs xs (some answer::some x::g)
  | .erasedChild::rs,xs,g => pushFields recur rs xs (none::none::g)
  | _,_,_ => throw "field arity"

mutual
def eval : Nat → Frame → Code → E View
  | 0,_,_ => throw "execution budget exhausted"
  | _+1,g,.slot i => do
    let some (some x) := g[i]? | throw "dead or missing slot"
    return x
  | n+1,g,.node k j xs => do
    return .node k j (← xs.mapM (eval n g))
  | n+1,g,.bind x body => do
    let v ← eval n g x
    eval n (some v::g) body
  | n+1,g,.skip body => eval n (none::g) body
  | n+1,g,.elim k rs bs x => do
    let v ← eval n g x
    dispatch n g k rs bs v

def dispatch : Nat → Frame → String → List (List Route) → List Code → View → E View
  | 0,_,_,_,_,_ => throw "execution budget exhausted"
  | n+1,g,k,rs,bs,.node key j xs => do
    unless k == key do throw "wrong family"
    let some r := rs[j]? | throw "unknown tag"
    let some b := bs[j]? | throw "missing arm"
    let frame ← pushFields (dispatch n g k rs bs) r xs g
    eval n frame b
  | _+1,_,_,_,_,.pair _ => throw "expected constructor"
end

def run (code : Code) (fuel : Nat) (input : View) : E View :=
  eval fuel [some input] code

def route (k : String) (f : Field) (bit : Bool) : Route :=
  if (f.binding k).mode.live then
    if bit then (if (keep (f.binding k).mode).live then .both else .recurse) else .kept
  else if bit then .erasedChild else .erased

-- The checked branch scope stores its telescope newest first.
def peel : List Binder → Expr → E Expr
  | [],t => .ok t
  | b::bs,.lam .once m _ t => do
    unless m == b.mode do throw "branch mode"
    peel bs t
  | _,_ => throw "expected abstract branch"

def gen (d : Env) : Nat → List Bool → Expr → E Code
  | 0,_,_ => throw "compilation budget"
  | _+1,g,.var i =>
    if g[i]? = some true then .ok (.slot i) else throw "dead or missing slot"
  | n+1,g,.intro k j xs => do
    let f ← family d k
    let some row := f.rows[j]? | throw "unknown tag"
    unless row.fields.length == xs.length do throw "constructor arity"
    let args := retained ((row.fields.zip xs).map fun (b,x) => ((b.binding k).mode,x))
    return .node k j (← args.mapM (gen d n g))
  | n+1,g,.app (.lam _ b _ t) x => do
    if b.live then return .bind (← gen d n g x) (← gen d n (true::g) t)
    return .skip (← gen d n (false::g) t)
  | n+1,g,.elim k bits m bs x => do
    let f ← family d k
    unless f.rows.length == bits.length && bits.length == bs.length do throw "branch count"
    let arms ← (f.rows.zip (bits.zip bs)).mapM fun (row,r,b) => do
      let s ← branchScope k row r m
      let body ← peel s.ctx.reverse b
      let code ← gen d n (s.ctx.map (fun a => a.mode.live) ++ g) body
      return ((row.fields.zip r).map (fun (a,t) => route k a t),code)
    return .elim k (arms.map Prod.fst) (arms.map Prod.snd) (← gen d n g x)
  | _,_,_ => throw "outside first-order fragment"

-- The caller supplies the expanded, checked function. Its input is never
-- available during code generation. The result contains no Expr or Env.
def compile (d : Env) (fuel : Nat) (fn : Expr) : E Code := do
  let .lam _ b _ t := fn | throw "expected unary function"
  unless b.live do throw "erased input"
  gen d fuel [true] t

end Yuta.ProgramEvaluation

namespace Yuta.ProgramEvaluation
open Yuta.Term Yuta.Observation

variable {n j : Nat} {k : String} {rs : List (List Route)}
  {bs : List Code} {g h : Frame} {r : List Route} {b : Code} {xs : List View}

-- Branch dispatch is independent of the scrutinee's producer. Recursive calls
-- use the original environment, not one extended by any of its siblings.
theorem dispatchBranch (tag : rs[j]? = some r) (arm : bs[j]? = some b)
    (fields : pushFields (dispatch n g k rs bs) r xs g = .ok h) :
    dispatch (n+1) g k rs bs (.node k j xs) = eval n h b := by
  simp [dispatch,tag,arm,fields,Bind.bind,Except.bind]

theorem evalBranch {x : Code}
    (subject : eval (n+1) g x = .ok (.node k j xs))
    (tag : rs[j]? = some r) (arm : bs[j]? = some b)
    (fields : pushFields (dispatch n g k rs bs) r xs g = .ok h) :
    eval (n+2) g (.elim k rs bs x) = eval n h b := by
  rw [eval,subject]
  exact dispatchBranch tag arm fields

private theorem peelFold (ctx : Ctx) (t : Expr) (rest : Ctx) :
    peel (ctx.reverse ++ rest) (ctx.foldl (fun v b => Expr.lam .once b.mode b.ty v) t) = peel rest t := by
  induction ctx generalizing t rest with
  | nil => rfl
  | cons b ctx ih =>
    rw [List.reverse_cons,List.append_assoc,List.foldl_cons,ih]
    simp [peel]

theorem peelAbstract (s : Branch) (t : Expr) :
    peel s.ctx.reverse (s.abstractBody t) = .ok t := by
  simpa only [List.append_nil,peel,Branch.abstractBody] using peelFold s.ctx t []

def mask : Route → List Bool
  | .kept => [true]
  | .erased => [false]
  | .recurse => [true,false]
  | .both => [true,true]
  | .erasedChild => [false,false]

def extend (routes : List Route) (frame : List Bool) :=
  routes.foldl (fun g r => mask r ++ g) frame

def live (g : Frame) := g.map Option.isSome

theorem pushLive {recallFn : View → E View}
    (ok : pushFields recallFn r xs g = .ok h) : live h = extend r (live g) := by
  induction r generalizing xs g with
  | nil =>
    cases xs with
    | nil => cases ok; rfl
    | cons => contradiction
  | cons route rs ih =>
    cases route with
    | kept =>
      cases xs with
      | nil => contradiction
      | cons => exact ih ok
    | erased => exact ih ok
    | erasedChild => exact ih ok
    | recurse =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        rw [pushFields] at ok
        cases v : recallFn x with
        | error => rw [v] at ok; contradiction
        | ok y =>
          rw [v] at ok
          exact ih (xs := xs) (g := some y::none::g) ok
    | both =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        rw [pushFields] at ok
        cases v : recallFn x with
        | error => rw [v] at ok; contradiction
        | ok y =>
          rw [v] at ok
          exact ih (xs := xs) (g := some y::some x::g) ok

def routeList (name : String) (fs : List Field) (bits : List Bool) :=
  (fs.zip bits).map fun (a,t) => route name a t

private theorem maskRoute (key : String) (f : Field) (bit : Bool) :
    mask (route key f bit) =
      (f.binding key).mode.live :: (if bit then [(keep (f.binding key).mode).live] else []) := by
  unfold route
  generalize (f.binding key).mode = b
  cases b with
  | index | copied => cases bit <;> rfl
  | pass p => cases p <;> cases bit <;> rfl

private theorem growMask {s t : Branch} {fs : List Field} {bits : List Bool} {m : Expr}
    (ok : grow k m s fs bits = .ok t) (frame : List Bool) :
    extend (routeList k fs bits) (s.ctx.map (fun b => b.mode.live) ++ frame) =
      t.ctx.map (fun b => b.mode.live) ++ frame := by
  induction fs generalizing s bits with
  | nil => cases bits <;> cases ok; rfl
  | cons f fs ih =>
    cases bits with
    | nil => contradiction
    | cons bit bits =>
      simp only [routeList,List.zip_cons_cons,List.map_cons,extend,List.foldl_cons,maskRoute]
      cases bit with
      | false => rw [grow] at ok; exact ih ok
      | true =>
        cases f with
        | stored => contradiction
        | child => rw [grow] at ok; exact ih ok

-- The bytes selected by the route plan fill exactly those slots that were
-- marked live when compiling the body. This includes erased recursive fields.
theorem branchLive {m : Expr} {row : Row} {bits : List Bool} {s : Branch}
    {recallFn : View → E View} (scope : branchScope k row bits m = .ok s)
    (ok : pushFields recallFn (routeList k row.fields bits) xs g = .ok h) :
    live h = s.ctx.map (fun b => b.mode.live) ++ live g := by
  rw [pushLive ok]
  unfold branchScope buildScope at scope
  cases v : grow k m {} row.fields bits with
  | error => rw [v] at scope; contradiction
  | ok t =>
    simp only [v,Bind.bind,Except.bind,Pure.pure,Except.pure] at scope
    split at scope
    · cases scope
      exact growMask v (live g)
    · contradiction

#print axioms branchLive
#print axioms peelAbstract
#print axioms evalBranch
end Yuta.ProgramEvaluation

namespace Yuta.ProgramEvaluation
open Yuta.Term Yuta.Observation

-- Declarative field relation. A recursive result replaces the runtime
-- child, leaving a hole where the logical argument is bound. The suffix
-- of outer variables does not participate in the derivation.
inductive Fields (R : View → View → Prop) : List Route → List View → Frame → Prop where
  | nil : Fields R [] [] []
  | keep : Fields R rs xs ys → Fields R (.kept::rs) (x::xs) (some x::ys)
  | erase : Fields R rs xs ys → Fields R (.erased::rs) xs (none::ys)
  | descend : R x y → Fields R rs xs ys → Fields R (.recurse::rs) (x::xs) (none::some y::ys)
  | both : R x y → Fields R rs xs ys → Fields R (.both::rs) (x::xs) (some x::some y::ys)
  | omitChild : Fields R rs xs ys → Fields R (.erasedChild::rs) xs (none::none::ys)

theorem Fields.push {R : View → View → Prop} {rs xs ys} (rel : Fields R rs xs ys)
    {go : View → E View} (calls : ∀ x y, R x y → go x = .ok y) (g : Frame) :
    pushFields go rs xs g = .ok (ys.reverse ++ g) := by
  induction rel generalizing g with
  | nil => rfl
  | keep _ ih | erase _ ih | omitChild _ ih => simp [pushFields,ih]
  | descend step _ ih | both step _ ih => simp [pushFields,calls _ _ step,ih,Bind.bind,Except.bind]

-- Induction principle for a compiled recursive branch, for any number of
-- simultaneous recursive calls. The caller may use different IH witnesses
-- on each child. Only the child relation, not a recursive call on the
-- parent itself, is required.
theorem foldStep {R : View → View → Prop} {k j xs ys n g rs bs route arm y}
    (tag : rs[j]? = some route) (body : bs[j]? = some arm)
    (args : Fields R route xs ys)
    (children : ∀ u v, R u v → dispatch n g k rs bs u = .ok v)
    (result : eval n (ys.reverse ++ g) arm = .ok y) :
    dispatch (n+1) g k rs bs (.node k j xs) = .ok y :=
  (dispatchBranch tag body (args.push children g)).trans result

#print axioms foldStep

end Yuta.ProgramEvaluation
