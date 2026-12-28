import Yuta.Kernel.UK2.Reuse
import Yuta.Kernel.UK3.Substitution
import Yuta.Kernel.UK2.Compute
import Std.Data.HashMap.Basic

/-! A local table for traversals of a shared term. A cell's address is just
a bucket number. Even a wrong bucket can only cause a miss: on a hit we
check the key and transport the stored equation. The table is unobservable. -/
namespace UK2.Shared

variable {α : Type} {β : α → Type} {f : (x : α) → β x}

abbrev Result {γ : Type} (v : γ) := {w : γ // w = v}
abbrev Rows (f : (x : α) → β x) := Std.HashMap (USize × Nat) ((x : α) × Result (f x))
def Table (f : (x : α) → β x) := Quot (fun _ _ : Rows f => True)
instance : Inhabited (Table f) := ⟨Quot.mk _ ({} : Rows f)⟩
instance : Subsingleton (Table f) where
  allEq := by
    intro a b
    induction a using Quot.ind
    induction b using Quot.ind
    exact Quot.sound trivial

instance {γ : Type} {v : γ} : Subsingleton (Result v) :=
  ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩

/-- The index also includes the binding depth (or remaining fuel).
Only equal requests reuse a result. No assumption about address stability. -/
@[inline] def memo {γ : Type} (obj : γ) (n : Nat) (key : α)
    (eq : (x y : α) → Decidable (x = y))
    (miss : StateM (Table f) (Result (f key))) : StateM (Table f) (Result (f key)) :=
  fun table => withPtrAddr obj (fun addr =>
    Quot.lift (fun rows : Rows f =>
      let slot := (addr,n)
      let fresh := fun _ : Unit =>
        let (v, t) := miss (Quot.mk _ rows)
        (v, Quot.lift (fun r : Rows f => (Quot.mk _ (r.insert slot ⟨key,v⟩) : Table f))
          (fun _ _ _ => Subsingleton.elim ..) t)
      match rows.get? slot with
      | some ⟨x,v⟩ => match eq x key with
        | .isTrue h => (h ▸ v, (Quot.mk _ rows : Table f))
        | .isFalse _ => fresh ()
      | none => fresh ()) (fun _ _ _ => by apply Prod.ext <;> exact Subsingleton.elim ..) table)
    (fun _ _ => by apply Prod.ext <;> exact Subsingleton.elim ..)

def exprEq (x y : Expr) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ =>
    decidable_of_iff (x == y) (Expr.eqb_iff _ _)

end UK2.Shared

namespace UK2.Shared
variable {α σ : Type} [Subsingleton σ] [Inhabited σ]

def value (x : StateM σ α) : α := (x default).1
omit [Subsingleton σ] in
@[simp] theorem valPure (a : α) : value (pure a : StateM σ α) = a := rfl
@[simp] theorem valBind {β : Type} (a : StateM σ α) (k : α → StateM σ β) :
    value (a >>= k) = value (k (value a)) := by
  change (k (value a) (a default).2).1 = _
  rw [Subsingleton.elim (a default).2 default]
  rfl
omit [Subsingleton σ] in
@[simp] theorem valMap {β : Type} (a : StateM σ α) (k : α → β) :
    value (k <$> a) = k (value a) := rfl
@[simp] theorem valList {β : Type} (f : α → StateM σ β) (xs : List α) :
    value (xs.mapM f) = xs.map (fun x => value (f x)) := by
  induction xs <;> simp [*]

def cache {ι : Type} {β : ι → Type} {f : (x : ι) → β x} {γ : Type}
    (obj : γ) (n : Nat) (key : ι) (eq : (x y : ι) → Decidable (x = y))
    (miss : StateM (Table f) (β key)) (ok : value miss = f key) :
    StateM (Table f) (Result (f key)) :=
  memo obj n key eq fun s =>
    let v := miss s
    (⟨v.1,by change (miss s).1 = _; rw [Subsingleton.elim s default]; exact ok⟩,v.2)

abbrev Request := Nat × Expr

def requestEq (x y : Request) : Decidable (x = y) :=
  letI : Decidable (x.2 = y.2) := exprEq _ _
  decidable_of_iff (x.1 = y.1 ∧ x.2 = y.2) Prod.ext_iff.symm

/-- Monadic traversal, with the original action on names and on binders. -/
structure Action where
  var : Nat → Nat → Expr := fun _ i => .var i
  glob : Nat → String → Expr := fun _ k => .global k
  fam : Nat → String → List Expr → Expr := fun _ => .fam
  intro : Nat → String → Nat → List Expr → Expr := fun _ => .intro
  elim : Nat → String → List (List Bool) → Expr → List Expr → Expr → Expr := fun _ => .elim
  lam : YutaUsage.Calls → YutaUsage.Mode → Expr → Expr → Expr := .lam
  pack : Expr → Expr → Expr → Expr := .pack
  split : Expr → Expr → Expr → Expr := .split

def Action.step (a : Action) (d : Nat) (t : Expr) (go : Nat → Expr → Expr) : Expr :=
  match t with
  | .var i => a.var d i
  | .global k => a.glob d k
  | .univ l => .univ l
  | .pi k b x y => .pi k b (go d x) (go (d+1) y)
  | .lam k b x y => a.lam k b (go d x) (go (d+1) y)
  | .sigma b c x y => .sigma b c (go d x) (go (d+1) y)
  | .app x y => .app (go d x) (go d y)
  | .pack s x y => a.pack (go d s) (go d x) (go d y)
  | .split x m y => a.split (go d x) (go (d+1) m) (go (d+2) y)
  | .fam k xs => a.fam d k (xs.map (go d))
  | .intro k i xs => a.intro d k i (xs.map (go d))
  | .elim k p m bs x => a.elim d k p (go d m) (bs.map (go d)) (go d x)

abbrev Store (f : Nat → Expr → Expr) := Table (β := fun _ : Request => Expr) (fun p => f p.1 p.2)

theorem resultEq {γ : Type} {x : γ} (r : Result x) : r.val = x := r.property

def transform (a : Action) (f : Nat → Expr → Expr)
    (law : ∀ d t, a.step d t f = f d t) : (fuel d : Nat) → (t : Expr) → StateM (Store f) (Result (f d t))
  | 0,d,t => pure ⟨f d t,rfl⟩
  | fuel+1,d,t => cache (f := fun p : Request => f p.1 p.2) t d (d,t) requestEq (do
    match t with
    | .var i => return a.var d i
    | .global k => return a.glob d k
    | .univ l => return .univ l
    | .pi k b x y => return .pi k b (← transform a f law fuel d x).val (← transform a f law fuel (d+1) y).val
    | .lam k b x y => return a.lam k b (← transform a f law fuel d x).val (← transform a f law fuel (d+1) y).val
    | .sigma b c x y => return .sigma b c (← transform a f law fuel d x).val (← transform a f law fuel (d+1) y).val
    | .app x y => return .app (← transform a f law fuel d x).val (← transform a f law fuel d y).val
    | .pack s x y => return a.pack (← transform a f law fuel d s).val (← transform a f law fuel d x).val (← transform a f law fuel d y).val
    | .split x m y => return a.split (← transform a f law fuel d x).val (← transform a f law fuel (d+1) m).val (← transform a f law fuel (d+2) y).val
    | .fam k xs => return a.fam d k (← xs.mapM fun x => Subtype.val <$> transform a f law fuel d x)
    | .intro k i xs => return a.intro d k i (← xs.mapM fun x => Subtype.val <$> transform a f law fuel d x)
    | .elim k p m bs x => return a.elim d k p (← transform a f law fuel d m).val (← bs.mapM fun b => Subtype.val <$> transform a f law fuel d b) (← transform a f law fuel d x).val)
    (by
      change _ = f d t
      rw [← law d t]
      cases t <;> simp only [Action.step,valBind,valPure,valMap,valList,resultEq])

end UK2.Shared
namespace UK2.Shared
mutual
private def veq : Val → Val → Bool
  | .free i,.free j | .level i,.level j | .univ i,.univ j => i == j
  | .global i,.global j => i == j
  | .fn g k b a t,.fn h l c u v | .pi g k b a t,.pi h l c u v =>
    vsEq g h && k == l && b == c && a == u && t == v
  | .sigma g b c a t,.sigma h i j u v =>
    vsEq g h && b == i && c == j && a == u && t == v
  | .fam k xs,.fam l ys => k == l && vsEq xs ys
  | .node k i xs,.node l j ys => k == l && i == j && vsEq xs ys
  | .pair a b c,.pair x y z => veq a x && veq b y && veq c z
  | .app a b,.app x y => veq a x && veq b y
  | .split x g m t,.split y h u v => veq x y && vsEq g h && m == u && t == v
  | .elim g k p m bs x,.elim h l q u cs y =>
    vsEq g h && k == l && p == q && m == u && bs == cs && veq x y
  | _,_ => false
private def vsEq : List Val → List Val → Bool
  | [],[] => true
  | x::xs,y::ys => veq x y && vsEq xs ys
  | _,_ => false
end

private theorem veq_iff (a b : Val) : veq a b = true ↔ a = b := by
  induction a using Val.rec
    (motive_2 := fun xs => ∀ ys, vsEq xs ys = true ↔ xs = ys) generalizing b with
  | nil | cons => rename_i ys; cases ys <;> simp_all [vsEq]
  | _ => cases b <;> simp [veq, *, and_assoc]

end UK2.Shared
namespace UK2.Shared
variable {σ α β : Type} [Subsingleton σ] [Inhabited σ]

abbrev M (σ : Type) := ExceptT String (StateM σ)
def observe (x : M σ α) : E α := value x.run
omit [Subsingleton σ] in
@[simp] theorem obsPure (x : α) : observe (pure x : M σ α) = pure x := rfl
@[simp] theorem obsBind (x : M σ α) (k : α → M σ β) :
    observe (x >>= k) = (observe x >>= fun a => observe (k a)) := by
  change value (x.run >>= ExceptT.bindCont k) = _
  rw [valBind]
  unfold observe
  cases value x.run <;> rfl

def liftE (x : E α) : M σ α := ExceptT.mk (pure x)
omit [Subsingleton σ] in
@[simp] theorem obsLift (x : E α) : observe (liftE x : M σ α) = x := rfl
@[simp] theorem obsList (go : α → M σ β) (xs : List α) :
    observe (xs.mapM go) = xs.mapM (fun x => observe (go x)) := by
  induction xs <;> simp only [List.mapM_nil,List.mapM_cons,obsPure,obsBind, *] <;> rfl

def valEq (x y : Val) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ =>
    decidable_of_iff (veq x y = true) (veq_iff x y)

end UK2.Shared

namespace UK2.Shared

abbrev EvalKey := Nat × List Val × Expr
def evalEq (x y : EvalKey) : Decidable (x = y) :=
  letI : DecidableEq Expr := exprEq
  letI : DecidableEq (List Val) := fun a b =>
    withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
      letI : DecidableEq Val := valEq
      inferInstance
  inferInstance

def evaluating (key : EvalKey) := Val.eval key.1 key.2.1 key.2.2
abbrev Evals := Table (β := fun _ => E Val) evaluating

theorem obsEach {α β σ : Type} [Subsingleton σ] [Inhabited σ] (go : α → M σ β) (xs : List α) :
    observe (Val.each go xs) = Val.each (fun x => observe (go x)) xs := by
  induction xs <;> simp only [Val.each,obsPure,obsBind, *] <;> rfl

theorem obsCall (ev : List Val → Expr → M Evals Val) (f x : Val) :
    observe (Val.call ev f x) = Val.call (fun g t => observe (ev g t)) f x := by
  cases f <;> rfl

def ev : (n : Nat) → (g : List Val) → (t : Expr) → StateM Evals (Result (Val.eval n g t))
  | 0,_,_ => pure ⟨.error conversionExhausted,rfl⟩
  | n+1,g,t =>
    cache (f := evaluating) t n (n+1,g,t) evalEq
      (Val.evalLayer (M := M Evals) (fun h u => ExceptT.mk (Subtype.val <$> ev n h u))
        (fun h k p m bs x => liftE (Val.dispatch n h k p m bs x)) g t).run
      (by
        change observe _ = Val.eval (n+1) g t
        have step (h u) : observe (ExceptT.mk (Subtype.val <$> ev n h u) : M Evals Val) =
            Val.eval n h u := (value (ev n h u)).property
        cases t <;> simp only [Val.eval,Val.evalLayer,obsPure,obsBind,obsEach,obsLift,step,obsCall]
        congr 1
        funext v
        cases v <;> simp only [obsPure,step] <;> rfl)

def eval (n : Nat) (g : List Val) (t : Expr) : E Val := (value (ev n g t)).val

theorem eval_eq (n g t) : eval n g t = Val.eval n g t := (value (ev n g t)).property

end UK2.Shared

namespace UK2.Shared
abbrev ReadKey := Nat × Nat × Val
def readEq (x y : ReadKey) : Decidable (x = y) :=
  letI : DecidableEq Val := valEq
  inferInstance

def reading (key : ReadKey) := Val.readback key.1 key.2.1 key.2.2
abbrev Reads := Table (β := fun _ => E Expr) reading

def rb : (n d : Nat) → (v : Val) → StateM Reads (Result (Val.readback n d v))
  | 0,_,_ => pure ⟨.error conversionExhausted,rfl⟩
  | n+1,d,v =>
    cache (f := reading) v d (n+1,d,v) readEq
      (Val.readLayer (M := M Reads) (fun g t => liftE (eval n g t))
        (fun i w => ExceptT.mk (Subtype.val <$> rb n i w)) List.mapM List.mapM d v).run
      (by
        change observe _ = Val.readback (n+1) d v
        have step (i w) : observe (ExceptT.mk (Subtype.val <$> rb n i w) : M Reads Expr) =
            Val.readback n i w := (value (rb n i w)).property
        cases v <;> simp only [Val.readback,Val.readLayer,obsPure,obsBind,obsList,obsLift,eval_eq,step])

end UK2.Shared

namespace UK2.Shared

/- Choose between the tree loop and the shared loop. This is a bound on
the probe alone, never a bound on checking or on evaluation. -/
/-- Look for a long chain of branching values before allocating a table.
A negative answer only selects the original implementation. -/
def branches : Nat → Expr → Bool
  | 0,_ => true
  | n+1,.intro _ _ (x::y::_) | n+1,.fam _ (x::y::_)
  | n+1,.pack _ x y =>
    match x with
    | .intro .. | .pack .. | .fam .. => branches n x
    | _ => branches n y
  | _,_ => false

def large : Expr → Bool
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => large t || large a
  | .fam _ xs | .intro _ _ xs => xs.any (branches 11)
  | .app f x => branches 11 x || branches 11 f
  | .elim _ _ _ _ x => branches 11 x
  | t => branches 11 t

def run (a : Action) (f : Nat → Expr → Expr) (law : ∀ d t, a.step d t f = f d t)
    (d : Nat) (t : Expr) : Expr :=
  if large t then (value (transform a f law limit d t)).val else f d t

theorem run_eq (a f law d t) : run a f law d t = f d t := by
  unfold run; split
  · exact (value (transform a f law limit d t)).property
  · rfl

def vars (f : Nat → Nat → Expr) := run
  {var := fun d i => if i < d then .var i else f d (i-d)} (mapVars f)
  (by intro d t; cases t <;> rw [mapVars] <;> rfl)

/-- Keep the table traversal for large terms. On the tree, only rebuild
ancestors of a variable whose image differs from the original variable. -/
def varsFast (f : Nat → Nat → Expr) (d : Nat) (t : Expr) : Expr :=
  if large t then
    (value (transform {var := fun d i => if i < d then .var i else f d (i-d)}
      (mapVars f) (by intro d t; cases t <;> rw [mapVars] <;> rfl) limit d t)).val
  else (Reuse.visit f d t).getD t

@[csimp] theorem varsFast_eq : @vars = @varsFast := by
  funext f d t
  unfold vars run varsFast
  rw [Reuse.visit_eq]

def shift (n : Nat) := vars (fun d i => .var (i+n+d)) 0

/-- Intern the normal form, including equal results of distinct computations.
The Lean primitive is the identity in the logic. -/
def normal (n : Nat) (t : Expr) : E Expr := do
  let v ← eval n [] t
  let e ← (value (rb n 0 v)).val
  return ShareCommon.shareCommon' e

theorem normal_eq (n t) : normal n t = computeAt n t := by
  unfold normal computeAt
  rw [eval_eq]
  cases Val.eval n [] t with
  | error => rfl
  | ok v =>
    change ((value (rb n 0 v)).val >>= _) = Val.readback n 0 v
    rw [(value (rb n 0 v)).property]
    cases Val.readback n 0 v <;> rfl

/-- Use the same table for both roots before comparing. The structural test
also covers nodes for which the runtime did not coalesce allocations. -/
def equal (x y : @& Expr) : Bool :=
  withPtrEq x y (fun _ =>
    if large x && large y then
      let (a,b) := ShareCommon.shareCommon' (x,y)
      withPtrEq a b (fun _ => a == b) (by intro e; simp [e])
    else x == y) (by intro e; subst y; split <;> exact (Expr.eqb_iff _ _).mpr rfl)

theorem equal_eq (x y) : equal x y = (x == y) := by
  unfold equal withPtrEq; split <;> rfl

theorem vars_eq : @mapVars = @vars := by
  funext f d t; exact (run_eq ..).symm
theorem shift_eq : @lift = @shift := by unfold shift lift; rw [vars_eq]

def liftFast (n : Nat) (t : Expr) : Expr := if n == 0 then t else shift n t
@[csimp] theorem liftFast_eq : @lift = @liftFast := by
  funext n t; unfold liftFast
  split
  · rename_i e; rw [eq_of_beq e,UK3.lift_zero]
  · rw [shift_eq]

def substFast (xs : List Expr) := vars (fun d i =>
  match xs[i]? with
  | some x => liftFast d x
  | none => .var (i-xs.length+d)) 0

@[csimp] theorem substFast_eq : @subst = @substFast := by
  unfold subst substFast; rw [vars_eq,liftFast_eq]; rfl



#print axioms normal_eq
#print axioms run_eq
end UK2.Shared

namespace UK2.Shared
/-- First evaluate as usual for small inputs. Sharing is also needed for
compact expressions which produce a large value. -/
def choose (t : Expr) : E Expr := if large t then normal limit t else do
  let v ← Val.eval limit [] t
  if wide 11 v then
    let e ← (value (rb limit 0 v)).val
    return ShareCommon.shareCommon' e
  else Val.readback limit 0 v
where
  wide : Nat → Val → Bool
    | 0,_ => true
    | n+1,.node _ _ (x::y::_) | n+1,.pair _ x y =>
      match x with
      | .node .. | .pair .. => wide n x
      | _ => wide n y
    | n+1,.fam _ xs => xs.any (wide n)
    | _,_ => false

theorem choose_eq : @compute = @choose := by
  funext t
  unfold choose
  split
  · exact (normal_eq ..).symm
  · unfold compute computeAt
    cases Val.eval limit [] t with
    | error => rfl
    | ok v =>
      simp only [bind, Except.bind]
      split
      · rw [(value (rb limit 0 v)).property]
        cases Val.readback limit 0 v <;> rfl
      · rfl

abbrev comparison : BEq Expr := ⟨equal⟩
theorem comparison_eq : instBEqExpr = comparison := by
  exact congrArg BEq.mk (funext fun x => funext fun y => (equal_eq x y).symm)
end UK2.Shared
#print axioms UK2.Shared.choose_eq
