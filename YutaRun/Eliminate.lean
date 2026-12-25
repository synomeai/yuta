import YutaRun.Direct

/-! Checked row bodies over Direct declarations. Structural descent belongs
to the runner. No self application or new conversion rule is needed. -/
namespace YutaRun.Direct.Elim
open YutaCore YutaUsage Meaning
open Binary (lin)

inductive Kind where | inspect | fold deriving DecidableEq, Repr

structure Task (d : Decl) (ds : List Decl) where
  kind : Kind
  param : Term (width (d::ds))
  motive : Term (width (d::ds)+1)

variable {d : Decl} {ds : List Decl}

def Task.constant (kind : Kind) (param result : Term (width (d::ds))) : Task d ds :=
  ⟨kind,param,wk result⟩

def Task.selfTy (t : Task d ds) := (top d ds).ty t.param
def Task.output (t : Task d ds) (x : Term (width (d::ds))) := inst t.motive x

@[simp] theorem constantOutput (k : Kind) (p r x : Term (width (d::ds))) :
    (Task.constant (d := d) (ds := ds) k p r).output x = r := inst_wk r x

-- 'parent' is the constructor applied to the fields seen so far.
-- The motive's newest variable always denotes the scrutinee.
structure Local where
  n : Nat
  ctx : Ctx n
  param : Term n
  selfTy : Term n
  motive : Term (n+1)
  parent : Term n

def Local.result (g : Local) := inst g.motive g.parent

def Local.field (g : Local) (b : Mode) (a : Term g.n) : Local :=
  ⟨_, .bind g.ctx b a, wk g.param, wk g.selfTy, ren (up Fin.succ) g.motive,
    .app (wk g.parent) (.var 0)⟩

def extend (k : Kind) (g : Local) : Field → Local
  | .param => g.field lin g.param
  | .child => match k with
    | .inspect => g.field lin g.selfTy
    | .fold =>
      let c := g.field .index g.selfTy
      -- g.motive in this context is M(child), not M(recursive result).
      ⟨_,.bind c.ctx lin g.motive,wk c.param,wk c.selfTy,
        ren (up Fin.succ) c.motive,wk c.parent⟩

def initial (t : Task d ds) (j : Tag d) : Local :=
  ⟨_,scope (d::ds),t.param,t.selfTy,t.motive,(top d ds).start j t.param⟩

def localCtx (t : Task d ds) (j : Tag d) :=
  (row d j).foldl (extend t.kind) (initial t j)

abbrev Source (t : Task d ds) := (j : Tag d) → Term (localCtx t j).n

structure Branch (g : Local) where
  term : Term g.n
  plan : Plan g.n
  checked : Accepted g.ctx term g.result plan
  code : Code
  emitted : emit plan = some code

theorem Branch.linear (b : Branch g) (i : Fin g.n) (h : modes g.ctx i = lin) :
    b.plan.demand i = 1 := by
  have f := b.checked.budget i
  rw [h] at f
  apply Grade.ext
  intro c
  have p := f c
  change rank 1 ≤ rank _ ∧ rank _ ≤ rank 1 at p
  cases e : (b.plan.demand i).get c <;> rw [e] at p <;> first | rfl | contradiction

theorem Branch.hidden (b : Branch g) (i : Fin g.n) (h : modes g.ctx i = .index) :
    b.plan.reads i = false := b.checked.silent i (by rw [h]; rfl)

def branch (fuel : Nat) (g : Local) (body : Term g.n) : E (Branch g) := do
  let p ← (YutaCheck.certify fuel g.ctx body g.result).mapError reprStr
  match h : emit p.val with
  | some c => return ⟨body,p.val,p.property,c,h⟩
  | none => throw "branch has no runtime projection"

structure Table (t : Task d ds) where
  formed : IsType (.bind (scope (d::ds)) .index t.selfTy) t.motive
  valid : Valid t.motive
  rows : (j : Tag d) → Branch (localCtx t j)

instance {t : Task d ds} : CoeFun (Table t) (fun _ => (j : Tag d) → Branch (localCtx t j)) :=
  ⟨Table.rows⟩

def collect : {n : Nat} → {B : Fin n → Type} →
    ((i : Fin n) → E (B i)) → E ((i : Fin n) → B i)
  | 0,_,_ => .ok (fun i => Fin.elim0 i)
  | _+1,_,f => do
    let a ← f 0
    let b ← collect (fun i => f i.succ)
    return fun i => Fin.cases a b i

def prepareNamed (fuel : Nat) (t : Task d ds) (src : Source t)
    (diagnostic : Tag d → String → String) : E (Table t) := do
  let g := Ctx.bind (scope (d::ds)) .index t.selfTy
  let _ ← (YutaCheck.context fuel g).mapError reprStr
  let form ← (YutaCheck.formation fuel g t.motive).mapError reprStr
  let ok ← (YutaCheck.validate fuel t.motive).mapError reprStr
  let rows ← collect (B := fun i => Branch (localCtx t i)) (fun i => (branch fuel (localCtx t i) (src i)).mapError (diagnostic i))
  return ⟨form.down,ok.down,rows⟩

def prepare (fuel : Nat) (t : Task d ds) (src : Source t) : E (Table t) :=
  prepareNamed fuel t src (fun _ e => e)

-- Check the complete selector and the erased sentinel, not just the tag.
def unpack (d : Decl) : Value → E (Tag d × List Value)
  | .closure true c cap => do
    let i := d.shape.rows.length - 1 - headSlot c
    if h : i < d.shape.rows.length then
      let j : Tag d := ⟨i,h⟩
      match cap.reverse with
      | .absent::xs =>
        if c = selector d j ∧ xs.length = (row d j).length then return (j,xs)
        throw "wrong selector or arity"
      | _ => throw "missing erased sentinel"
    else throw "invalid tag"
  | _ => .error "expected a constructor"

theorem unpackNode (j : Tag d) (xs : List Value) (len : xs.length = (row d j).length) :
    unpack d (node d j xs) = .ok (j,xs) := by
  have h := j.isLt
  have e : d.shape.rows.length - 1 - (d.shape.rows.length - 1 - j.val) = j.val := by omega
  simp [unpack,node,tagOf,e,h,len,pure,Except.pure]

def inputs (k : Kind) (descend : Value → E Value) :
    List (Field × Value) → List Value → E (List Value)
  | [],g => .ok g
  | (b,v)::rest,g => do
    if !live v then throw "absent field"
    match k,b with
    | .fold,.child =>
      let r ← descend v
      inputs k descend rest (r::.absent::g)
    | _,_ => inputs k descend rest (v::g)

variable {t : Task d ds}
def run (tab : Table t) : Nat → Value → E Value
  | 0,_ => .error "structural depth exhausted"
  | n+1,v => do
    let (j,xs) ← unpack d v
    let g ← inputs t.kind (run tab n) ((row d j).zip xs) (frame (d::ds))
    eval (n+1) g (tab j).code

theorem equation (tab : Table t) (n : Nat) (j : Tag d) (xs : List Value)
    (len : xs.length = (row d j).length) :
    run tab (n+1) (node d j xs) =
      (inputs t.kind (run tab n) ((row d j).zip xs) (frame (d::ds))).bind
        (fun g => eval (n+1) g (tab j).code) := by
  rw [run,unpackNode j xs len]; rfl


-- A local branch proof can rely on the relation only for direct children.
inductive Arrange (k : Kind) (R : Value → Value → Prop) :
    List (Field × Value) → List Value → List Value → Prop where
  | nil : Arrange k R [] g g
  | pass : (k = .inspect ∨ b = .param) → Arrange k R rest (v::g) out →
      Arrange k R ((b,v)::rest) g out
  | child : k = .fold → R v r → Arrange k R rest (r::.absent::g) out →
      Arrange k R ((.child,v)::rest) g out

def Eventually (f : Nat → E α) (x : α) := ∃ n, ∀ k ≥ n, f k = .ok x

private theorem layout (k : Kind) (f : Nat → Value → E Value) (R : Value → Value → Prop)
    (xs : List (Field × Value)) (g : List Value)
    (on : ∀ b v, (b,v) ∈ xs → live v = true)
    (ih : ∀ v, (.child,v) ∈ xs → ∃ r, R v r ∧ Eventually (fun n => f n v) r) :
    ∃ out, Arrange k R xs g out ∧ Eventually (fun n => inputs k (f n) xs g) out := by
  induction xs generalizing g with
  | nil => exact ⟨_,.nil,0,fun _ _ => rfl⟩
  | cons bv xs step =>
    obtain ⟨b,v⟩ := bv
    have l := on b v (by simp)
    have next := fun g => step g (fun _ _ h => on _ _ (.tail _ h))
      (fun _ h => ih _ (.tail _ h))
    by_cases h : k = .inspect ∨ b = .param
    · obtain ⟨out,p,n,e⟩ := next (v::g)
      refine ⟨out,.pass h p,n,fun m hm => ?_⟩
      specialize e m hm
      cases k <;> cases b <;> simp_all only [inputs,Bool.not_true, Bool.false_eq_true,
        ↓reduceIte,reduceCtorEq,or_self]
    · obtain ⟨r,ok,n,en⟩ := ih v (by
        have : b = .child := by cases b <;> simp_all
        simp [this])
      obtain ⟨out,p,m,em⟩ := next (r::.absent::g)
      have a : k = .fold := by cases k <;> simp_all
      have c : b = .child := by cases b <;> simp_all
      subst k b
      refine ⟨out,.child rfl ok p,n+m,fun i hi => ?_⟩
      specialize en i (by omega)
      specialize em i (by omega)
      simp [inputs,l,en,bind,Except.bind,em]

def LocalLaw (tab : Table t) (P : Value → Prop) (R : Value → Value → Prop) :=
  ∀ j xs g, Built d P (node d j xs) →
    Arrange t.kind R ((row d j).zip xs) (frame (d::ds)) g →
    ∃ y, Runs g (tab j).code y ∧ R (node d j xs) y

theorem realizes {tab : Table t} {P R} (law : LocalLaw tab P R)
    {x} (ok : Built d P x) :
    ∃ y, R x y ∧ Eventually (fun n => run tab n x) y := by
  induction ok with
  | make j xs len payload kids ih =>
    obtain ⟨g,arr,n,en⟩ := layout t.kind (run tab) R ((row d j).zip xs) (frame (d::ds))
      (by intro b v h; cases b with
          | param => exact (payload v h).2
          | child => exact (kids v h).liveValue) ih
    obtain ⟨y,ev,post⟩ := law j xs g (.make j xs len payload kids) arr
    obtain ⟨m,em⟩ := ev.eventually
    refine ⟨y,post,n+m+1,fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      dsimp only at en ⊢
      rw [equation tab k j xs len,en k (by omega)]
      exact em _ (by omega)

theorem shallow (xs : List (Field × Value)) (g : List Value) (f h : Value → E Value) :
    inputs .inspect f xs g = inputs .inspect h xs g := by
  induction xs generalizing g with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,v⟩ := a
    cases b <;> simp [inputs,ih]

-- The decoder is only a representation check. Tie the input predicate
-- and the branch proof together before advertising a semantic guarantee.
structure Certified (t : Task d ds) (P : Value → Prop) (R : Value → Value → Prop) where
  table : Table t
  law : LocalLaw table P R

def Certified.apply {P R} (c : Certified t P R) (fuel : Nat)
    (x : {v // Built d P v}) := run c.table fuel x.val

theorem Certified.correct {P R} (c : Certified t P R) (x : {v // Built d P v}) :
    ∃ y, R x.val y ∧ Eventually (fun n => c.apply n x) y :=
  realizes c.law x.property

end YutaRun.Direct.Elim
