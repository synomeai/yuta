import Yuta.Surface.Incremental.Exact
import Yuta.Surface.Approval

/-! 検査の成功と、その入力に対する等式を一緒に保存する。 -/
namespace Surface.Incremental

variable {α β : Type}

structure Entry (f : α → Err β) where
  key : α
  value : β
  valid : f key = .ok value

structure Result (f : α → Err β) (x : α) where
  value : Err β
  valid : f x = value
  hit : Bool

def lookup [DecidableEq α] (f : α → Err β) (old : Option (Entry f)) (x : α) : Result f x :=
  match old with
  | some row =>
    if h : row.key = x then ⟨.ok row.value,h ▸ row.valid,true⟩ else ⟨f x,rfl,false⟩
  | none => ⟨f x,rfl,false⟩

theorem lookup_eq [DecidableEq α] (f : α → Err β) (old : Option (Entry f)) (x : α) :
    (lookup f old x).value = f x := (lookup f old x).valid.symm

theorem miss [DecidableEq α] (f : α → Err β) (row : Entry f) (x : α) (changed : row.key ≠ x) :
    (lookup f (some row) x).hit = false := by simp [lookup,changed]

theorem last_bind (s : Steps α) (k : α → Steps β) :
    (s >>= k).last = s.last.bind (fun x => (k x).last) := by
  change (Steps.bind s k).last = _
  induction s with
  | done r => cases r <;> rfl
  | seen w rest ih => exact ih ()

deriving instance DecidableEq for FillingJob

def basis (ms : List Module) := (checkBasis ms false).last
def job (r : Basis) (j : FillingJob) := (checkJob r false j).last

structure Previous extends Entry basis where
  rows : List (Entry (job value))

def count (ms : List Module) : Nat :=
  (ms.map fun m => (m.items.filter fun i => !(i matches .use ..)).length).sum

structure Work where
  checked : Nat := 0
  reused : Nat := 0
  probes : Nat := 0
  deriving Inhabited

def Work.add (w : Work) (n : Nat) (hit : Bool) : Work :=
  ⟨w.checked + if hit then 0 else n,w.reused + if hit then n else 0,w.probes + 1⟩

structure Batch (r : Basis) where
  parts : Err (List Part)
  rows : List (Entry (job r))
  work : Work

/-- 一つ前の同じ位置だけを調べる。位置が同じでも、入力の等しさが必要。 -/
def refresh (r : Basis) (old : List (Entry (job r))) : List FillingJob → Batch r
  | [] => ⟨.ok [],[],{}⟩
  | j::js =>
    let a := lookup (job r) old.head? j
    let n := count j.fill
    match e : a.value with
    | .error msg => ⟨.error msg,[],Work.add {} n a.hit⟩
    | .ok p =>
      let tail := refresh r old.tail js
      ⟨tail.parts.map (p :: ·),⟨j,p,a.valid.trans e⟩ :: tail.rows,tail.work.add n a.hit⟩

theorem refresh_eq (r : Basis) (old : List (Entry (job r))) (js : List FillingJob) :
    (refresh r old js).parts = (checkJobs r false js).last := by
  induction js generalizing old with
  | nil => rfl
  | cons j js ih =>
    rw [checkJobs,last_bind,refresh]
    dsimp only; split <;> rename_i h <;> simp only [lookup_eq,job] at h <;> rw [h]
    · rfl
    · simp only [Except.bind,ih,last_bind]
      cases (checkJobs r false js).last <;> rfl

structure Split where
  parts : Err (List Part)
  next : Option Previous
  work : Work

/-- 共通部分の照合は一度。成功が同じ世界だったときだけ、その世界の行を渡す。 -/
structure Start (ms : List Module) extends Result basis ms where
  rows : ∀ r, value = .ok r → List (Entry (job r))

def start (old : Option Previous) (ms : List Module) : Start ms :=
  let fresh : Unit → Start ms := fun _ => ⟨⟨basis ms,rfl,false⟩,fun _ _ => []⟩
  match old with
  | none => fresh ()
  | some b =>
    if h : b.key = ms then
      ⟨⟨.ok b.value,h ▸ b.valid,true⟩,fun _ e => Except.ok.inj e ▸ b.rows⟩
    else fresh ()

def split (old : Option Previous) (all : List Module) : Split :=
  let ms := all.filter (·.of.isNone)
  let a := start old ms
  match e : a.value with
  | .error msg => ⟨.error msg,old,Work.add {} (count ms) false⟩
  | .ok r =>
    have ok := a.valid.trans e
    let rows := a.rows r e
    let batch := refresh r rows (fillingJobs all)
    ⟨batch.parts.map (partsOf all r),some ⟨⟨ms,r,ok⟩,batch.rows⟩,batch.work.add (count ms) a.hit⟩

theorem split_eq (old : Option Previous) (all : List Module) :
    (split old all).parts = splitParts all := by
  unfold split splitParts splitting
  rw [last_bind]
  dsimp only
  split <;> rename_i h <;> rw [← (start old _).valid] at h <;> unfold basis at h <;> rw [h]
  · rfl
  · simp only [Except.bind,refresh_eq,last_bind]
    cases (checkJobs _ false (fillingJobs all)).last <;> rfl

def combine (all : List Module) (parts : Err (List Part)) : Err Built := do
  match ← parts.bind (fun ps => (assemble all ps).last) with
  | .ok b => return b
  | .error _ => throw "refused"

theorem build_eq (old : Option Previous) (ms : List Module) :
    combine (oneName ms) (split old (oneName ms)).parts = build ms := by
  rw [split_eq]
  unfold build assessing
  simp only [last_bind]
  rfl

#print axioms lookup_eq
#print axioms miss
#print axioms refresh_eq
#print axioms split_eq
#print axioms build_eq
end Surface.Incremental
