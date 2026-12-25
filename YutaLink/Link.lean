import YutaLink.Environment
import YutaCheck.Kernel

namespace YutaLink
open YutaCore YutaUsage

structure Client (n : Nat) where
  contract : Ctx n
  entry : Term n
  expected : Term n
  plan : Plan n
  checked : Accepted contract entry expected plan

def Client.requirement (x : Client n) : Requirement n := ⟨x.contract,x.expected⟩

def Client.solution (x : Client n) : x.requirement.Solution x.entry := ⟨x.plan,x.checked⟩

def prepare (fuel : Nat) (g : Ctx n) (t a : Term n) : Result (Client n) := do
  let p ← (YutaKernel.check fuel ⟨g,a⟩ t).mapError Problem.checker
  return ⟨g,t,a,p.val,p.property⟩

/-- The public contract and consumer are fixed before choosing any provider. -/
structure Product (x : Client n) (env : Registry n) (c : Choice n) (alloc : Allocation) where
  table : Table n
  plans : Plan.Images n 0
  selected : ∀ i, Selected env c i (table i)
  audited : Audited x.contract table alloc
  providers : ∀ i, Accepted .nil (images table i)
    (sub (images table) (lookup x.contract i)) (plans i)

variable {x : Client n} {env : Registry n} {c : Choice n} {alloc : Allocation}

def link (fuel : Nat) (client : Client n) (registry : Registry n)
    (choice : Choice n) (resources : Allocation) :
    Result (Product client registry choice resources) := do
  let chosen ← select registry choice
  let ds : Table n := fun i => (chosen i).val
  let a ← audit client.contract ds resources
  let ps ← collect fun i =>
    (YutaKernel.check fuel ⟨.nil,sub (images ds) (lookup client.contract i)⟩ (images ds i)).mapError Problem.checker
  return ⟨ds,fun i => (ps i).val,fun i => (chosen i).property,a.down,fun i => (ps i).property⟩

namespace Product
variable (p : Product x env c alloc)

def entry := sub (images p.table) x.entry
def expected := sub (images p.table) x.expected
def plan := x.plan.replace p.plans

theorem admissible : Admissible x.contract .nil (images p.table) p.plans x.plan :=
  ⟨⟨x.checked.typed.context,.nil,fun i => (p.providers i).typed.derives⟩,
    .nil,fun i => (p.providers i).source,fun i => Fin.elim0 i,
    fun i _ => (p.providers i).usage,fun i => Fin.elim0 i⟩

theorem sound : Accepted .nil p.entry p.expected p.plan :=
  x.checked.substitute p.admissible

theorem agrees {q : Plan 0} {b : Term 0} (h : YutaCheck.check k .nil p.entry b = .ok q) :
    Join b p.expected ∧ q = p.plan :=
  let e := (YutaCheck.sound h).unique p.sound
  ⟨e.1,e.2.2⟩

theorem dependency (i j : Fin n)
    (h : (mentions (p.table i).source j || mentions (lookup x.contract i) j) = true) :
    i < j ∧ (p.table i).pins j = some (p.table j).stamp :=
  let v := p.audited.visible i j h
  ⟨p.audited.ordered i j v,p.audited.current i j v⟩

/-- Transitive dependency over all declared pins, including conservative ones. -/
inductive Depends (ds : Table n) : Fin n → Fin n → Prop where
  | edge : ((ds i).pins j).isSome = true → Depends ds i j
  | chain : Depends ds i j → Depends ds j k → Depends ds i k

theorem ordered {i j : Fin n} (d : Depends p.table i j) : i < j := by
  induction d with
  | edge h => exact p.audited.ordered _ _ h
  | chain _ _ l r => exact Fin.lt_trans l r

theorem acyclic (i : Fin n) : ¬ Depends p.table i i :=
  fun d => (Nat.lt_irrefl i.val) (p.ordered d)

theorem disjoint {i j : Fin n} {k : Key} (ne : i ≠ j)
    (a : key alloc p.table i = some k) (b : key alloc p.table j = some k) : False :=
  ne (p.audited.unique i j (by rw [a]; rfl) (a.trans b.symm))

end Product
end YutaLink
