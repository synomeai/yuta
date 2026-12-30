import LastUse

/-! Local model of the last write. Private scratch stores are allowed, and
the old destination can be read through any alias up to the final step.
The result of a forwarding branch has no destination write. -/
namespace AutoRegion.TailDPS
open Regions UK2 OneContext YutaUsage

-- Extract the budget of a chosen parameter directly, without a numbered
-- allocation site or a Reuse record. This is a policy, not an alias proof.
theorem binder {d s t i} (cert : Certified d s t)
    (mode : (params t)[i]? = some (.pass .linear)) :
    ∃ ctx u, Admit d ctx true (coreBody t) u ∧
      (u ((params t).length-1-i)).get 1 = .once := by
  have b := exactParams t cert
  obtain ⟨_,ad⟩ := cert
  obtain ⟨ctx,u,body,_,fits⟩ := b.bodyFits ad
  exact ⟨ctx,u,body,LinearMemory.single (fits _ _ mode)⟩

-- The destination is reserved for this activation. A nested call may
-- write to another private box. 'done' has no continuation.
inductive Body (dst : Ref) where
  | done (node : Node)
  | load (p : Ref) (next : Option Node → Body dst)
  | store (p : Ref) (node : Node) (other : p ≠ dst) (next : Body dst)

inductive Event where
  | load (p : Ref)
  | store (p : Ref)

variable {h : Heap} {dst fresh p : Ref} {n : Node}

-- Direct stores versus a by-value return followed by a single store.
def run (to : Ref) (h : Heap) : Body dst → List Event × Heap
  | .done value => ([.store to], add h to value)
  | .load q k =>
    let r := run to h (k (h q))
    (.load q :: r.1,r.2)
  | .store q v _ k =>
    let r := run to (add h q v) k
    (.store q :: r.1,r.2)

structure Pending where
  log : List Event
  heap : Heap
  value : Node

def prepare (h : Heap) : Body dst → Pending
  | .done v => ⟨[],h,v⟩
  | .load q k =>
    let r := prepare h (k (h q))
    {r with log := .load q :: r.log}
  | .store q v _ k =>
    let r := prepare (add h q v) k
    {r with log := .store q :: r.log}

theorem lastWrite (b : Body dst) (h : Heap) :
    let r := prepare h b
    Event.store dst ∉ r.log ∧ r.heap dst = h dst ∧
      ∀ to, run to h b = (r.log ++ [.store to], add r.heap to r.value) := by
  induction b generalizing h with
  | done => exact ⟨by simp [prepare],rfl,fun _ => rfl⟩
  | load q k ih =>
    obtain ⟨avoid,same,runEq⟩ := ih (h q) h
    exact ⟨by simp [prepare,avoid],same,fun to => by simp [prepare,run,runEq]⟩
  | store q v ne k ih =>
    obtain ⟨avoid,same,runEq⟩ := ih (add h q v)
    exact ⟨by simp [prepare,avoid,Ne.symm ne],by simpa [prepare,add,Ne.symm ne] using same,
      fun to => by simp [prepare,run,runEq]⟩

-- A live graph must stay in the permitted set. Dead cells need not be
-- well formed after a reset. The proof uses no global depth invariant.
def Inside (h : Heap) (p : Ref) (allow : Ref → Prop) :=
  ∀ q, Reach h p q → allow q

def Children (h : Heap) (n : Node) (allow : Ref → Prop) :=
  ∀ p ∈ n.edges, Inside h p allow

theorem byValue (safe : Children h n (fun q => q ≠ dst ∧ q ≠ fresh))
    (path : List Nat) :
    read (add h dst n) dst path = read (add h fresh n) fresh path := by
  have a : add h dst n dst = some n := by simp [add]
  have b : add h fresh n fresh = some n := by simp [add]
  cases path with
  | nil => simp [Regions.read,a,b]
  | cons i rest =>
    cases e : n.edges[i]? with
    | none => simp [Regions.read,a,b,e]
    | some q =>
      have c := safe q (List.mem_of_getElem? e)
      have left : read (add h dst n) q rest = read h q rest :=
        unchanged (fun r path => by simp [add,(c r path).1]) rest
      have right : read (add h fresh n) q rest = read h q rest :=
        unchanged (fun r path => by simp [add,(c r path).2]) rest
      simp [Regions.read,a,b,e,left,right]

theorem equivalent (b : Body dst)
    (safe : Children (prepare h b).heap (prepare h b).value
      (fun q => q ≠ dst ∧ q ≠ fresh))
    (caller : Inside (prepare h b).heap p (fun q => q ≠ dst ∧ q ≠ fresh))
    (path : List Nat) :
    read (run dst h b).2 dst path = read (run fresh h b).2 fresh path ∧
    read (run dst h b).2 p path = read (run fresh h b).2 p path := by
  rw [(lastWrite b h).2.2 dst,(lastWrite b h).2.2 fresh]
  refine ⟨byValue safe path,?_⟩
  refine Eq.trans (b := read (prepare h b).heap p path) ?_ ?_
  · exact unchanged (fun r sub => by simp [add,(caller r sub).1]) path
  · exact (unchanged (fun r sub => by simp [add,(caller r sub).2]) path).symm

-- Some i = parameter i. None = all recursive results of this activation.
-- These are dependency keys, not allocation sites. The relation "source"
-- maps a key to a set of reachable cells, not just a single root.
abbrev Key := Option Nat
abbrev Sources := Key → Ref → Prop

def Supports (h : Heap) (out : Ref → Prop) (source : Sources)
    (p : Ref) (deps : List Key) :=
  ∀ q, Reach h p q → out q ∨ ∃ k ∈ deps, source k q

variable {out : Ref → Prop} {source : Sources} {deps : List Key}

theorem argument {i : Nat} (input : ∀ q, Reach h p q → source (some i) q) :
    Supports h out source p [some i] :=
  fun q path => Or.inr ⟨_,List.mem_cons_self,input q path⟩

theorem Supports.field (root : Supports h out source p deps)
    (cell : h p = some n) {q} (edge : q ∈ n.edges) : Supports h out source q deps :=
  fun _ path => root _ (.next cell edge path)

theorem construct (cell : h p = some n) (placed : out p)
    (fields : ∀ q ∈ n.edges, Supports h out source q deps) :
    Supports h out source p deps := by
  intro r path
  cases path with
  | here => exact .inl placed
  | next e m tail =>
    cases Option.some.inj (cell.symm.trans e)
    exact fields _ m _ tail

-- Union is used for both branches and constructor arguments.
theorem union {sets : List (List Key)} (mem : deps ∈ sets)
    (one : Supports h out source p deps) : Supports h out source p sets.flatten := by
  intro r path
  rcases one r path with a|⟨k,m,b⟩
  · exact .inl a
  · exact .inr ⟨k,List.mem_flatten.mpr ⟨deps,mem,m⟩,b⟩

variable {label : Ref → Nat} {id : Nat} {inputs : Nat → Ref} {keep : List Nat}

-- No condition on arguments dropped by the callee.
theorem call (summary : ReturnsFrom h label p id inputs keep)
    (placed : ∀ q, label q = id → out q)
    (args : Nat → List Key) (valid : ∀ i ∈ keep, Supports h out source (inputs i) (args i)) :
    Supports h out source p (keep.flatMap args) := by
  intro q path
  rcases summary q path with fresh|⟨i,mi,sub⟩
  · exact .inl (placed _ fresh)
  · rcases valid i mi q sub with a|⟨k,m,b⟩
    · exact .inl a
    · exact .inr ⟨k,List.mem_flatMap.mpr ⟨i,mi,m⟩,b⟩

-- Each recursive descent may allocate different cells. They share a key,
-- and may forward any original argument. No per-descent numbering.
theorem recursive (summary : ReturnsFrom h label p id inputs keep)
    (group : ∀ q, label q = id → source none q)
    (args : ∀ i ∈ keep, ∀ q, Reach h (inputs i) q → source (some i) q) :
    Supports h out source p (none :: keep.map some) := by
  intro q path
  rcases summary q path with eq|⟨i,m,sub⟩
  · exact .inr ⟨none,List.mem_cons_self,group q eq⟩
  · exact .inr ⟨some i,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,m,rfl⟩),args i m q sub⟩

-- A candidate box itself goes in the output arena, even though its input
-- contents are dropped. None matches no destination, including when absent.
def toOutput (deps : List Key) (dstArg : Option Nat) (key : Key) : Bool :=
  deps.contains key || (key.isSome && key == dstArg)

theorem recBit (dstArg : Option Nat) :
    toOutput deps dstArg none = true ↔ none ∈ deps := by simp [toOutput]

theorem Supports.place {allow : Ref → Prop} (ok : Supports h out source p deps)
    (dstArg : Option Nat) (output : ∀ q, out q → allow q)
    (inputsSafe : ∀ k, toOutput deps dstArg k = true → ∀ q, source k q → allow q) :
    Inside h p allow := by
  intro q path
  rcases ok q path with fresh|⟨k,m,origin⟩
  · exact output q fresh
  · exact inputsSafe k (by simp [toOutput,m]) q origin

-- The scratch arena can immediately be overwritten, not just freed.
theorem reset {survives : Ref → Prop} (ok : Supports h out source p deps)
    (dstArg : Option Nat) (output : ∀ q, out q → survives q)
    (kept : ∀ k, toOutput deps dstArg k = true → ∀ q, source k q → survives q)
    {later : Heap} (same : ∀ q, survives q → later q = h q) (path : List Nat) :
    read later p path = read h p path :=
  unchanged (fun q reach => same q (ok.place dstArg output kept q reach)) path

-- At the last write only surviving dependencies matter. An unretained
-- sibling is allowed to have referred to dst while computing the payload.
theorem tailChildren {i : Nat} (drop : some i ∉ deps)
    (results : ∀ q ∈ n.edges, Supports h out source q deps)
    (privateOutput : ∀ q, out q → q ≠ dst ∧ q ≠ fresh)
    (others : ∀ k ∈ deps, k ≠ some i → ∀ q, source k q → q ≠ dst ∧ q ≠ fresh) :
    Children h n (fun q => q ≠ dst ∧ q ≠ fresh) := by
  intro p m q path
  rcases results p m q path with a|⟨k,mem,b⟩
  · exact privateOutput q a
  · exact others k mem (fun e => drop (e ▸ mem)) q b

-- The same group rule applies to local scrutinees. The bit is the union
-- of their demands. If any one survives, the whole group stays in out.
theorem groupBit (sets : List (List Key)) (target : Option Nat) :
    toOutput sets.flatten target none = true ↔ ∃ ks ∈ sets, none ∈ ks := by
  rw [recBit,List.mem_flatten]

theorem grouped (member : ∀ q, Reach h p q → source none q) :
    Supports h out source p [none] :=
  fun q path => .inr ⟨none,List.mem_cons_self,member q path⟩

-- A single interface for the guarded final write. Exact use is obtained
-- from the checked binder. Address safety comes from the output and frame
-- conditions, not from exact use. No proof about the last load is required.
theorem checkedCommit {d s t i} (cert : Certified d s t)
    (mode : (params t)[i]? = some (.pass .linear)) (drop : some i ∉ deps)
    (b : Body dst) (reserved : Present h dst) (empty : (prepare h b).heap fresh = none)
    (fields : ∀ q ∈ (prepare h b).value.edges,
      Supports (prepare h b).heap out source q deps)
    (built : ∀ q, out q → q ≠ dst ∧ q ≠ fresh)
    (kept : ∀ k ∈ deps, k ≠ some i → ∀ q, source k q → q ≠ dst ∧ q ≠ fresh)
    (caller : Inside (prepare h b).heap p (fun q => q ≠ dst ∧ q ≠ fresh)) :
    (∃ ctx u, Admit d ctx true (coreBody t) u ∧
      (u ((params t).length-1-i)).get 1 = .once) ∧
    dst ≠ fresh ∧
    (∃ prefixEvents, Event.store dst ∉ prefixEvents ∧
      (run dst h b).1 = prefixEvents ++ [.store dst]) ∧
    ∀ path, read (run dst h b).2 dst path = read (run fresh h b).2 fresh path ∧
      read (run dst h b).2 p path = read (run fresh h b).2 p path := by
  obtain ⟨noWrite,same,exec⟩ := lastWrite b h
  refine ⟨binder cert mode,?_,⟨_,noWrite,by rw [exec]⟩,
    equivalent b (tailChildren drop fields built kept) caller⟩
  intro e
  subst fresh
  obtain ⟨v,present⟩ := reserved
  rw [same,present] at empty
  contradiction

#print axioms checkedCommit
#print axioms groupBit

-- Abstract tail exits. A forwarding arm simply returns an existing pointer.
-- builds is a universal condition, even when only one arm is taken.
inductive Exit (dst : Ref) where
  | build (code : Body dst)
  | forward (p : Ref)

def builds : Exit dst → Bool
  | .build _ => true
  | .forward _ => false

def exitRun (h : Heap) : Exit dst → List Event × Heap × Ref
  | .build code =>
    let x := run dst h code
    (x.1,x.2,dst)
  | .forward q => ([],h,q)

theorem allBranches {arms : List (Exit dst)} (all : arms.all builds = true)
    {taken : Exit dst} (selected : taken ∈ arms) :
    (exitRun h taken).2.2 = dst ∧
      ∃ events, Event.store dst ∉ events ∧ (exitRun h taken).1 = events ++ [.store dst] := by
  have yes := List.all_eq_true.mp all taken selected
  cases taken with
  | forward => contradiction
  | build code =>
    obtain ⟨avoid,_,exec⟩ := lastWrite code h
    exact ⟨rfl,_,avoid,by simp [exitRun,exec]⟩

-- A test-only scrutinee and a retained projection cannot be placed
-- precisely using the same Boolean destination for both.
example : toOutput [none] none none = true ∧ toOutput [] none none = false := by decide
example : ([Exit.forward (dst := parent) child,.build (.done ⟨1,[]⟩)]).all builds = false :=
  by decide
#print axioms allBranches

-- The body can read the old destination as its very last operation.
private def copyTag (d : Ref) : Body d :=
  .load d fun old => .done ⟨((old.map Node.value).getD 0)+1,[]⟩
example : read (run parent (add (fun _ => none) parent ⟨8,[]⟩) (copyTag parent)).2 parent [] =
    some 9 := by decide
-- Tail position cannot justify putting a back-pointer in the new node.
private def old := add (fun _ => none) parent ⟨8,[]⟩
example : read (add old parent ⟨9,[parent]⟩) parent [0] ≠
    read (add old child ⟨9,[parent]⟩) child [0] := by decide
example : toOutput [] none none = false ∧ toOutput [none] none none = true ∧
    toOutput [] (some 1) (some 1) = true := by decide

#print axioms call
#print axioms recursive
#print axioms recBit
#print axioms reset
#print axioms tailChildren
#print axioms binder
#print axioms lastWrite
#print axioms equivalent
end AutoRegion.TailDPS
