import Owned
import Weave

/-! The structured target keeps the usage-aware erasure and the expanded
expression from one visit. Scheduling and sequential lowering are delayed. -/
namespace DerivationIR
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Schedule Weave
open YutaUsage (Grant)

variable {d : Surface.Kernel} {x a : Expr} {D : Fams}

open Fused.Algebra (structured)

structure IR (d : Surface.Kernel) (x a : Expr) where
  result : Fused.Emitted structured
  hit : Fused.compileFor structured d x a = some result

def compile (d : Surface.Kernel) (x a : Expr) : Option (IR d x a) :=
  match h : Fused.compileFor structured d x a with
  | none => none
  | some o => some ⟨o,h⟩

def IR.tree (r : IR d x a) : Tree := r.result.payload

theorem IR.valid (r : IR d x a) :
    Whole d.module.items ∧ d.accepts x a = true ∧ Fused.ValidFor structured d x a r.result := Fused.certifiedFor r.hit

theorem IR.paid (r : IR d x a) :
    ∃ u, Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d x) u ∧
      Paid (Param.flat d.fams.sig) [] (Generate.Entry d x) r.tree u := by
  obtain ⟨u,z,sp,p,eq⟩ := Fused.ValidFor.paid r.valid.2.2 r.valid.1
  rw [Fused.Algebra.identity] at eq
  have same : z = r.tree := eq
  exact ⟨u,sp,same ▸ p⟩

-- Every backend agrees with interpreting this exact tree. Only the proof
-- uses a fold, including for the ordinary tree-free machine backend.
theorem interpret (r : IR d x a) (alg : Fused.Algebra) :
    ∃ o, Fused.compileFor alg d x a = some o ∧
      o.payload = alg.finish (alg.eval r.tree) ∧
      o.usage.den = r.result.usage.den ∧
      (∀ k, o.compute k = r.result.compute k) ∧
      o.normalize () = r.result.normalize () ∧ o.order () = r.result.order () := by
  obtain ⟨whole,ok,c⟩ := r.valid
  have h := Fused.specFor alg d x a
  cases e : Fused.compileFor alg d x a <;> rw [e] at h
  · exact (h ⟨whole,ok⟩).elim
  · obtain ⟨_,_,cert⟩ := h
    obtain ⟨_,_,paid⟩ := r.paid
    have sn := d.log.tabled.table.2.ready.strong
      (d.module.eq ▸ d.module.known : Known d.fams (scope d.module.items)).formed c.inferred
    exact ⟨_,rfl,(cert.code (by rw [wholeCtx whole]; exact paid.tree)).symm,
      Fused.targetUsage e c.checked.admit,fun k => (cert.bounds k).trans (c.bounds k).symm,
      (cert.normal sn).trans (c.normal sn).symm,cert.schedule.trans c.schedule.symm⟩

-- Compute a structured IR and another backend together, with the tree
-- certifying the other component even when that backend is supplied later.
theorem product (alg : Fused.Algebra) {o : Fused.Emitted (structured.product alg)}
    (hit : Fused.compileFor (structured.product alg) d x a = some o) :
    ∃ t : Tree, o.payload = (t,alg.finish (alg.eval t)) ∧
      ∃ u, Param.Spends (Param.flat d.fams.sig) [] (Generate.Entry d x) u ∧
        Paid (Param.flat d.fams.sig) [] (Generate.Entry d x) t u := by
  obtain ⟨whole,_,c⟩ := Fused.certifiedFor hit
  obtain ⟨u,t,sp,p,eq⟩ := Fused.ValidFor.paid c whole
  rw [Fused.Algebra.product_eval,Fused.Algebra.identity] at eq
  exact ⟨t,eq.symm,u,sp,p⟩

theorem projects (d : Surface.Kernel) (x a : Expr) :
    (compile d x a).isSome = (Fused.compile d x a).isSome := by
  have same : (Fused.compileFor structured d x a).isSome = (Fused.compile d x a).isSome :=
    Bool.eq_iff_iff.mpr ((Fused.acceptedFor structured d x a).trans
      (Fused.acceptedFor .machine d x a).symm)
  rw [← same]
  unfold compile
  split <;> rename_i e <;> simp [e]

theorem IR.reference (r : IR d x a) : ∃ o, Fused.compile d x a = some o := by
  obtain ⟨o,h,_⟩ := interpret r Fused.Algebra.machine
  exact ⟨o,h⟩

noncomputable def IR.output (r : IR d x a) := r.reference.choose
theorem IR.accepted (r : IR d x a) : Fused.compile d x a = some r.output :=
  r.reference.choose_spec

def IR.compute (r : IR d x a) := r.result.compute
def IR.normalize (r : IR d x a) := r.result.normalize ()
def IR.run (r : IR d x a) := RegionRun.evaluate r.tree.lower.program

theorem serial (r : IR d x a) : r.tree.lower.program = r.output.program := by
  obtain ⟨whole,_,cert⟩ := Fused.certified r.accepted
  obtain ⟨_,_,p⟩ := r.paid
  have eq := cert.code (z := r.tree) (by rw [wholeCtx whole]; exact p.tree)
  rw [Fused.Algebra.lower] at eq
  exact eq

theorem projections (r : IR d x a) :
    (∀ k, r.compute k = r.output.compute k) ∧
    r.normalize = r.output.normalize () ∧
    r.run = r.output.runOwned ∧
    ∃ s v, Fused.OwnedResult d x a r.output s v ∧ ∃ n, ∀ k ≥ n, r.run k = some (s,v) := by
  have c := (Fused.certified r.accepted).2.2
  have eq : r.run = r.output.runOwned := by unfold IR.run; rw [serial]; rfl
  rw [eq]
  have h := r.valid.2.2
  have sn := Fused.strongOf r.accepted
  exact ⟨fun k => (h.bounds k).trans (c.bounds k).symm,
    (h.normal sn).trans (c.normal sn).symm,rfl,(Fused.owned r.accepted).2⟩

-- A skipped field keeps its logical position and executes zero instructions.
def one (t : Option Tree) := program (match t with
  | none => .nil
  | some z => .cons z .nil)

def scatter (go : Tree → List Program) : List Grant → Trees → List Program
  | [],_ => []
  | m::ms,ts =>
    if m.live then match ts with
      | .nil => []
      | .cons t rest => go t ++ scatter go ms rest
    else one none :: scatter go ms ts

def splitAt : Nat → Tree → List Program
  | 0,t => [one (some t)]
  | n+1,.pair b c ts => scatter (splitAt n) [b,c] ts
  | n+1,.node k i ms ts => if ms.isEmpty then [one (some (.node k i ms ts))] else scatter (splitAt n) ms ts
  | _+1,t => [one (some t)]

def leaf (j : Job) := one j.code

def Realizes (D : Fams) (xs : List Expr) (ps : List Program) :=
  ∃ js f, Plan D xs js f ∧ ps = js.map leaf

theorem single {j : Job} (ok : Ready D j) : Realizes D [j.term] [leaf j] :=
  ⟨[j],id,leaves (by simpa using ok),rfl⟩

theorem beside {xs ys l r} (a : Realizes D xs l) (b : Realizes D ys r) :
    Realizes D (xs ++ ys) (l ++ r) := by
  obtain ⟨_,_,p,rfl⟩ := a
  obtain ⟨_,_,q,rfl⟩ := b
  exact ⟨_,_,p.beside q,List.map_append.symm⟩

theorem group {go : Tree → List Program}
    (ih : ∀ j : Job, Ready D j → ∀ t, j.code = some t → Realizes D [j.term] (go t))
    (js : List Job) (ok : ∀ j ∈ js, Ready D j) :
    Realizes D (js.map Job.term) (scatter go (js.map Job.mode) (trees js)) := by
  induction js with
  | nil => exact ⟨[],id,leaves (by simp),rfl⟩
  | cons j js rec =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp ok
    have rest := rec tail
    rcases j with ⟨m,x,_|t,u⟩
    · have off : m.live = false := h.1
      simpa [trees,scatter,off,leaf] using beside (single h) rest
    · have on : m.live = true := h.1.1
      simpa [trees,scatter,on] using beside (ih _ h t rfl) rest

theorem childrenOf {go : Tree → List Program} {ms xs ts u}
    (ih : ∀ j : Job, Ready D j → ∀ t, j.code = some t → Realizes D [j.term] (go t))
    (p : PaidArgs (Param.flat D.sig) [] ms xs ts u)
    (ck : ∀ x ∈ xs, Checked D x) : Realizes D xs (scatter go ms ts) := by
  obtain ⟨js,rfl,rfl,rfl,_,ok⟩ := extract p
  exact group ih js fun j m => ⟨ok j m,ck _ (List.mem_map_of_mem m)⟩

theorem sound (n : Nat) (j : Job) (ok : Ready D j) (t : Tree) (eq : j.code = some t) :
    Realizes D [j.term] (splitAt n t) := by
  induction n generalizing j t with
  | zero => simpa [leaf,eq,splitAt] using single ok
  | succ n ih =>
    rcases j with ⟨m,x,c,u⟩
    change c = some t at eq
    subst c
    have base := single ok
    obtain ⟨⟨on,p⟩,ck⟩ := ok
    cases p with
    | pack _ args =>
      obtain ⟨_,_,_,_,_,_,jx,jy⟩ := Param.packNeeds ck.has
      obtain ⟨js,f,q,h⟩ := childrenOf ih args (by
        cases ck.shown with
        | pack _ _ sx sy _ _ =>
          intro z mem
          simp at mem
          rcases mem with rfl|rfl
          · exact ⟨⟨_,jx⟩,sx⟩
          · exact ⟨⟨_,jy⟩,sy⟩)
      exact ⟨_,_,q.pair,h⟩
    | intro key tag args =>
      obtain ⟨_,_,_,_,typed,_⟩ := ck.has.choose_spec.form
      obtain ⟨js,f,q,h⟩ := childrenOf ih args (by
        cases ck.shown with
        | intro _ _ sh _ _ => exact fun z m => ⟨Param.instHas typed _ m,sh _ m⟩)
      rw [splitAt]
      split
      · exact base
      · exact ⟨_,_,q.node _ _,h⟩
    | _ => exact base

-- The executable projection uses no Job, proof search or length oracle.
def code (ps : List Program) (i : Nat) : Program := ps[i]?.getD ⟨[],[]⟩

theorem lane_eq (tab : Tabled D) {j : Job} (h : Ready D j) :
    lane tab j h = leaf j := by
  have pay := assemble (js := [j]) (d := Param.flat D.sig) (g := []) (by simpa using h.1)
  simp only [List.map_cons,List.map_nil] at pay
  unfold lane
  rw [emit_eq tab pay]
  rcases j with ⟨_,_,_|t,_⟩ <;> rfl

theorem lanes_eq {js xs f ps} (tab : Tabled D) (q : Plan D xs js f)
    (h : ps = js.map leaf) :
    programs tab q = fun i : Fin js.length => code ps i.val := by
  funext i
  rw [programs,lane_eq,h,code,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

-- Interleave local addresses by lane. The payload keeps local pointers,
-- so translating a field always uses the lane of its parent.
variable {n : Nat}
def address (i : Fin n) (k : Nat) := i.val + n * k

def read (pool : Fin n → Option Weave.State) (p : Nat) : Option Arena.Row := do
  if h : p % n < n then
    let s ← pool ⟨p % n,h⟩
    Pop.get s.store.rows (p / n)
  else none

theorem decode (i : Fin n) (k : Nat) :
    address i k % n = i.val ∧ address i k / n = k := by
  have pos := Nat.zero_lt_of_lt i.isLt
  simp [address,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos,
    Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt]

theorem disjoint (i j : Fin n) (k l : Nat) :
    address i k = address j l ↔ i = j ∧ k = l := by
  constructor
  · intro h
    have r := decode i k
    rw [h,(decode j l).1,(decode j l).2] at r
    exact ⟨Fin.ext r.1.symm,r.2.symm⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem read_eq {pool : Fin n → Option Weave.State} {i : Fin n} {s : Weave.State}
    (hit : pool i = some s) (k : Nat) :
    read pool (address i k) = Pop.get s.store.rows k := by
  simp [read,(decode i k).1,(decode i k).2,i.isLt,hit]

def Placed (pool : Fin n → Option Weave.State) :=
  ∀ i, ∃ c s h l, pool i = some (Pop.frame s c) ∧
    Owner.Tracks s h l ∧ Live.Sound c s ∧
    (∀ k, (read pool (address i k)).isSome ↔ ∃ g, l k = some g) ∧
    ∀ k, Live.Visible c k → ∃ row, read pool (address i k) = some row ∧
      c.history[k]? = some row ∧ Live.Holds (Live.Visible c) row.2

theorem placed {pool : Fin n → Option Weave.State}
    (ok : ∀ i, ∃ s, pool i = some s ∧ Healthy s) : Placed pool := by
  intro i
  obtain ⟨_,hit,c,s,_,_,_,rfl,_,live,⟨h,l,track⟩,_⟩ := ok i
  refine ⟨c,s,h,l,hit,track,live,?_,?_⟩
  · intro k
    rw [read_eq hit,← track.2 k]
    exact Option.isSome_iff_exists
  · intro k seen
    rw [read_eq hit]
    exact (Live.exactGuard live).lookup k seen

-- A single generation ledger for the whole physical view, even for no lanes.
-- The ghost heap uses exactly the same inverse as read.
open Research.Ownership in
theorem ledger {pool : Fin n → Option Weave.State} (ok : Placed pool) :
    ∃ heap rights, Research.Ownership.Valid heap rights noneHeld ∧
      (∀ p, (read pool p).isSome ↔ ∃ g, rights p = some g) ∧
      ∀ i : Fin n, ∃ c s, pool i = some (Pop.frame s c) ∧
        Owner.Tracks s (fun k => heap (address i k)) (fun k => rights (address i k)) := by
  have localOk (i : Fin n) : ∃ h : Owner.Memory, ∃ c s, pool i = some (Pop.frame s c) ∧
      Owner.Tracks s h (active h) ∧
      ∀ k, (read pool (address i k)).isSome ↔ ∃ g, active h k = some g := by
    obtain ⟨c,s,h,l,hit,t,_,eq,_⟩ := ok i
    cases Owner.same t
    exact ⟨h,c,s,hit,t,eq⟩
  let hs := fun i => (localOk i).choose
  let heap : Owner.Memory := fun p =>
    if h : p % n < n then hs ⟨p % n,h⟩ (p / n) else ⟨0,none⟩
  have back (i : Fin n) (k : Nat) : heap (address i k) = hs i k := by
    simp [heap,(decode i k).1,(decode i k).2,i.isLt]
  refine ⟨heap,active heap,fun _ => .inr ⟨rfl,rfl⟩,?_,?_⟩
  · intro p
    by_cases h : p % n < n
    · let i : Fin n := ⟨p % n,h⟩
      obtain ⟨_,_,_,_,eq⟩ := (localOk i).choose_spec
      have e : address i (p / n) = p := Nat.mod_add_div p n
      have fact := eq (p / n)
      rw [e] at fact
      simpa only [active,heap,dite_eq_left h,hs,i] using fact
    · simp [read,h,heap,active]
  · intro i
    obtain ⟨c,s,hit,t,_⟩ := (localOk i).choose_spec
    refine ⟨c,s,hit,?_⟩
    change Owner.Tracks s (fun k => heap (address i k)) (active (fun k => heap (address i k)))
    rw [show (fun k => heap (address i k)) = hs i from funext (back i)]
    exact t

def IR.plan (r : IR d x a) (depth : Nat) := splitAt depth r.tree

-- Any order respecting each lane's local clock. A single common result
-- family witnesses all schedules, including ownership at every prefix.
theorem parallel (r : IR d x a) (depth : Nat) :
    let ps := r.plan depth
    ∃ js f, Plan d.fams [Generate.Entry d x] js f ∧ ps = js.map leaf ∧
      ∃ len out, ∃ ys : Fin js.length → Expr,
        let cut := Live.retire d.fams.sig
        let p := fun i : Fin js.length => code ps i.val
        (∃ w : List (Event len), Linear w) ∧ Guarantee cut p len out ∧
        (∀ u v : List (Event len), Linear (u ++ v) → Placed (play cut p u)) ∧
        (∀ i : Fin js.length, Weave.Represents d.fams.sig js[i] (out i) (ys i)) ∧
        ∃ y, f (List.ofFn ys) = [y] ∧ Star (Generate.Entry d x) y ∧
          Star y r.normalize := by
  rw [(projections r).2.1]
  obtain ⟨whole,ok,_⟩ := Fused.certified r.accepted
  obtain ⟨u,_,pay⟩ := r.paid
  have rootOK : Ready d.fams ⟨linear,Generate.Entry d x,some r.tree,u⟩ :=
    ⟨⟨rfl,pay⟩,(Generate.atCut ok whole .refl).1⟩
  obtain ⟨js,f,q,eq⟩ := sound depth _ rootOK r.tree rfl
  obtain ⟨len,out,ys,g,rep,back⟩ := Weave.checked r.accepted .refl q
  rw [lanes_eq d.log.tabled q eq] at g
  refine ⟨js,f,q,eq,len,out,ys,⟨_,existsLinear len⟩,g,?_,rep,back⟩
  intro u v order
  apply placed
  intro i
  obtain ⟨s,hit,h,_⟩ := (g _ order).2 u v rfl i
  exact ⟨s,hit,h⟩

-- The public runner is indexed only by the number of emitted programs.
-- No proof-only job, expression or evaluation length appears in its inputs.
def launch (sig : Param.Sig) (ps : List Program) (ids : List (Fin ps.length)) :=
  drive (Live.retire sig) (fun i : Fin ps.length => code ps i.val) ids

def SafePool (sig : Param.Sig) (ps : List Program) (width : Nat) :=
  ∃ len : Fin width → Nat, ∃ out : Fin width → Weave.State,
    (∃ w : List (Event len), Linear w) ∧
    ∀ u v : List (Event len), Linear (u ++ v) →
      let p := fun i : Fin width => code ps i.val
      let cut := Live.retire sig
      play cut p (u ++ v) = (fun i => some (out i)) ∧ Placed (play cut p u)

theorem execute (r : IR d x a) (depth : Nat) :
    let ps := r.plan depth
    ∃ len : Fin ps.length → Nat, ∃ out : Fin ps.length → Weave.State,
      (∃ w : List (Event len), Linear w) ∧
      ∀ u v : List (Event len), Linear (u ++ v) →
        launch d.fams.sig ps ((u ++ v).map Sigma.fst) = (fun i => some (out i)) ∧
        Placed (launch d.fams.sig ps (u.map Sigma.fst)) := by
  obtain ⟨js,_,_,eq,len,out,_,possible,g,located,_⟩ := parallel r depth
  have h : SafePool d.fams.sig (r.plan depth) js.length :=
    ⟨len,out,possible,fun u v ord => ⟨(g _ ord).1,located u v ord⟩⟩
  have size : (r.plan depth).length = js.length := by rw [eq,List.length_map]
  rw [← size] at h
  exact h

#print axioms execute
#print axioms product
#print axioms interpret
#print axioms projects
#print axioms projections
#print axioms ledger
#print axioms parallel
#print axioms serial
#print axioms disjoint
end DerivationIR
