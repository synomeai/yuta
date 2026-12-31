import Partition
import Transfer
import Returning
import CommonStep

/-! Execute Transfer's local actions alone, without a prefix cutoff. -/
namespace Arena.RegionRun
open Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live Arena.Flow
open Arena.Transfer (Bits State atState Allowed Unique action applyAction CleanAt)
open Arena.Partition (Exact Parts)
variable {share : Nat → Prop} {f : Nat → List Nat} {c d e : Config}
  {s t : Store} {past : List Nat} {b : Bits} {w : World} {p : Program}

def step (bs : Blocks) (st : Arena.Frame Transfer.State) : Option (Arena.Frame Transfer.State) := do
  let g ← CommonStep.Machine.step sparse bs ⟨st.store.1,st.stack,st.code⟩
  return ⟨applyAction (action st.code st.stack g.store) g.store st.store.2,g.stack,g.code⟩

def loop (bs : Blocks) (st : Arena.Frame Transfer.State) : Nat → Option (Arena.Frame Transfer.State)
  | 0 => some st
  | n+1 => if st.code.isEmpty then some st else do loop bs (← step bs st) n

def evaluate (p : Program) (n : Nat) : Option (Store × Value) := do
  let ⟨(s,_),[x],[]⟩ ← loop p.blocks ⟨(⟨0,[]⟩,[]),[],p.entry⟩ n | none
  return (s,x.val)

def execute (d : Surface.Kernel) (t ty : UK2.Expr) (n : Nat) (depth := 0) := do
  let p ← Returning.compile d t ty depth
  RegionRun.evaluate p n

-- Old debts stay absent. A push cannot reissue an earlier logical key.
theorem advance {a : History} {bs : Blocks}
    (r : Rule bs c d) (law : Law share a f) (pre : d.history <+: a)
    (slots : SlotsOK share c.stack) (q : Exact share f c s past)
    (ok : Sound c s) (change : t = s ∨ ∃ x, t = push s x)
    (post : Sound d t) (clean : CleanAt c) (auth : Allowed share b)
    (ef : Transfer.Effect share b d.stack t (action c.code c.stack t)) :
    Exact share f d (applyAction (action c.code c.stack t) t b).1
      (past ++ spend share f c) := by
  refine ⟨balanceStep law r slots pre q.1,?_⟩
  intro i mem
  rcases List.mem_append.mp mem with old | now
  · have absent : ¬ Has t i := by
      rcases change with rfl | ⟨x,rfl⟩
      · exact q.2 i old
      have lt := List.mem_range.mp (List.mem_filter.mp
        (q.1.mem_iff.mp (List.mem_append.mpr (.inl old)))).1
      rw [← (exactGuard ok).size] at lt
      simpa [Has,push,Pop.get,Nat.ne_of_gt lt] using q.2 i old
    unfold applyAction
    split
    · split
      · exact absent
      · exact fun h => absent ((hasAfter (exactGuard post).sorted).mp h).2
    · exact absent
  · exact ((Transfer.exactSpend clean r slots law auth post ef).mp now).2.2

-- A certificate for every actual step, including the final state.
inductive Run (share : Nat → Prop) (f : Nat → List Nat) (bs : Blocks) :
    Config → Store → Bits → Config → Store → Prop where
  | done {c : Config} {s : Store} {b : Bits} : Parts share f c s → Run share f bs c s b c s
  | next {c d e : Config} {s t last : Store} {b marks : Bits} :
      Sound c s → OwnedStore s → Parts share f c s →
      Rule bs c d → step bs (atState s b c) = some (atState t marks d) →
      Run share f bs d t marks e last → Run share f bs c s b e last

theorem complete (rec : Records share p w e.history) (q : Path share p.blocks c e)
    (slots : SlotsOK share c.stack) (ok : Valid c) (cov : Sound c s) (owned : OwnedStore s)
    (law : Law share e.history f) (clean : CleanAt c)
    (h : Unique b c.stack s) (auth : Allowed share b) (inv : Exact share f c s past) (stop : e.code = []) :
    ∃ n t marks, Sound e t ∧ OwnedStore t ∧ Run share f p.blocks c s b e t ∧ ∀ m ≥ n,
      loop p.blocks (atState s b c) m = some (atState t marks e) := by
  have part := Partition.parts inv law ok q.grows cov
  induction q generalizing s b past with
  | nil =>
    refine ⟨0,s,b,cov,owned,.done part,fun m _ => ?_⟩
    cases m <;> simp [loop,atState,stop]
  | @cons c d e r valid rest ih =>
    obtain ⟨t,change,g,post⟩ := Live.advance r cov
    have ef := Transfer.project rec r rest.grows ok slots cov h change g post
    have good := preserve r ok
    have nextOwn := owned.advance (exactGuard cov).sorted change
    let u := applyAction (action c.code c.stack t) t b
    obtain ⟨kept,o,uniq,allowed⟩ := Transfer.safe ef auth post nextOwn

    have state := RegionRun.advance r law rest.grows slots inv cov change post clean auth ef
    obtain ⟨n,v,marks,q,own,audit,run⟩ := ih rec valid good kept o law
      (Transfer.cleanStep r clean) uniq allowed state stop
      (Partition.parts state law good rest.grows kept)
    have more : c.code.isEmpty = false := by cases r <;> rfl
    have z : step p.blocks (atState s b c) = some (atState u.1 u.2 d) := by
      unfold Pop.frame at g
      simp [step,atState,CommonStep.Machine.step_eq,g,u]
    have cert := Run.next cov owned part r z audit
    refine ⟨n+1,v,marks,q,own,cert,fun m le => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      rw [loop,show (atState s b c).code.isEmpty = false from more]
      exact (by simpa [z] using run m (by omega))

theorem stable {p n x} (hit : evaluate p n = some x) (k : Nat) :
    evaluate p (n+k) = some x := by
  have extend {f g : Arena.Frame Transfer.State} (z : loop p.blocks f n = some g)
      (done : g.code = []) : loop p.blocks f (n+k) = some g := by
    exact Pop.extendFuel (loop p.blocks) (step p.blocks) (fun x => x.code)
      (fun _ => rfl) (fun _ _ => rfl) z done k
  unfold evaluate at *
  cases e : loop p.blocks ⟨(⟨0,[]⟩,[]),[],p.entry⟩ n with
  | none => simp [e] at hit
  | some g =>
    obtain ⟨⟨s,b⟩,xs,ops⟩ := g
    cases ops with
    | nil => rw [extend e rfl]; rw [e] at hit; exact hit
    | cons => simp [e] at hit

def Certificate (sig : Param.Sig) (p : Program) (v : Value) (s : Store) :=
  ∃ w terms ty a f,
    TypedWorld sig w terms ty ∧ Records (shareAt sig ty) p w a ∧
    Law (shareAt sig ty) a f ∧
    Run (shareAt sig ty) f p.blocks (start p) ⟨0,[]⟩ [] ⟨a,[⟨linear,v⟩],[]⟩ s

def Correct (d : Surface.Kernel) (t : UK2.Expr) (r : Tree) : Prop :=
    let p := r.lower.program
    ∃ s v w nf,
      (∃ n, ∀ m ≥ n, evaluate p m = some (s,v)) ∧
      OwnedStore s ∧
      ResultOf d.fams.sig p s v w ∧ Certificate d.fams.sig p v s ∧
      UK3.Star (Generate.Entry d t) w ∧ UK3.Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf)

-- Consume an existing typed path without rebuilding its book or footprint.
theorem fromPath {a v} (rec : Records share p w a)
    (path : Path share p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩)
    (law : Law share a f) :
    ∃ s, Sound ⟨a,[⟨linear,v⟩],[]⟩ s ∧ OwnedStore s ∧
      Run share f p.blocks (start p) ⟨0,[]⟩ [] ⟨a,[⟨linear,v⟩],[]⟩ s ∧
      ∃ n, ∀ m ≥ n, evaluate p m = some (s,v) := by
  let init : Store := ⟨0,[]⟩
  have initOk : Sound (start p) init :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Holds,start,vals]⟩
  have valid : Valid (start p) := by simp [Valid,start,Ordered,Below,vals]
  have own : OwnedStore init := Pop.OwnedStore.empty
  obtain ⟨n,s,b,cov,o,audit,done⟩ := complete (b := []) rec path (by simp [SlotsOK,start]) valid initOk own law
    (by simp [CleanAt,Transfer.Clean,start])
    (by simp [Unique,start,Transfer.weight,vals,Transfer.edges,init]) (by simp [Allowed]) (past := [])
    ⟨by simp [Balance,issued,held,vals,start],by simp⟩ rfl
  refine ⟨s,cov,o,audit,n,?_⟩
  intro m ge
  unfold evaluate
  have eq := done m ge
  simp only [atState,init,start] at eq
  rw [eq]
  rfl

theorem checked {d t ty r} (gen : Prepared d t ty r) : Correct d t r := by
  obtain ⟨a,v,w,nf,_,_,_,base,red,last,comp,tr,world,terms,τ,typed,rec,path⟩ := Arena.checkedFrom gen
  have valid : Valid (start r.lower.program) := by simp [Valid,start,Ordered,Below,vals]
  obtain ⟨f,law⟩ := derive (invariant tr valid).1 rec
  obtain ⟨s,cov,o,audit,done⟩ := fromPath rec path law
  exact ⟨s,v,w,nf,done,o,⟨a,cov,base⟩,⟨world,terms,τ,a,f,typed,rec,law,audit⟩,red,last,comp⟩

theorem success {d t ty n passes s v} (hit : RegionRun.execute d t ty n passes = some (s,v)) :
    OwnedStore s ∧ ∃ r w nf, Returning.compile d t ty passes = some r ∧
      ResultOf d.fams.sig r s v w ∧ Certificate d.fams.sig r v s ∧
      UK3.Star (Generate.Entry d t) w ∧ UK3.Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) := by
  unfold RegionRun.execute at hit
  cases g : Returning.compile d t ty passes with
  | none => simp [g] at hit
  | some r =>
    simp only [g] at hit
    obtain ⟨_,gen,rfl⟩ := Returning.prepared g
    obtain ⟨_,_,w,nf,⟨k,done⟩,own,rep,cert,red,last,norm⟩ := RegionRun.checked gen
    have eq := RegionRun.stable hit k
    rw [done (n+k) (by omega)] at eq
    cases eq
    exact ⟨own,_,w,nf,rfl,rep,cert,red,last,norm⟩

theorem terminates (d : Surface.Kernel) (t ty : UK2.Expr) (passes : Nat) :
    (∃ s v n, ∀ m ≥ n, RegionRun.execute d t ty m passes = some (s,v)) ↔
      OneContext.Whole d.module.items ∧ d.accepts t ty = true := by
  rw [← Returning.accepted d t ty passes]
  unfold RegionRun.execute
  cases g : Returning.compile d t ty passes with
  | none =>
    constructor
    · rintro ⟨s,v,n,all⟩
      exact (by simpa using all n (Nat.le_refl _))
    · intro h; contradiction
  | some r =>
    obtain ⟨_,gen,rfl⟩ := Returning.prepared g
    obtain ⟨s,v,_,_,⟨n,done⟩,_⟩ := RegionRun.checked gen
    exact ⟨fun _ => rfl,fun _ => ⟨s,v,n,done⟩⟩

#print axioms success
#print axioms terminates
end Arena.RegionRun
