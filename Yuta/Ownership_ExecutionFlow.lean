import Yuta.Ownership_ExecutionResidual

/-! A balance law on private allocation identities.
These lists exist only in proofs. They are neither heap fields nor a pass. -/
namespace Arena.Flow
open Yuta.Memory Yuta.Memory.Model
open scoped Classical

variable {a h : History} {c d e : Config} {p : Program} {w : World} {bs : Blocks}
  {share : Nat → Prop} {i : Nat} {k : Kind} {fs xs : List Slot}

noncomputable def token (share : Nat → Prop) (i : Nat) : List Nat :=
  if share i then [] else [i]

def part (f : Nat → List Nat) : Value → List Nat
  | .ptr i => f i
  | _ => []

def held (f : Nat → List Nat) (xs : List Slot) := (vals xs).flatMap (part f)

-- A private pointer owns its shell and the tickets carried by its fields.
-- The same equation holds for shared pointers, with both sides empty.
structure Law (share : Nat → Prop) (a : History) (f : Nat → List Nat) : Prop where
  shared : ∀ i, share i → f i = []
  unfoldAt : ∀ i k fs, a[i]? = some (k,fs) → f i = token share i ++ held f fs

noncomputable def fold (share : Nat → Prop) (a : History) (i : Nat) : List Nat :=
  if share i then [] else
    token share i ++ held (fun j => if j < i then fold share a j else [])
      ((a[i]?.map Prod.snd).getD [])
termination_by i

theorem derive (ord : Ordered a) (rec : Records share p w a) :
    ∃ f, Law share a f := by
  let f := fold share a
  have eq (i : Nat) : f i = if share i then [] else
      token share i ++ held (fun j => if j < i then f j else [])
        ((a[i]?.map Prod.snd).getD []) := by
    unfold f; rw [fold]
  have empty : ∀ i, share i → f i = [] := fun i sh => by rw [eq i,ite_eq_left sh]
  refine ⟨f,empty,?_⟩
  intro i k fs hit
  by_cases sh : share i
  · rw [empty _ sh,token,ite_eq_left sh,List.nil_append]
    symm
    apply List.flatMap_eq_nil_iff.mpr
    intro v mem
    cases v with
    | unit | moved => rfl
    | ptr j =>
      obtain ⟨o,_,_,same,grant⟩ := rec _ _ _ hit
      rw [same] at mem
      obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
      exact empty _ (grant x hx sh j e)
  · rw [eq i,ite_eq_right sh,hit]
    simp only [Option.map_some,Option.getD_some,held]
    congr 1
    generalize ht : vals fs = l
    have low := ord _ _ _ hit
    unfold Below at low
    rw [ht] at low
    clear ht
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,ih (fun j m => low j (.tail _ m))]
      cases x with
      | unit | moved => rfl
      | ptr j => simp only [part,ite_eq_left (low j (.head _))]

variable {f : Nat → List Nat}

@[simp] theorem heldCons {x : Slot} :
    held f (x::xs) = part f x.val ++ held f xs := rfl
@[simp] theorem heldAppend {ys} :
    held f (xs ++ ys) = held f xs ++ held f ys := by simp [held,vals]

theorem noCopy {v} (law : Law share a f) (allowed : Allows share reuse v) :
    part f v = [] := by
  cases v with
  | ptr j => exact law.shared _ (allowed rfl j rfl)
  | _ => rfl

-- Read the logical event straight off the step. A moved slot carries
-- no rights. A reusable slot cannot contain a private ticket.
noncomputable def spend (share : Nat → Prop) (f : Nat → List Nat) (c : Config) : List Nat :=
  match c.code,c.stack with
  | .drop i :: _,xs => ((xs[i]?).map (fun x => part f x.val)).getD []
  | .app :: _,⟨_,.ptr i⟩::_ | .split .. :: _,⟨_,.ptr i⟩::_ | .elim .. :: _,⟨_,.ptr i⟩::_ =>
    token share i
  | _,_ => []

noncomputable def issued (share : Nat → Prop) (n : Nat) :=
  (List.range n).filter fun i => decide (¬ share i)

theorem more (n : Nat) : issued share (n+1) = issued share n ++ token share n := by
  by_cases sh : share n <;> simp [issued,List.range_succ,token,sh]

def Balance (share : Nat → Prop) (f : Nat → List Nat) (c : Config) (past : List Nat) :=
  (past ++ held f c.stack).Perm (issued share c.history.length)

theorem unique {past} (b : Balance share f c past) :
    (past ++ held f c.stack).Nodup :=
  b.nodup_iff.mpr (List.Pairwise.filter _ List.nodup_range)

theorem atPrefix (pre : h <+: a) (hit : h[i]? = some (k,fs)) :
    a[i]? = some (k,fs) := by
  obtain ⟨_,rfl⟩ := pre
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]

theorem balanceStep {past} (law : Law share a f) (r : Rule bs c d)
    (ok : SlotsOK share c.stack) (pre : d.history <+: a)
    (b : Balance share f c past) :
    Balance share f d (past ++ spend share f c) := by
  unfold Balance at b ⊢
  cases r with
  | unit | bind => simpa [spend,part] using b
  | swap =>
    simp only [spend,List.append_nil,heldCons] at b ⊢
    exact (List.Perm.append_left _ (by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _)).trans b
  | @move hist pre xs ops v =>
    have gone : part f (tomb v) = [] := by cases v <;> rfl
    simp only [heldCons,heldAppend,spend,gone,List.nil_append,List.append_nil] at b ⊢
    exact (List.Perm.append_left _ (by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _)).trans b
  | @copy hist pre xs ops v =>
    have z := noCopy (v := v) law (ok ⟨reuse,v⟩ (by simp))
    simpa [spend,z] using b
  | @drop m hist pre xs ops v _ =>
    simp [spend] at b ⊢
    exact (List.Perm.append_left _ (by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _)).trans b
  | @new op kind ms args hist tail ops build len _ =>
    have get : a[hist.length]? = some (kind,paint (ms.filter YutaUsage.Grant.live) args) :=
      atPrefix pre (by simp)
    have eq : held f (paint (ms.filter YutaUsage.Grant.live) args) = held f args := by
      unfold held; rw [paint_vals len]
    have z : spend share f ⟨hist,args ++ tail,op::ops⟩ = [] := by cases build <;> rfl
    rw [z,List.append_nil]
    simp only [heldCons,part,law.unfoldAt _ _ _ get,eq,List.length_append,List.length_singleton,
      more,List.append_assoc,← heldAppend]
    exact ((List.Perm.append_left _ List.perm_append_comm).trans
      (by rw [← List.append_assoc]; exact b.append_right _))
  | openBox get use =>
    have eq := law.unfoldAt _ _ _ (atPrefix pre get)
    cases use <;> simp [spend,part,eq,List.append_assoc] at b ⊢
    all_goals first | exact b | skip
    exact (List.Perm.append_left _ (List.Perm.append_left _ (by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _))).trans b

-- Every readable path to a private address carries that address's ticket.
inductive ReadsAt (a : History) : List Slot → Nat → Prop where
  | root {i : Nat} {xs : List Slot} : Value.ptr i ∈ vals xs → ReadsAt a xs i
  | field {i j : Nat} {xs fs : List Slot} {k : Kind} : ReadsAt a xs i → a[i]? = some (k,fs) → Value.ptr j ∈ vals fs → ReadsAt a xs j

theorem carried (law : Law share a f) (reach : ReadsAt a xs i) (priv : ¬ share i)
    (live : ∀ j, ReadsAt a xs j → j < a.length) : i ∈ held f xs := by
  suffices ∀ j, ReadsAt a xs j → ∀ n ∈ f j, n ∈ held f xs by
    obtain ⟨x,hx⟩ : ∃ x, a[i]? = some x := ⟨_,List.getElem?_eq_getElem (live _ reach)⟩
    exact this i reach i (by rw [law.unfoldAt _ _ _ hx]; simp [token,priv])
  clear reach live
  intro j path
  induction path with
  | root mem => exact fun _ m => List.mem_flatMap.mpr ⟨_,mem,m⟩
  | field _ get mem ih =>
    intro n h
    apply ih
    rw [law.unfoldAt _ _ _ get]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,mem,h⟩))

theorem dead {past} (b : Balance share f c past) (law : Law share a f)
    (ok : Valid c) (pre : c.history <+: a) (used : i ∈ past) :
    ¬ ReadsAt c.history c.stack i := by
  intro path
  have mem := b.mem_iff.mp (List.mem_append.mpr (.inl used))
  have priv : ¬ share i := of_decide_eq_true (List.mem_filter.mp mem).2
  have sub : Law share c.history f :=
    ⟨law.shared,fun _ _ _ h => law.unfoldAt _ _ _ (atPrefix pre h)⟩
  have there := carried sub path priv (by
    intro j r
    have low := ok.2; generalize c.stack = ys at low r
    induction r with
    | root m => exact low _ m
    | field _ get m ih => exact Nat.lt_trans (ok.1 _ _ _ get _ m) (ih low))
  exact (List.nodup_append.mp (unique b)).2.2 i used i there rfl

-- No nondeterministic choice of future rights: the proof follows Path.
inductive Audit (share : Nat → Prop) (f : Nat → List Nat) (bs : Blocks) :
    Config → List Nat → Config → List Nat → Prop where
  | done {c past} : Balance share f c past → Audit share f bs c past c past
  | next {c d e past last} : Balance share f c past → Rule bs c d →
      Audit share f bs d (past ++ spend share f c) e last →
      Audit share f bs c past e last

-- The existing family declaration determines whether an elim can use the
-- private path. The actual heap does not need the address-to-type map.
def exclusive (sig : Yuta.Typing.Sig) (key : String) : Bool :=
  match sig.find key with
  | some family => family.share.isNone
  | none => false

theorem fromFamily {sig terms ty key j}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (hit : a[i]? = some (.node key j,fs)) (test : exclusive sig key = true) :
    ¬ shareAt sig ty i := by
  obtain ⟨o,get,sh,_⟩ := rec _ _ _ hit
  obtain ⟨desc,jt⟩ := typed _ _ get
  cases sh
  generalize terms i = t at desc jt
  cases desc
  obtain ⟨_,o,join⟩ := Yuta.Typing.Types.origin jt
  cases o with | intro _ _ _ =>
    intro cp
    unfold shareAt at cp
    obtain ⟨_,path,ok⟩ := cp.join join.symm
    obtain ⟨_,rfl,_⟩ := path.famIndices
    unfold exclusive at test
    split at test <;> try contradiction
    rw [Yuta.Admission.copies] at ok
    split at ok <;> simp_all


open Arena.Pop

-- A typed elim may return the newest row even with a nonempty continuation.
-- Eligibility depends only on the family declaration and the two stack tops.
def retireTop (sig : Yuta.Typing.Sig) : Cut := fun code stack t =>
  match code,stack,t.rows with
  | .elim .. :: _, ⟨_,.ptr i⟩::_, (j,.node key _,_)::_ =>
    if i = j ∧ exclusive sig key then ⟨t.next,pop i t.rows⟩ else t
  | _,_,_ => t

theorem removeHead {s : Store} {tail} {x : Row}
    (cov : Covers d s) (ok : Valid d) (top : s.rows = (i,x)::tail)
    (absent : ¬ ReadsAt d.history d.stack i) :
    Covers d ⟨s.next,pop i s.rows⟩ ∧ ∀ j, Has ⟨s.next,pop i s.rows⟩ j → Has s j := by
  refine ⟨⟨clipped cov.1 ok.1 i,?_⟩,?_⟩
  · intro j mem
    obtain ⟨y,g⟩ := cov.2 j mem
    have ne : i ≠ j := fun eq => absent (.root (eq.symm ▸ mem))
    have lt : j < i := by
      have sorted := cov.1.sorted
      rw [top] at sorted g
      cases sorted with
      | cons _ rest => exact rest.bound (by simpa [Pop.get,ne] using g : get tail j = some y)
    exact ⟨y,(low lt).trans g⟩
  · rintro j ⟨y,g⟩
    exact ⟨y,(low ((cov.1.sorted.cut i).bound g)).symm.trans g⟩

theorem permitted {sig terms ty past}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (law : Law (shareAt sig ty) a f) (pre : d.history <+: a)
    (b : Balance (shareAt sig ty) f d (past ++ spend (shareAt sig ty) f c)) :
    Permits (retireTop sig) c d := by
  intro s cov ok
  unfold retireTop
  split
  · rename_i key arms ops mode i xs j name tag fields rows code stack top
    split
    · rename_i test
      obtain ⟨rfl,test⟩ := test
      have hit : get s.rows i = some (.node name tag,fields) := by simp [top,Pop.get]
      have priv := fromFamily typed rec (atPrefix pre (cov.1.agrees _ _ hit)) test
      apply removeHead cov ok top
      exact dead b law ok pre (by simp [spend,code,stack,token,priv])
    · exact ⟨cov,fun _ => id⟩
  · exact ⟨cov,fun _ => id⟩

theorem translate {sig terms ty past}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w e.history)
    (law : Law (shareAt sig ty) e.history f) (q : Path (shareAt sig ty) p.blocks c e)
    (ok : SlotsOK (shareAt sig ty) c.stack) (b : Balance (shareAt sig ty) f c past) :
    Steps (retireTop sig) p.blocks c e ∧
      ∃ last, Audit (shareAt sig ty) f p.blocks c past e last ∧
        Balance (shareAt sig ty) f e last := by
  induction q generalizing past with
  | nil => exact ⟨.nil,_,.done b,b⟩
  | cons r valid rest ih =>
    have post := balanceStep law r ok rest.grows b
    obtain ⟨steps,last,log,final⟩ := ih rec law valid post
    exact ⟨.cons r (permitted typed rec law rest.grows post) steps,last,.next b r log,final⟩

theorem checked {d t ty r} (gen : Prepared d t ty r) :
    CorrectWith (retireTop d.fams.sig) d t r := by
  apply usingCut gen
  rintro a v ⟨world,terms,τ,typed,rec,path⟩
  have ok := invariant path.trace (by simp [Valid,start,Ordered,Below,vals])
  obtain ⟨f,law⟩ := derive ok.1 rec
  exact (translate (past := []) typed rec law path (by simp [SlotsOK,start])
    (by simp [Balance,issued,held,vals,start])).1

-- Converse to carried. No reachability computation is extracted.
theorem visible (law : Law share a f) (valid : Valid c) (pre : c.history <+: a)
    (mem : i ∈ held f c.stack) : ReadsAt c.history c.stack i := by
  suffices ∀ j, j < c.history.length → ReadsAt c.history c.stack j →
      i ∈ f j → ReadsAt c.history c.stack i by
    obtain ⟨v,m,q⟩ := List.mem_flatMap.mp mem
    cases v with
    | ptr j => exact this j (valid.2 j m) (.root m) q
    | unit | moved => contradiction
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro lt path owns
    obtain ⟨⟨kind,ys⟩,get⟩ : ∃ x, c.history[j]? = some x := ⟨_,List.getElem?_eq_getElem lt⟩
    rw [law.unfoldAt _ _ _ (atPrefix pre get)] at owns
    rcases List.mem_append.mp owns with self | fields
    · by_cases sh : share j
      · simp [token,sh] at self
      · simp [token,sh] at self; exact self.symm ▸ path
    · obtain ⟨v,m,q⟩ := List.mem_flatMap.mp fields
      cases v with
      | unit | moved => contradiction
      | ptr n =>
        have l := valid.1 _ _ _ get n m
        exact ih n l (Nat.lt_trans l lt) (.field path get m) q

-- On every prefix, a private box has been consumed iff no remaining
-- operand or continuation can still read it, through any field path.
theorem lastRead {past} (b : Balance share f c past) (law : Law share a f)
    (ok : Valid c) (pre : c.history <+: a) (lt : i < c.history.length) (priv : ¬ share i) :
    i ∈ past ↔ ¬ ReadsAt c.history c.stack i := by
  refine ⟨dead b law ok pre,fun no => ?_⟩
  have all : i ∈ issued share c.history.length := by simp [issued,lt,priv]
  exact (List.mem_append.mp (b.mem_iff.mpr all)).resolve_right
    (fun h => no (visible law ok pre h))

theorem ownership {d t ty r} (gen : Prepared d t ty r) :
    let p := r.lower.program
    ∃ a v world terms τ f past,
      let share := shareAt d.fams.sig τ
      let finish : Config := ⟨a,[⟨linear,v⟩],[]⟩
      TypedWorld d.fams.sig world terms τ ∧ Records share p world a ∧
      Law share a f ∧ Audit share f p.blocks (start p) [] finish past ∧
      (past ++ held f finish.stack).Nodup ∧
      ∀ i, i < a.length → ¬share i → (i ∈ past ↔ ¬ ReadsAt a finish.stack i) := by
  obtain ⟨a,v,_,_,_,_,_,_,_,_,_,_,world,terms,τ,typed,rec,path⟩ := Arena.checkedFrom gen
  have valid := invariant path.trace (by simp [Valid,start,Ordered,Below,vals])
  obtain ⟨f,law⟩ := derive valid.1 rec
  obtain ⟨_,past,run,b⟩ := translate (past := []) typed rec law path (by simp [SlotsOK,start])
    (by simp [Balance,issued,held,vals,start])
  exact ⟨a,v,world,terms,τ,f,past,typed,rec,law,run,unique b,
    fun _ lt priv => lastRead b law valid (List.prefix_refl _) lt priv⟩

-- The public entry point connects checking to the certified evaluator.
def execute (d : Surface.Kernel) (t ty : Yuta.Term.Expr) (n : Nat) (passes := 1) :
    Option (Store × Value) := do
  let r ← Residual.compile d t ty passes
  evaluateWith (retireTop d.fams.sig) r.lower.program n

theorem success {d t ty n passes s v} (hit : execute d t ty n passes = some (s,v)) :
    OwnedStore s ∧ ∃ r w nf, Residual.compile d t ty passes = some r ∧
      Represents d.fams.sig r.lower.program (Pop.image s) v w ∧
      Yuta.Metatheory.Star (Generate.Entry d t) w ∧ Yuta.Metatheory.Star w nf ∧
      (∃ k, ∀ m ≥ k, Yuta.Term.computeAt m (Generate.Entry d t) = .ok nf) := by
  unfold execute at hit
  cases g : Residual.compile d t ty passes with
  | none => simp [g] at hit
  | some r =>
    simp only [g] at hit
    obtain ⟨_,_,w,nf,⟨k,done⟩,_,own,rep,red,last,norm⟩ := checked (Residual.prepared g)
    have eq := Pop.stable hit k
    rw [done (n+k) (by omega)] at eq
    cases eq
    exact ⟨own,r,w,nf,rfl,rep,red,last,norm⟩

theorem terminates (d : Surface.Kernel) (t ty : Yuta.Term.Expr) (passes : Nat) :
    (∃ s v n, ∀ m ≥ n, execute d t ty m passes = some (s,v)) ↔
      Yuta.Admission.Whole d.module.items ∧ d.accepts t ty = true := by
  rw [← Generate.accepted,← Residual.accepted d t ty passes]
  unfold execute
  cases g : Residual.compile d t ty passes with
  | none =>
    constructor
    · rintro ⟨s,v,n,all⟩
      exact (by simpa using all n (Nat.le_refl _))
    · intro h; contradiction
  | some r =>
    obtain ⟨s,v,_,_,⟨n,done⟩,_⟩ := checked (Residual.prepared g)
    exact ⟨fun _ => rfl,fun _ => ⟨s,v,n,done⟩⟩

#print axioms terminates
#print axioms lastRead
#print axioms ownership
#print axioms checked
#print axioms success
end Arena.Flow
