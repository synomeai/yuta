import Transfer
import Instructions

/-! A static upper bound for the allocation identities that can enter a
reuse slot. No copy tracking, alias tests or heap inspection. -/
namespace Arena.Bare
open Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Live Arena.Flow
open Instructions (plain)
open YutaUsage (Grant)

variable {a : History} {c d e : Config} {s : Store} {p : Program} {bs : Blocks}
  {i j n k : Nat} {xs : List Slot} {share : Nat → Prop} {w : World}
  {sig : Param.Sig} {ops : List Op}

-- A successful scan returns zero if the code cannot introduce reuse.
-- Entry allocations are numbered exactly until the first transfer of control.
def alloc : Op → Nat
  | .pack .. | .intro .. | .closure .. => 1
  | _ => 0

def calls : Op → Bool
  | .app | .elim .. => true
  | _ => false

def paramOK : Op → Bool
  | .closure m .. => m != reuse
  | _ => true

def scan (n : Nat) : List Op → Option Nat
  | [] => some 0
  | op::ops =>
    if calls op then (if ops.all plain then some 0 else none)
    else if paramOK op then
      (scan (n + alloc op) ops).map (max (if plain op then 0 else n))
    else none

def boundary (p : Program) :=
  if p.blocks.all (·.all plain) then scan 0 p.entry else none

def Fits (k n : Nat) (ops : List Op) := ∃ m, scan n ops = some m ∧ m ≤ k

theorem allPlain (h : ops.all plain = true) (n k : Nat) : Fits k n ops := by
  induction ops generalizing n with
  | nil => exact ⟨0,rfl,Nat.zero_le _⟩
  | cons op ops ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have good : paramOK op = true := by
      have := h.1
      cases op <;> simp [plain,paramOK] at * <;> grind
    obtain ⟨m,eq,lt⟩ := ih h.2 (n+alloc op)
    unfold Fits
    rw [scan]
    split
    · simp [h.2]
    · exact ⟨m,by simp [eq,h.1],lt⟩

theorem front {op} (h : Fits k n (op::ops)) (no : calls op = false) :
    Fits k (n+alloc op) ops ∧ paramOK op = true ∧ (plain op = true ∨ n ≤ k) := by
  obtain ⟨m,eq,le⟩ := h
  simp [scan,no] at eq
  obtain ⟨good,r,rfl',rfl⟩ := eq
  exact ⟨⟨r,rfl',Nat.le_trans (Nat.le_max_right _ _) le⟩,by assumption,by split at le <;> grind⟩

theorem back {op} (h : Fits k n (op::ops)) (yes : calls op = true) :
    ops.all plain = true := by
  obtain ⟨_,eq,_⟩ := h
  simp [scan,yes] at eq
  exact List.all_eq_true.mpr eq.1

def Slots (k : Nat) (xs : List Slot) := SlotsOK (· < k) xs
def ParamOK : Kind → Prop
  | .fn m _ => m ≠ reuse
  | _ => True

structure Bounded (k : Nat) (c : Config) : Prop where
  code : Fits k c.history.length c.code
  stack : Slots k c.stack
  rows : ∀ (i : Nat) (l : Kind) fs, c.history[i]? = some (l,fs) → ParamOK l ∧ Slots k fs

@[simp] theorem slotsCons {m v} :
    Slots k (⟨m,v⟩::xs) ↔ (m = reuse → ∀ i, v = .ptr i → i < k) ∧ Slots k xs := by
  simp [Slots,SlotsOK,Allows]

@[simp] theorem slotsAppend {ys} :
    Slots k (xs ++ ys) ↔ Slots k xs ∧ Slots k ys := by
  simp [Slots,SlotsOK,or_imp,forall_and]

theorem paintOK {ms : List Grant} (lo : Below xs n)
    (ok : ms.all (· != reuse) = true ∨ n ≤ k) :
    Slots k (paint (ms.filter Grant.live) xs) := by
  generalize eq : ms.filter Grant.live = ls
  have allow : (∀ m ∈ ls, m ≠ reuse) ∨ n ≤ k := by
    subst ls
    exact ok.imp_left fun h m mem => by
      simpa using List.all_eq_true.mp h m (List.mem_filter.mp mem).1
  clear eq ok
  induction ls generalizing xs with
  | nil => simp [paint,Slots,SlotsOK]
  | cons m ms ih =>
    cases xs with
    | nil => simp [paint,Slots,SlotsOK]
    | cons x xs =>
      obtain ⟨v,t⟩ := belowCons.mp lo
      apply slotsCons.mpr
      refine ⟨fun r i eq => ?_,ih t (allow.imp_left fun h l mem => h l (.tail _ mem))⟩
      exact Nat.lt_of_lt_of_le (v i eq) (allow.resolve_left fun h => h m (by simp) r)

theorem preserveBound (blocks : bs.all (·.all plain) = true)
    (r : Rule bs c d) (valid : Valid c) (ok : Bounded k c) : Bounded k d := by
  obtain ⟨code,st,hist⟩ := ok
  have body : ∀ (i : Nat) (ops : List Op), bs[i]? = some ops → ops.all plain = true :=
    fun _ _ e => List.all_eq_true.mp blocks _ (List.mem_of_getElem? e)
  cases r with
  | @new op l ms args a tail ops b _ _ =>
    have no : calls op = false := by cases b <;> rfl
    obtain ⟨fit,pk,limit⟩ := front code no
    have lo := (belowAppend.mp valid.2).1
    refine ⟨?_,?_,?_⟩
    · cases b <;> simpa [alloc] using fit
    · simp [linear,reuse] at st ⊢; exact st.2
    · intro i l fs hit
      dsimp only at hit
      by_cases lt : i < a.length
      · rw [List.getElem?_append_left lt] at hit
        exact hist _ _ _ hit
      rw [List.getElem?_append_right (by omega)] at hit
      generalize i - a.length = z at hit
      cases z <;> simp at hit
      obtain ⟨rfl,rfl⟩ := hit
      constructor
      · cases b <;> simp [ParamOK,paramOK] at pk ⊢ <;> assumption
      · apply paintOK lo
        cases b <;> simp [plain] at limit ⊢ <;> grind
  | openBox hit use =>
    obtain ⟨pk,fs⟩ := hist _ _ _ hit
    cases use <;> refine ⟨?_,?_,hist⟩
    all_goals first
      | exact (front code rfl).1
      | (apply allPlain; rw [List.all_append,Bool.and_eq_true]; exact ⟨body _ _ (by assumption),back code rfl⟩)
      | simp [ParamOK,linear,reuse] at pk st ⊢ <;> grind
  | bind =>
    obtain ⟨fit,_,lim⟩ := front code rfl
    have lo := valid.2
    refine ⟨fit,?_ ,hist⟩
    simp [linear,reuse,plain] at st lim lo ⊢
    grind
  | move =>
    refine ⟨(front code rfl).1,?_,hist⟩
    simp [linear,reuse] at st ⊢; grind
  | swap =>
    refine ⟨(front code rfl).1,?_,hist⟩
    simp [Slots,SlotsOK] at st ⊢; grind
  | _ =>
    refine ⟨(front code rfl).1,?_,hist⟩
    simp [linear,reuse] at st ⊢ <;> grind

-- The reusable prefix is downward closed and covers every reuse slot.
def Inside (cap : Option Nat) (i : Nat) : Prop :=
  match cap with
  | none => True
  | some k => i < k

theorem downward {cap} (lo : j < i) (h : Inside cap i) : Inside cap j := by
  cases cap with
  | none => trivial
  | some => exact Nat.lt_trans lo h

theorem restrictRecords {cap} (ord : Ordered a) (rec : Records share p w a) :
    Records (fun i => share i ∧ Inside cap i) p w a := by
  intro i kind fs hit
  obtain ⟨o,get,shape,eq,grant⟩ := rec _ _ _ hit
  refine ⟨o,get,shape,eq,fun x m sh j ptr =>
    ⟨grant x m sh.1 j ptr,downward (ord _ _ _ hit _ ?_) sh.2⟩⟩
  rw [eq]
  exact List.mem_map.mpr ⟨x,m,ptr⟩

theorem restrictPath (path : Path share p.blocks (start p) e) :
    Path (fun i => share i ∧ Inside (boundary p) i) p.blocks (start p) e := by
  cases cap : boundary p with
  | none => simpa [Inside] using path
  | some k =>
    unfold boundary at cap
    split at cap <;> try contradiction
    rename_i blocks
    have go : ∀ {c d}, Path share p.blocks c d → Valid c → Bounded k c →
        Path (fun i => share i ∧ Inside (some k) i) p.blocks c d := by
      intro c d q
      induction q with
      | nil => intros; exact .nil
      | cons r slots _ ih =>
        intro valid ok
        have next := preserveBound blocks r valid ok
        exact .cons r (fun x m mode i ptr =>
          ⟨slots x m mode i ptr,next.stack x m mode i ptr⟩) (ih (preserve r valid) next)
    exact go path (by simp [Valid,start,Ordered,Below,vals])
      ⟨⟨k,cap,Nat.le_refl _⟩,by simp [Slots,start,SlotsOK],by simp [start]⟩

def outside (cap : Option Nat) (i : Nat) : Bool :=
  match cap with
  | none => false
  | some k => decide (k ≤ i)

theorem outside_sound {cap} (h : outside cap i = true) : ¬ Inside cap i := by
  cases cap <;> simp [outside,Inside] at * <;> omega

-- drop has no private ticket. Whole-region reclaim remains enabled.
def direct (sig : Param.Sig) (cap : Option Nat) (i : Nat) : Op → Bool
  | .app | .split .. => outside cap i
  | .elim key _ => outside cap i || exclusive sig key
  | _ => false

def cut (sig : Param.Sig) (cap : Option Nat) : Cut :=
  Live.headCut (direct sig cap)

-- Without extra information this is exactly the family-based policy.
theorem fallback (sig : Param.Sig) : cut sig none = Live.retire sig := by
  rw [Live.retire_eq]
  unfold cut
  apply congrArg Live.headCut
  funext i op
  cases op <;> rfl

theorem spent {cap terms ty op ops m tail f}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (r : Rule p.blocks c d) (pre : d.history <+: a) (code : c.code = op::ops)
    (stack : c.stack = ⟨m,.ptr i⟩::tail) (yes : direct sig cap i op = true) :
    i ∈ spend (fun j => shareAt sig ty j ∧ Inside cap j) f c := by
  have priv : ¬(shareAt sig ty i ∧ Inside cap i) := by
    intro h
    have no : outside cap i = false := Bool.eq_false_iff.mpr fun z => outside_sound z h.2
    cases op <;> simp [direct,no] at yes
    obtain ⟨j,fs,hit⟩ := Live.elimShape r code stack
    exact fromFamily typed rec (atPrefix pre hit) yes h.1
  cases op <;> simp [direct] at yes <;> simp [spend,code,stack,token,priv]

theorem permit {cap terms ty f}
    (typed : TypedWorld sig w terms ty) (rec : Records (shareAt sig ty) p w a)
    (law : Law (fun i => shareAt sig ty i ∧ Inside cap i) a f) :
    PermittedCut (cut sig cap) p.blocks (fun i => shareAt sig ty i ∧ Inside cap i) f a :=
  Live.permitHead law (fun r pre code stack yes => spent typed rec r pre code stack yes)

theorem checked {d t ty r} (gen : Prepared d t ty r) :
    CorrectUsing (cut d.fams.sig (boundary r.lower.program)) d t r := by
  apply checkedUsing gen
  rintro a v ord ⟨world,terms,τ,typed,rec,path⟩
  obtain ⟨f,law⟩ := derive ord (restrictRecords (cap := boundary r.lower.program) ord rec)
  exact ⟨_,f,law,restrictPath path,permit typed rec law⟩

def execute (d : Surface.Kernel) (t ty : UK2.Expr) (n : Nat) (passes := 1) :
    Option (Store × Value) :=
  Live.runUsing (fun r => cut d.fams.sig (boundary r.lower.program)) d t ty n passes

theorem success {d t ty n passes s v} (hit : Bare.execute d t ty n passes = some (s,v)) :
    OwnedStore s ∧ ∃ r w nf, Residual.compile d t ty passes = some r ∧
      ResultOf d.fams.sig r.lower.program s v w ∧
      UK3.Star (Generate.Entry d t) w ∧ UK3.Star w nf ∧
      (∃ k, ∀ m ≥ k, UK2.computeAt m (Generate.Entry d t) = .ok nf) :=
  Live.successUsing (policy := fun r => cut d.fams.sig (boundary r.lower.program)) (fun g => Bare.checked g) hit

theorem terminates (d : Surface.Kernel) (t ty : UK2.Expr) (passes : Nat) :
    (∃ s v n, ∀ m ≥ n, Bare.execute d t ty m passes = some (s,v)) ↔
      OneContext.Whole d.module.items ∧ d.accepts t ty = true :=
  Live.terminatesUsing (policy := fun r => cut d.fams.sig (boundary r.lower.program)) (fun g => Bare.checked g) passes

#print axioms terminates

-- Real drops cannot surrender a private right. A moved linear slot is
-- already empty, and even an unused reuse slot is covered by the policy.
theorem noDrop {f : Nat → List Nat} {index ops}
    (tr : Trace p.blocks (start p) c) (r : Rule p.blocks c d)
    (code : c.code = .drop index :: ops) (slots : SlotsOK share c.stack)
    (law : Law share a f) : spend share f c = [] := by
  have lift : ∀ {x y}, Trace p.blocks x y → Transfer.CleanAt x → Transfer.CleanAt y := by
    intro x y q
    induction q with
    | nil => exact id
    | cons z _ ih => exact fun h => ih (Transfer.cleanStep z h)
  have clean := (lift tr (by simp [Transfer.CleanAt,Transfer.Clean,start])).1
  cases r with
  | @drop m hist pr tail ops v h =>
    have mem : Slot.mk m v ∈ pr ++ Slot.mk m v :: tail := by simp
    have nil := (Transfer.dropEmpty h clean slots law mem).1
    simp [spend,nil]
  | new b _ _ => cases b <;> simp at code
  | openBox hit use => cases use <;> simp at code
  | _ => simp at code

-- This holds even in mixed programs and with a nonempty continuation.
theorem gone {op ops m tail ys} (ord : Sorted s.next s.rows)
    (outsideRegion : k ≤ i)
    (opening : op = Op.app ∨ (∃ l r, op = Op.split l r) ∨ ∃ key arms, op = Op.elim key arms) :
    ¬ Has (reclaim (cut sig (some k) (op::ops) (⟨m,.ptr i⟩::tail) s) ys) i := by
  have yes : direct sig (some k) i op = true := by
    rcases opening with rfl|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [direct,outside,outsideRegion]
  simp only [cut,Live.headCut,yes,ite_true]
  intro h
  have mem := Owner.subset (s := Live.release s i) (removeSorted ord i) ys i h
  exact ((hasAfter ord).mp mem).1 rfl

#print axioms restrictRecords
#print axioms restrictPath
#print axioms spent
#print axioms noDrop
#print axioms gone
#print axioms success
end Arena.Bare
