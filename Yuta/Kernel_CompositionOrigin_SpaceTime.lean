import Yuta.Kernel_ResourceOrigin_Flow
import Yuta.Kernel_CompositionOrigin_Context
import Yuta.Kernel_CompositionOrigin_Compatibility

/-! Tests observe only feasibility. Contexts can reserve another batch,
supply a prefix, or request a continuation. Stock coordinates are
independent natural counts. No comparison of payloads or timing. -/
namespace CompositionOrigin.SpaceTime
open Compatibility

open Yuta.ResourceBalance (Flow)

variable {I : Type}
abbrev Stock (I : Type) := I → Nat
abbrev Job (I : Type) := I → Flow
def idle : Job I := fun _ => .empty
def time (a b : Job I) : Job I := fun i => (a i).seq (b i)
def space (a b : Job I) : Job I := fun i => (a i).parallel (b i)
def start (a : Job I) (s : Stock I) := ∀ i, (a i).need ≤ s i

inductive Slot (I : Type) where
  | beside (a : Job I)
  | prior (a : Job I)
  | later (a : Job I)

def lang (I : Type) : Language Unit (fun _ => Job I) where
  Op _ _ := Slot I
  act o a := match o with
    | .beside b => space a b
    | .prior b => time b a
    | .later b => time a b
  Test _ := Stock I
  read s a := start a s

abbrev Safe (a b : Job I) := (lang I).Refines (i := ()) a b
abbrev Same (a b : Job I) := (lang I).Same (i := ()) a b

def Better (a b : Job I) := ∀ i,
  (b i).need ≤ (a i).need ∧ (a i).give + (b i).need ≤ (b i).give + (a i).need

theorem stable : (lang I).Preserves (fun _ => Better) := by
  constructor
  · intro _ a b h s e i
    exact Nat.le_trans (h i).1 (e i)
  · intro _ _ o a b h i
    have e := h i
    change Slot I at o
    cases o <;> simp only [lang,time,space,Flow.parallel,Flow.seq] <;> omega

def take (s : Stock I) : Job I := fun i => ⟨s i,0⟩

theorem finish (a : Job I) : time a idle = a := by
  funext i; simp [time,idle,Flow.seq,Flow.empty]

/-- Even a single continuation detects every unsafe replacement. -/
private theorem continuation (a b : Job I)
    (h : ∀ c s, start (time a c) s → start (time b c) s) : Better a b := by
  intro i
  let n := fun j => (a j).need
  let g := fun j => (a j).give
  have u := h idle
  rw [finish,finish] at u
  have e := u n (fun _ => Nat.le_refl _) i
  have d := h (take g) n (by simp [start,time,take,Flow.seq,n,g]) i
  simp only [time,take,Flow.seq,n,g] at d
  exact ⟨e,by omega⟩

theorem refineIff (a b : Job I) : Safe a b ↔ Better a b :=
  ⟨fun h => continuation a b fun c s => h (j := ()) (.cons (Slot.later c) .done) s,
   fun e => (lang I).greatest stable e⟩

theorem atomic (a b : Job I) :
    (∀ c s, start (time a c) s → start (time b c) s) ↔ Safe a b :=
  ⟨fun h => (refineIff ..).mpr (continuation a b h),
   fun h c s => h (j := ()) (.cons (Slot.later c) .done) s⟩

theorem complete (a b : Job I) : Same a b ↔ a = b := by
  change Safe a b ∧ Safe b a ↔ _
  rw [refineIff,refineIff]
  constructor
  · rintro ⟨u,v⟩
    funext i
    have m := u i
    have n := v i
    cases h : a i
    cases k : b i
    rw [h,k] at m n
    simp only [Flow.mk.injEq] at *
    omega
  · rintro rfl; exact ⟨fun _ => by simp,fun _ => by simp⟩

theorem minimal {M : Type} (f : Job I → M) :
    (∀ j (p : (lang I).Path () j) (s : (lang I).Test j), ∃ answer : M → Prop,
      ∀ x, answer (f x) ↔ (lang I).read s ((lang I).run p x)) ↔
    ∀ x y, f x = f y → x = y := by
  rw [(lang I).sufficient]
  exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => complete x y

/-- Parallel batches form the actual multiset policy at each budget. -/
def batch : List (Job I) → Job I
  | [] => idle
  | a :: xs => space a (batch xs)

theorem perm {xs ys : List (Job I)} (h : xs.Perm ys) : batch xs = batch ys := by
  induction h with
  | nil => rfl
  | cons _ _ h => simp only [batch,h]
  | swap =>
    funext i
    simp only [batch,space,Flow.parallel,Flow.mk.injEq]
    omega
  | trans _ _ h k => exact h.trans k

def policy (s : Stock I) : Policy (Job I) where
  ok xs := start (batch xs) s
  perm h := by rw [perm h]

theorem spatialOnly (a b : Job I) :
    (∀ s, (policy s).Same [a] [b]) ↔ ∀ i, (a i).need = (b i).need := by
  constructor
  · intro h i
    have f (s : Stock I) : start a s ↔ start b s := by
      simpa [policy,start,batch,space,idle,Flow.parallel,Flow.empty] using h s []
    exact Nat.le_antisymm ((f (fun j => (b j).need)).mpr (fun _ => Nat.le_refl _) i)
      ((f (fun j => (a j).need)).mp (fun _ => Nat.le_refl _) i)
  · intro h s xs
    simp only [policy,List.singleton_append,batch,start,space,Flow.parallel,h]

/-- Time sees exactly the information missing in spatial tests. -/
theorem joint (a b : Job I) :
    Same a b ↔ (∀ c s, (policy s).Same [time a c] [time b c]) := by
  rw [complete]
  constructor
  · rintro rfl; exact fun _ _ _ => .rfl
  · intro h
    have e (c : Job I) (s : Stock I) : start (time a c) s ↔ start (time b c) s := by
      simp only [start,(spatialOnly _ _).mp (h c)]
    exact (complete ..).mp ⟨(atomic ..).mp fun c s => (e c s).mp,
      (atomic ..).mp fun c s => (e c s).mpr⟩

def calls (a : Job I) (n : Nat) : Job I := fun i => (a i).iter n

def copies (a : Job I) (n : Nat) := batch (List.replicate n a)

theorem copyCost (a : Job I) (n : Nat) (i : I) :
    copies a n i = ⟨n*(a i).need,n*(a i).give⟩ := by
  induction n with
  | zero => simp [copies,batch,idle,Flow.empty]
  | succ n ih =>
    unfold copies at *
    rw [List.replicate_succ,batch]
    simp only [space,Flow.parallel,ih,Nat.succ_mul,Flow.mk.injEq]
    omega

/-- A known capture can fund precisely this many positive calls. -/
theorem budget (a : Job I) (n : Nat) (s : Stock I) :
    start (calls a (n+1)) s ↔
      ∀ i, (a i).need + n * ((a i).need - (a i).give) ≤ s i := by
  simp only [start,calls,Flow.iter_cost]

theorem repeatable (a : Job I) (s : Stock I) :
    (∀ n, start (calls a (n+1)) s) ↔
      start a s ∧ ∀ i, (a i).need ≤ (a i).give := by
  simp only [start,calls]
  rw [forall_comm]
  simp only [Flow.unlimited,forall_and]

/-- Positive temporal replication preserves *all* clients just when
no coordinate suffers a deficit. Exact equivalence also forbids growth. -/
theorem again (a : Job I) :
    (∀ n, Safe a (calls a (n+1))) ↔ ∀ i, (a i).need ≤ (a i).give := by
  simp only [refineIff,Better]
  constructor
  · intro h i
    have u := (h 1 i).1
    simp only [calls,Flow.iter_cost,Nat.one_mul] at u
    omega
  · intro h n i
    simp only [calls,Flow.iter_cost,Nat.sub_eq_zero_of_le (h i),Nat.mul_zero]
    omega

theorem restored (a : Job I) :
    (∀ n, Same a (calls a (n+1))) ↔ ∀ i, (a i).need = (a i).give := by
  simp only [complete]
  constructor
  · intro h i
    apply (Flow.repeatable _).mp
    have e := congrFun (h 1) i
    simpa [calls,Flow.iter,Flow.seq,Flow.empty] using e.symm
  · intro h n
    funext i
    rw [calls,Flow.iter_cost]
    cases e : a i
    have eq := h i
    simp [e] at eq
    simp [eq]

theorem duplicate (a : Job I) :
    Safe a (copies a 2) ↔ ∀ i, (a i).need = 0 := by
  rw [refineIff]
  simp only [Better,copyCost]
  exact forall_congr' fun _ => by omega

theorem discard (a : Job I) :
    Safe a idle ↔ ∀ i, (a i).give ≤ (a i).need := by
  simp [refineIff,Better,idle,Flow.empty]

/-- No uniform dichotomy at a fixed capture: any exact finite positive
invocation bound is possible for a closure consuming one unit per call. -/
theorem cutoff (k n : Nat) :
    start (calls (take (fun _ : Unit => 1)) (n+1)) (fun _ => k) ↔ n+1 ≤ k := by
  simp [budget,take,Nat.add_comm]

/- A port is a possible exclusive location of one token. A token
changes ports, never duplicating. Which edges the protocol exposes
to clients is extra structure. -/
section Title
variable [DecidableEq I]
def one (p : I) : Stock I := fun i => if i = p then 1 else 0
def move (p q : I) : Job I := fun i => ⟨one p i,one q i⟩
def touch (p : I) := move p p

theorem available (p q : I) (s : Stock I) :
    start (move p q) s ↔ 1 ≤ s p := by
  constructor
  · intro h; simpa [move,one] using h p
  · intro h i
    by_cases e : i = p <;> simp [move,one,e,h]

theorem holds (p q : I) : start (touch p) (one q) ↔ p = q := by
  rw [touch,available]; by_cases e : p = q <;> simp [one,e]

/-- Observe ownership by asking who can act next. -/
theorem next (p q r : I) :
    start (time (move p q) (touch r)) (one p) ↔ r = q := by
  constructor
  · intro h
    have u := h r
    by_cases e : r = q
    · exact e
    · simp [time,Flow.seq,touch,move,one,e] at u; omega
  · rintro rfl i
    simp [time,Flow.seq,touch,move]

theorem route (p q r : I) : time (move p q) (move q r) = move p r := by
  funext i; simp [time,Flow.seq,move]

theorem distinguish (p q r : I) :
    Same (move p q) (move p r) ↔ q = r := by
  constructor
  · intro h
    have e := (complete _ _).mp h
    exact ((next p r q).mp (e ▸ (next p q q).mpr rfl))
  · rintro rfl; exact (complete ..).mpr rfl

theorem exclusive (p q r : I) :
    ¬ start (space (move p q) (move p r)) (one p) := by
  intro h
  have := h p
  simp [space,Flow.parallel,move,one] at this

def loan (p q : I) (body : Job I) := time (time (move p q) body) (move q p)

/-- For a closed loan with no other resources, full restoration in all
contexts forces the body to draw only from the loan and return exactly
what it drew. This checks the net flow, not internal authority. -/
theorem loanIff (p q : I) (body : Job I) :
    Same (loan p q body) (touch p) ↔
      start body (one q) ∧ ∀ i, (body i).need = (body i).give := by
  rw [complete,funext_iff]
  have eq (i : I) : loan p q body i = touch p i ↔
      (body i).need ≤ one q i ∧ (body i).need = (body i).give := by
    simp only [loan,touch,move,time,Flow.seq,Flow.mk.injEq]
    omega
  simp only [eq,forall_and,start]

theorem loanGap (p q : I) (h : p ≠ q) :
    Same (loan p q (touch q)) (touch p) ∧
    start (time (move p q) (touch q)) (one p) ∧
    ¬ start (time (touch p) (touch q)) (one p) := by
  rw [loanIff,next,show touch p = move p p from rfl,next]
  exact ⟨⟨(holds q q).mpr rfl,fun _ => rfl⟩,rfl,Ne.symm h⟩

theorem sequentialOnly (p : I) :
    (∀ n, Same (touch p) (calls (touch p) (n+1))) ∧ ¬ Safe (touch p) (copies (touch p) 2) := by
  rw [restored,duplicate]
  refine ⟨fun _ => rfl,fun h => ?_⟩
  simpa [touch,move,one] using h p

end Title

/- For one cell the distinguished free port can be used to allocate.
A holder is observed only through the actions enabled at its port. -/
section Cell
variable {H : Type} [DecidableEq H]
def release (p : H) : Job (Option H) := move (some p) none
def acquire (p : H) : Job (Option H) := move none (some p)
def transfer (p q : H) : Job (Option H) := move (some p) (some q)

theorem releaseLaw (p q : H) :
    start (time (release p) (acquire q)) (one (some p)) ∧
    ¬ start (time (release p) (release q)) (one (some p)) ∧
    ¬ start (time (release p) (touch (some q))) (one (some p)) := by
  rw [release,acquire,route,available,next]
  exact ⟨by simp [one],routeOrNot,by simp⟩
where
  routeOrNot : ¬ start (time (move (some p) none) (move (some q) none)) (one (some p)) := by
    intro h
    have := h (some q)
    simp [time,Flow.seq,move,one] at this
    omega

/-- Identical endpoints conceal whether there was an intervening free
state. Boundary tests cannot prove absence of deallocation inside a loan. -/
theorem hiddenFree (p q : H) :
    Same (time (release p) (acquire q)) (transfer p q) ∧
    ¬ Same (release p) (transfer p q) ∧
    Same (loan (some p) (some q) (time (release q) (acquire q))) (touch (some p)) := by
  simp only [release,acquire,transfer,loan,touch,route,complete]
  exact ⟨trivial,fun h => by have := (distinguish (some p) none (some q)).mp ((complete ..).mpr h); contradiction,trivial⟩

/-- Indexing by generation exposes stale access after reallocation. -/
theorem stale (p : H) (n : Nat) :
    ¬ start (time (time (release (p,n)) (acquire (p,n+1))) (touch (some (p,n))))
      (one (some (p,n))) ∧
    start (time (time (release p) (acquire p)) (touch (some p))) (one (some p)) := by
  simp [release,acquire,route,next]

theorem spatialGap (p q : H) :
    (∀ s, (policy s).Same [release p] [transfer p q]) ∧
    ¬ Same (release p) (transfer p q) := by
  rw [spatialOnly]
  exact ⟨fun _ => rfl,(hiddenFree p q).2.1⟩

end Cell

/- Raw programs: a leaf exchanges finite multisets of tokens. The
operational rules below only thread or partition stocks; they do not
mention the formulas for combining flows. -/
inductive Plan (I : Type) where
  | exchange (input output : List I)
  | seq (a b : Plan I)
  | par (a b : Plan I)

namespace Plan
variable [DecidableEq I]

def report : Plan I → Job I
  | .exchange x y => fun i => ⟨x.count i,y.count i⟩
  | .seq a b => time a.report b.report
  | .par a b => space a.report b.report

def run : Plan I → Stock I → Stock I → Prop
  | .exchange x y,s,t => ∃ f : Stock I, ∀ i, s i = x.count i + f i ∧ t i = y.count i + f i
  | .seq a b,s,t => ∃ m, a.run s m ∧ b.run m t
  | .par a b,s,t => ∃ x y u v : Stock I,
      (∀ i, s i = x i + y i ∧ t i = u i + v i) ∧ a.run x u ∧ b.run y v

theorem operational (p : Plan I) (s t : Stock I) :
    p.run s t ↔ ∀ i, (p.report i).rel (s i) (t i) := by
  induction p generalizing s t with
  | exchange x y => simp only [run,report,Flow.frame,Classical.skolem]
  | seq a b u v => simp only [run,report,time,Flow.compose,u,v,Classical.skolem,forall_and]
  | par a b l r =>
    simp only [run,report,space,Flow.split,l,r,Classical.skolem,forall_and,and_assoc]

theorem feasible (p : Plan I) (s : Stock I) :
    (∃ t, p.run s t) ↔ start p.report s := by
  simp only [operational,start,← Flow.feasible,Classical.skolem]

def ask (i : I) (n : Nat) : Plan I := .exchange (List.replicate n i) []

theorem query (p : Plan I) (i : I) (n : Nat) :
    (∃ t, (p.seq (ask i n)).run (fun j => (p.report j).need) t) ↔
    n ≤ (p.report i).give := by
  rw [feasible]
  constructor
  · intro h
    have e := h i
    simp [report,ask,time,Flow.seq] at e
    omega
  · intro h j
    by_cases e : j = i
    · subst j; simp [report,ask,time,Flow.seq,Nat.sub_eq_zero_of_le h]
    · have z : (List.replicate n i).count j = 0 :=
        List.count_eq_zero.mpr (by simp [e])
      simp only [report,ask,time,Flow.seq,z,Nat.zero_sub,Nat.add_zero,Nat.le_refl]

/-- No arbitrary flow oracle is needed: finite, single-coordinate
continuations distinguish every pair separated by any mixed context. -/
theorem full (p q : Plan I) :
    Same p.report q.report ↔
    ∀ s i n, (∃ t, (p.seq (ask i n)).run s t) ↔ (∃ t, (q.seq (ask i n)).run s t) := by
  rw [complete]
  constructor
  · intro e s i n
    simp only [feasible,report,e]
  · intro h
    have need (i : I) : (p.report i).need = (q.report i).need := by
      have a := ((h _ i 0).mp ((query p i 0).mpr (Nat.zero_le _)))
      have b := ((h _ i 0).mpr ((query q i 0).mpr (Nat.zero_le _)))
      rw [feasible] at a b
      have l := a i
      have r := b i
      simp [report,time,Flow.seq,ask] at l r
      omega
    funext i
    have test (n : Nat) := h (fun j => (p.report j).need) i n
    have eq (n : Nat) : n ≤ (p.report i).give ↔ n ≤ (q.report i).give := by
      rw [← query,← query,test,funext need]
    have g := Nat.le_antisymm ((eq _).mp (Nat.le_refl _)) ((eq _).mpr (Nat.le_refl _))
    have e := need i
    cases u : p.report i
    cases v : q.report i
    simp only [u,v] at g e
    cases e; cases g; rfl

end Plan
end CompositionOrigin.SpaceTime
