import research.ResourceOrigin.FrameObservation
import research.ResourceOrigin.Six

/-! Conservation on natural counts before clipping. A flow borrows its
input up front and returns its output on completion. The untouched
remainder passes through. This is a summary, not an event counter. -/
namespace Yuta.ResourceBalance
open Research.Ownership Research.Ownership.Observation

structure Flow where
  need : Nat
  give : Nat
  deriving DecidableEq

def Flow.rel (u : Flow) (x y : Nat) := u.need ≤ x ∧ x + u.give = y + u.need
def Flow.seq (u v : Flow) : Flow :=
  ⟨u.need + (v.need - u.give), v.give + (u.give - v.need)⟩

theorem Flow.compose (u v : Flow) (x z : Nat) :
    (u.seq v).rel x z ↔ ∃ y, u.rel x y ∧ v.rel y z := by
  simp only [seq,rel]
  constructor
  · intro h; exact ⟨x + u.give - u.need,by omega⟩
  · rintro ⟨y,h⟩; omega

theorem Flow.faithful (u v : Flow) (h : ∀ x y, u.rel x y ↔ v.rel x y) : u = v := by
  have a := (h u.need u.give).mp (by unfold rel; omega)
  have b := (h v.need v.give).mpr (by unfold rel; omega)
  cases u; cases v; simp only [rel] at a b; congr <;> omega

theorem Flow.assoc (u v w : Flow) : (u.seq v).seq w = u.seq (v.seq w) := by
  apply Flow.faithful; intro x z
  simp only [Flow.compose]
  constructor
  · rintro ⟨b,⟨a,i,j⟩,k⟩; exact ⟨a,i,b,j,k⟩
  · rintro ⟨a,i,b,j,k⟩; exact ⟨b,⟨a,i,j⟩,k⟩

theorem Flow.repeatable (u : Flow) : u.seq u = u ↔ u.need = u.give := by
  cases u; simp only [seq,Flow.mk.injEq]; omega

/-! Vacancies and local titles are separate resources. A title in the
external frame contributes neither. A swap needs both titles at once,
so an aliased swap asks for two copies of one exclusive title. -/
inductive Port where | vacant | held
open Port
def stock (s : State) (p : Addr) : Port → Nat
  | vacant => if (s.h p).value = none then 1 else 0
  | held => if s.a p = none then 0 else 1

def unitAt (p q : Addr) := if p = q then 1 else 0
def cost (p : Addr) : Port → Cmd → Flow
  | vacant,.issue q _ => ⟨unitAt p q,0⟩
  | held,.issue q _ => ⟨0,unitAt p q⟩
  | vacant,.dispose q => ⟨0,unitAt p q⟩
  | held,.dispose q => ⟨unitAt p q,0⟩
  | held,.store q _ => ⟨unitAt p q,unitAt p q⟩
  | held,.swap i j => let n := unitAt p i + unitAt p j; ⟨n,n⟩
  | vacant,_ => ⟨0,0⟩

def summary (p : Addr) (k : Port) : List Cmd → Flow
  | [] => ⟨0,0⟩
  | c::cs => (cost p k c).seq (summary p k cs)

theorem canStart (s : State) (c : Cmd) :
    enabled s c ↔ ∀ p k, (cost p k c).need ≤ stock s p k := by
  constructor
  · intro h p k
    cases c with
    | swap i j =>
      obtain ⟨hi,hj,ne⟩ := h
      unfold own at hi hj
      cases k <;> by_cases a : p = i <;> by_cases b : p = j <;>
        simp_all [cost,unitAt,stock]
    | issue q _ | store q _ | dispose q =>
      cases k <;> by_cases e : p = q <;> simp_all [enabled,cost,unitAt,stock,own,vac]
  · intro h; cases c with
    | issue q _ => have v := h q vacant; by_cases e : (s.h q).value = none <;> simp_all [enabled,cost,unitAt,stock,vac]
    | store q _ | dispose q => have v := h q held; by_cases e : s.a q = none <;> simp_all [enabled,cost,unitAt,stock,own]
    | swap i j =>
      have a := h i held
      have b := h j held
      simp [cost,unitAt,stock] at a b
      change s.a i ≠ none ∧ s.a j ≠ none ∧ i ≠ j
      constructor
      · intro e; simp only [e,↓reduceIte] at a; omega
      constructor
      · intro e; simp only [e,↓reduceIte] at b; omega
      · intro e; simp only [e,↓reduceIte] at a; split at a <;> omega

variable {s : State} {f : Rights} {c : Cmd}

/-- A non-frame address contributes one resource, either a vacancy or a ticket. -/
theorem splitStock (v : Valid s.h s.a f) (p : Addr) :
    stock s p vacant + stock s p held = if f p = none then 1 else 0 := by
  simp only [stock,v.vacant_iff]
  rcases v p with ⟨z,_⟩|⟨z,_⟩ <;> simp [z] <;> split <;> rfl

theorem balance (v : Valid s.h s.a f) (h : enabled s c) (p : Addr) (k : Port) :
    (cost p k c).rel (stock s p k) (stock (after s c) p k) := by
  refine ⟨(canStart _ _).mp h p k,?_⟩
  have tickets : stock s p held + (cost p held c).give =
      stock (after s c) p held + (cost p held c).need := by
    cases c with
    | issue q _ =>
      have z := (v.vacant_iff (p := q)).mp h
      by_cases e : p = q <;> simp [stock,cost,unitAt,after,put,e,z.1]
    | dispose q =>
      change s.a q ≠ none at h
      by_cases e : p = q <;> simp [stock,cost,unitAt,after,put,e,h]
    | store | swap => rfl
  cases k with
  | held => exact tickets
  | vacant =>
    have total := (splitStock v p).trans (splitStock (preserves (actual s c h) v).1 p).symm
    have net : (cost p held c).need + (cost p vacant c).need =
        (cost p held c).give + (cost p vacant c).give := by cases c <;> simp [cost]
    omega

theorem conservation (v : Valid s.h s.a f) {cs : List Cmd} (ok : safe s cs) (p k) :
    (summary p k cs).rel (stock s p k) (stock (finish s cs) p k) := by
  induction cs generalizing s with
  | nil => simp [summary,Flow.rel,finish]
  | cons c cs ih =>
    rw [summary,Flow.compose]
    exact ⟨_,balance v ok.1 p k,ih (preserves (actual s c ok.1) v).1 ok.2⟩

/-- The lower bound enforces every intermediate payment. No execution
or heap appears on the right except for the initial stock. -/
theorem safety (v : Valid s.h s.a f) (cs : List Cmd) :
    safe s cs ↔ ∀ p k, (summary p k cs).need ≤ stock s p k := by
  refine ⟨fun ok p k => (conservation v ok p k).1,?_⟩
  induction cs generalizing s with
  | nil => exact fun _ => trivial
  | cons c cs ih =>
    intro h
    have e := (canStart s c).mpr fun p k => by
      have r := h p k; simp only [summary,Flow.seq] at r; omega
    refine ⟨e,ih (preserves (actual s c e) v).1 ?_⟩
    intro p k
    have b := (balance v e p k).2
    have r := h p k; simp only [summary,Flow.seq] at r; omega

theorem summary_append (p k) (xs ys : List Cmd) :
    summary p k (xs ++ ys) = (summary p k xs).seq (summary p k ys) := by
  induction xs with
  | nil => simp [summary,Flow.seq]
  | cons c cs ih => simp only [List.cons_append,summary,ih,Flow.assoc]

/-- A successful trace can run twice exactly if it restores all its
initial availability. Contents and generations may change. -/
theorem repeat_iff (v : Valid s.h s.a f) {cs : List Cmd} (ok : safe s cs) :
    safe s (cs ++ cs) ↔ ∀ p k, stock (finish s cs) p k = stock s p k := by
  have final := (traceValid (execution ok) v).1
  rw [safe_append,and_iff_right ok,safety final]
  have upper (w : State) (p k) : stock w p k ≤ 1 := by
    cases k <;> simp only [stock] <;> split <;> decide
  constructor
  · intro h p k
    have le (i) : stock s p i ≤ stock (finish s cs) p i := by
      have b := (conservation v ok p i).2
      have a := h p i
      have u := upper s p i
      omega
    have q := (splitStock final p).trans (splitStock v p).symm
    have g := le held
    have z := le vacant
    cases k <;> omega
  · intro h p k
    rw [h]
    exact (safety v cs).mp ok p k

theorem allRepeats (v : Valid s.h s.a f) {cs : List Cmd} (ok : safe s cs)
    (twice : safe s (cs ++ cs)) (n : Nat) : safe s (List.replicate n cs).flatten := by
  have e := (repeat_iff v ok).mp twice
  induction n with
  | zero => exact trivial
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,safe_append,and_iff_right ok,
      safety (traceValid (execution ok) v).1]
    intro p k
    rw [e]
    exact (safety v _).mp ih p k

/-! A unit account has a starting token and a required closing balance.
Each use takes one token and returns the closing balance. Returning one
means borrowing; returning zero means consuming. No negative balances. -/
structure Account where
  initial : Nat
  final : Nat
  bounded : initial ≤ 1
  noMint : final ≤ initial

def uses (refund : Nat) : Nat → Flow
  | 0 => ⟨0,0⟩
  | n+1 => Flow.seq ⟨1,refund⟩ (uses refund n)

def settles (a : Account) (n : Nat) := (uses a.final n).rel a.initial a.final

theorem uses_eq (a : Account) (n : Nat) :
    uses a.final n = if a.final = 1 then ⟨min 1 n,min 1 n⟩ else ⟨n,0⟩ := by
  have h := Nat.le_trans a.noMint a.bounded
  rcases (show a.final = 0 ∨ a.final = 1 by omega) with e|e <;>
    rw [e] <;> induction n <;> simp_all [uses,Flow.seq,Flow.mk.injEq] <;> omega

theorem accountLaw (a : Account) (n : Nat) :
    settles a n ↔ a.final = 1 ∨ n = a.initial := by
  have h := a.bounded
  have k := a.noMint
  rw [settles,uses_eq]
  split <;> simp only [Flow.rel] <;> omega

open YutaUsage Yuta.Origin Yuta.Metatheory
def mode (a : Account) : Q :=
  if a.final = 1 then .many else if a.initial = 1 then .once else .none
def account : Q → Account
  | .none => ⟨0,0,by decide,by decide⟩
  | .once => ⟨1,0,by decide,by decide⟩
  | .many => ⟨1,1,by decide,by decide⟩
theorem exhaustive (a : Account) : account (mode a) = a := by
  obtain ⟨i,r,h,k⟩ := a
  have : (i = 0 ∧ r = 0) ∨ (i = 1 ∧ r = 0) ∨ (i = 1 ∧ r = 1) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem counts (q : Q) (n : Nat) :
    settles (account q) n ↔ Usage.Small (clip n) q := by
  rw [accountLaw,Usage.small_iff]
  match n with
  | 0 | 1 | _+2 => cases q <;> simp [account,clip] <;> omega

theorem kernel (m : Grant) (w : Paths) :
    Fits m (Yuta.Origin.measure w) ↔
    settles (account m.logical) (w.count false + w.count true) ∧
    settles (account m.runtime) (w.count true) := by
  rw [Usage.fits_iff,Fin.forall_fin_two,(measure_counts w).1,(measure_counts w).2,
    Grant.logical_eq,Grant.runtime_eq,counts,counts]

/-- A runtime contract is supported if each allowed live count can
be extended by erased paths to an allowed logical count. -/
theorem supported (l r : Q) :
    (∀ n, settles (account r) n → ∃ k, settles (account l) (k+n)) ↔
      rank r ≤ rank l := by
  simp only [accountLaw]
  cases l <;> cases r <;> simp [account,rank]
  · exact ⟨1,by decide⟩
  · exact ⟨2,by omega⟩

/-- A concrete realization at one address. A returned title permits a
store; a consumed title permits disposal. No implicit drop at the end. -/
def perform (a : Account) (p : Addr) (n : Nat) : List Cmd :=
  List.replicate n (if a.final = 1 then Cmd.store p 0 else Cmd.dispose p)

theorem performCost (a : Account) (p n : Nat) :
    summary p held (perform a p n) = uses a.final n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : cost p held (if a.final = 1 then Cmd.store p 0 else Cmd.dispose p) = ⟨1,a.final⟩ := by
      have h := a.bounded
      have k := a.noMint
      by_cases i : a.final = 1
      · simp [cost,unitAt,i]
      · have j : a.final = 0 := by omega
        simp [cost,unitAt,j]
    unfold perform at *
    rw [List.replicate_succ,summary,ih,e,uses]

/-- The only possible up-front cost of this program is the ticket at p. -/
theorem perform_safe (v : Valid s.h s.a f) (a : Account) (p n : Nat) :
    safe s (perform a p n) ↔ (uses a.final n).need ≤ stock s p held := by
  rw [safety v]
  refine ⟨fun h => by simpa only [performCost] using h p held,?_⟩
  intro limit i k
  by_cases hit : i = p ∧ k = held
  · obtain ⟨rfl,rfl⟩ := hit; rwa [performCost]
  have noCost : (cost i k (if a.final = 1 then Cmd.store p 0 else Cmd.dispose p)).need = 0 := by
    cases k <;> split <;> simp_all [cost,unitAt]
  clear limit
  unfold perform
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [List.replicate_succ,summary,Flow.seq,noCost,Nat.zero_add]
    exact Nat.le_trans (Nat.sub_le ..) ih

theorem realize (v : Valid s.h s.a f) (a : Account) (p n : Nat)
    (start : stock s p held = a.initial) :
    settles a n ↔ safe s (perform a p n) ∧ stock (finish s (perform a p n)) p held = a.final := by
  have eqn (e : safe s (perform a p n)) :
      (uses a.final n).rel a.initial (stock (finish s (perform a p n)) p held) := by
    simpa only [performCost,start] using conservation v e p held
  constructor
  · intro h
    have e := (perform_safe v a p n).mpr (start.symm ▸ h.1)
    have q := (eqn e).2
    have r := h.2
    exact ⟨e, by omega⟩
  · rintro ⟨e,z⟩; have h := eqn e; rw [z] at h; exact h

/-- A conservation equation alone can miss failure at the first step. -/
theorem orderMatters (p : Addr) :
    safe emptyS [.issue p 0,.dispose p] ∧
    ¬safe emptyS [.dispose p,.issue p 0] ∧
    (∀ i k, let u := summary i k [.dispose p,.issue p 0]; u.need = u.give) := by
  refine ⟨⟨rfl,by simp [safe,enabled,own,after,put]⟩, fun h => h.1 rfl,?_⟩
  intro i k
  cases k <;> by_cases e : i = p <;> simp [summary,cost,unitAt,Flow.seq,e]

/-- Balance plus an explicitly required final token encodes the lower
bound. Dropping the final condition would also accept zero uses here. -/
theorem missedLinear :
    safe mine (perform (account 1) 0 0) ∧ ¬settles (account 1) 0 := by
  exact ⟨trivial,by rw [accountLaw]; decide⟩

#print axioms Flow.compose
#print axioms Flow.faithful
#print axioms Flow.assoc
#print axioms Flow.repeatable
#print axioms safety
#print axioms conservation
#print axioms repeat_iff
#print axioms allRepeats
#print axioms accountLaw
#print axioms exhaustive
#print axioms supported
#print axioms kernel
#print axioms realize
#print axioms orderMatters
#print axioms missedLinear
end Yuta.ResourceBalance
