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
private theorem heldValue (v : Valid s.h s.a f) {p} (h : own s p) :
    (s.h p).value ≠ none := by
  obtain ⟨_,g⟩ := Option.ne_none_iff_exists'.mp h
  exact Option.ne_none_iff_exists'.mpr (current v g).2

theorem balance (v : Valid s.h s.a f) (h : enabled s c) (p : Addr) (k : Port) :
    (cost p k c).rel (stock s p k) (stock (after s c) p k) := by
  refine ⟨(canStart _ _).mp h p k,?_⟩
  cases c with
  | issue q w =>
    change (s.h q).value = none at h
    have z : s.a q = none := v.absent (by simp [active,h])
    cases k <;> by_cases e : p = q <;> simp [stock,cost,unitAt,after,put,e,h,z]
  | dispose q =>
    have a := heldValue v h
    change s.a q ≠ none at h
    cases k <;> by_cases e : p = q <;> simp [stock,cost,unitAt,after,free,put,e,a,h]
  | store q w =>
    have a := heldValue v h
    cases k <;> by_cases e : p = q <;> simp [stock,cost,unitAt,after,write,put,e,a] <;> rfl
  | swap i j =>
    have a := heldValue v h.1
    have b := heldValue v h.2.1
    by_cases e : p = j
    · cases k <;> simp [stock,cost,after,exchange,put,e,a,b]
    by_cases d : p = i
    · subst p; cases k <;> simp [stock,cost,after,exchange,put,e,a,b] <;> rfl
    · cases k <;> simp [stock,cost,after,exchange,put,d,e] <;> rfl

def finish (s : State) (cs : List Cmd) := cs.foldl after s

theorem execution {cs : List Cmd} (ok : safe s cs) :
    Trace s.h s.a (finish s cs).h (finish s cs).a := by
  induction cs generalizing s with
  | nil => exact .done
  | cons c cs ih => exact .more (actual _ _ ok.1) (ih ok.2)

/-- The lower bound enforces every intermediate payment. No execution
or heap appears on the right except for the initial stock. -/
theorem safety (v : Valid s.h s.a f) (cs : List Cmd) :
    safe s cs ↔ ∀ p k, (summary p k cs).need ≤ stock s p k := by
  induction cs generalizing s with
  | nil => simp [safe,summary]
  | cons c cs ih =>
    have rest (e : enabled s c) := ih (preserves (actual s c e) v).1
    constructor
    · rintro ⟨e,h⟩ p k
      have b := balance v e p k
      have r := (rest e).mp h p k
      unfold Flow.rel at b; simp only [summary,Flow.seq]; omega
    · intro h
      have e := (canStart s c).mpr fun p k => by
        have r := h p k; simp only [summary,Flow.seq] at r; omega
      refine ⟨e,(rest e).mpr ?_⟩
      intro p k
      have b := (balance v e p k).2
      have r := h p k; simp only [summary,Flow.seq] at r; omega

theorem conservation (v : Valid s.h s.a f) {cs : List Cmd} (ok : safe s cs) (p k) :
    (summary p k cs).rel (stock s p k) (stock (finish s cs) p k) := by
  induction cs generalizing s with
  | nil => simp [summary,Flow.rel,finish]
  | cons c cs ih =>
    rw [summary,Flow.compose]
    exact ⟨_,balance v ok.1 p k,ih (preserves (actual s c ok.1) v).1 ok.2⟩
theorem summary_append (p k) (xs ys : List Cmd) :
    summary p k (xs ++ ys) = (summary p k xs).seq (summary p k ys) := by
  induction xs with
  | nil => simp [summary,Flow.seq]
  | cons c cs ih => simp only [List.cons_append,summary,ih,Flow.assoc]

/-- A successful trace can run twice exactly if it restores all its
initial availability. Contents and generations may change. -/
theorem repeat_iff (v : Valid s.h s.a f) {cs : List Cmd} (ok : safe s cs) :
    safe s (cs ++ cs) ↔ ∀ p k, stock (finish s cs) p k = stock s p k := by
  rw [safety v]
  have upper (w : State) (p k) : stock w p k ≤ 1 := by
    cases k <;> simp only [stock] <;> split <;> decide
  have conserved (p) : stock (finish s cs) p vacant + stock (finish s cs) p held =
      stock s p vacant + stock s p held := by
    have splitStock {w : State} (valid : Valid w.h w.a f) :
        stock w p vacant + stock w p held = if f p = none then 1 else 0 := by
      rcases valid p with ⟨l,r⟩|⟨l,r⟩ <;>
        cases e : (w.h p).value <;> simp [stock,l,r,active,e]
    exact (splitStock (traceValid (execution ok) v).1).trans (splitStock v).symm
  constructor
  · intro h p k
    have le (i) : stock s p i ≤ stock (finish s cs) p i := by
      have b := (conservation v ok p i).2
      have a := h p i; simp only [summary_append,Flow.seq] at a
      have u := upper s p i
      omega
    have q := conserved p
    have g := le held
    have z := le vacant
    cases k <;> omega
  · intro h p k
    have b := conservation v ok p k
    rw [h] at b
    unfold Flow.rel at b; simp only [summary_append,Flow.seq]; omega

theorem allRepeats (v : Valid s.h s.a f) {cs : List Cmd} (ok : safe s cs)
    (twice : safe s (cs ++ cs)) (n : Nat) : safe s (List.replicate n cs).flatten := by
  have e := (repeat_iff v ok).mp twice
  have idemp (p k) : (summary p k cs).seq (summary p k cs) = summary p k cs := by
    rw [Flow.repeatable]
    have b := (conservation v ok p k).2
    rw [e] at b; omega
  cases n with
  | zero => exact trivial
  | succ n =>
    rw [safety v]; intro p k
    have same : summary p k (List.replicate (n+1) cs).flatten = summary p k cs := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ,List.flatten_cons,summary_append,ih,idemp]
    rw [same]; exact (safety v cs).mp ok p k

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

theorem accountLaw (a : Account) (n : Nat) :
    settles a n ↔ a.final = 1 ∨ n = a.initial := by
  have spent (j : Nat) : uses 0 j = ⟨j,0⟩ := by
    induction j with
    | zero => rfl
    | succ j ih => simp [uses,ih,Flow.seq,Nat.add_comm]
  have lent (j : Nat) : uses 1 (j+1) = ⟨1,1⟩ := by
    induction j with
    | zero => rfl
    | succ j ih => rw [uses,ih]; rfl
  obtain ⟨i,r,h,k⟩ := a
  change (uses r n).rel i r ↔ r = 1 ∨ n = i
  by_cases e : r = 0
  · rw [e,spent]; simp [Flow.rel]; omega
  have a : i = 1 := by omega
  have b : r = 1 := by omega
  rw [a,b]
  cases n with
  | zero => simp [uses,Flow.rel]
  | succ j => rw [lent]; simp [Flow.rel]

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

theorem realize (v : Valid s.h s.a f) (a : Account) (p n : Nat)
    (start : stock s p held = a.initial) :
    settles a n ↔ safe s (perform a p n) ∧ stock (finish s (perform a p n)) p held = a.final := by
  have safeOf (h : settles a n) : safe s (perform a p n) := by
    rw [accountLaw] at h
    have b := a.bounded
    have k := a.noMint
    have title (i : a.initial = 1) : own s p := by
      intro e; simp [stock,e,i] at start
    unfold perform
    by_cases j : a.final = 1
    · simp only [j,↓reduceIte]
      exact repeatWrite _ _ _ _ (title (by omega))
    · simp only [j,↓reduceIte]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
      · exact trivial
      · exact ⟨title (by omega),trivial⟩
  have eqn (e : safe s (perform a p n)) :
      (uses a.final n).rel a.initial (stock (finish s (perform a p n)) p held) := by
    simpa only [performCost,start] using conservation v e p held
  constructor
  · intro h
    have e := safeOf h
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
