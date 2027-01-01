import Yuta.Ownership_ResourceOrigin_ResourceBalance

/-! Addresses carry independent natural stocks. Aliases refer to the
same stock. All combining is pointwise, with no finiteness axiom. -/
namespace Binding
open Yuta.ResourceBalance

abbrev Heap := Nat → Nat
abbrev Bill := Nat → Flow
def add (h f : Heap) : Heap := fun p => h p + f p
def idle : Bill := fun _ => ⟨0,0⟩
def seq (a b : Bill) : Bill := fun p => (a p).seq (b p)
def Pays (b : Bill) (h k : Heap) := ∀ p, (b p).rel (h p) (k p)
def Enough (b : Bill) (h : Heap) := ∀ p, (b p).need ≤ h p
def rest (b : Bill) (h : Heap) : Heap := fun p => h p + (b p).give - (b p).need

variable {a b : Bill} {h k : Heap}

theorem pays_iff : Pays b h k ↔ Enough b h ∧ k = rest b h := by
  constructor
  · intro d
    refine ⟨fun p => (d p).1,?_⟩
    funext p
    have := (d p).2
    unfold rest
    omega
  · rintro ⟨d,rfl⟩ p
    have := d p
    exact ⟨this,by unfold rest; omega⟩

theorem compose : Pays (seq a b) h k ↔ ∃ j, Pays a h j ∧ Pays b j k := by
  simp only [Pays,seq,Flow.compose]
  constructor
  · intro d
    exact ⟨fun p => (d p).choose,fun p => (d p).choose_spec.1,fun p => (d p).choose_spec.2⟩
  · exact fun ⟨j,f,g⟩ p => ⟨j p,f p,g p⟩

theorem frame (d : Pays b h k) (f : Heap) : Pays b (add h f) (add k f) := by
  intro p
  obtain ⟨x,y⟩ := d p
  unfold Flow.rel add
  omega

theorem pays_idle : Pays idle h k ↔ k = h := by
  simp [pays_iff,Enough,idle,funext_iff,rest]

structure Event where
  addr : Nat
  cost : Flow

def charge (e : Event) : Bill := fun p => if p = e.addr then e.cost else ⟨0,0⟩

def step (e : Event) (h : Heap) : Option Heap :=
  if e.cost.need ≤ h e.addr then
    some (fun p => if p = e.addr then h p - e.cost.need + e.cost.give else h p)
  else none

theorem step_exact (e : Event) : step e h = some k ↔ Pays (charge e) h k := by
  rw [pays_iff]
  have d : Enough (charge e) h ↔ e.cost.need ≤ h e.addr := by
    constructor
    · intro g; simpa [charge] using g e.addr
    · intro g p; by_cases a : p = e.addr <;> simp [charge,a,g]
  rw [d]
  unfold step
  split
  · rename_i u
    rw [Option.some.injEq,and_iff_right u,eq_comm]
    have eq : (fun p => if p = e.addr then h p - e.cost.need + e.cost.give else h p)
        = rest (charge e) h := by
      funext p
      by_cases g : p = e.addr <;> simp [rest,charge,g] <;> omega
    rw [eq]
  · rename_i ne; simp [ne]

def bill : List Event → Bill
  | [] => idle
  | e :: es => seq (charge e) (bill es)

def play : List Event → Heap → Option Heap
  | [], h => some h
  | e :: es, h => (step e h).bind (play es)

theorem play_exact (es : List Event) : play es h = some k ↔ Pays (bill es) h k := by
  induction es generalizing h with
  | nil => simp [play,bill,pays_idle,eq_comm]
  | cons e es ih => simp only [play,bill,compose,Option.bind_eq_some_iff,step_exact,ih]

theorem append (l r : List Event) : bill (l ++ r) = seq (bill l) (bill r) := by
  induction l with
  | nil =>
    funext p
    simp [idle,seq,bill,Flow.seq]
  | cons e l ih =>
    funext p
    simp only [List.cons_append,bill,ih,seq,Flow.assoc]

/-- Compare all initial configurations and all final balances. -/
theorem observable :
    (∀ h k, Pays a h k ↔ Pays b h k) ↔ a = b := by
  constructor
  · intro d
    have test (x : Bill) : Pays x (fun p => (x p).need) (fun p => (x p).give) :=
      fun p => ⟨Nat.le_refl _,Nat.add_comm ..⟩
    have i := (d _ _).mp (test a)
    have j := (d _ _).mpr (test b)
    funext p
    obtain ⟨l,r⟩ := i p
    obtain ⟨u,v⟩ := j p
    change (b p).need ≤ (a p).need at l
    change (a p).need ≤ (b p).need at u
    change (a p).need + (b p).give = (a p).give + (b p).need at r
    generalize a p = x at *
    generalize b p = y at *
    cases x; cases y
    simp_all only [Flow.mk.injEq]
    omega
  · rintro rfl; simp
end Binding
