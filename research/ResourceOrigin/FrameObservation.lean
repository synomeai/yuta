import Yuta.Ownership.Ownership
/-! Biorthogonality for exclusive frames and unbranched physical traces.
The observations check enabledness only. No Grant or typing imports. -/
namespace Research.Ownership.Observation

def polar {X Y : Type} (r : X → Y → Prop) (P : X → Prop) (y : Y) := ∀ x, P x → r x y
def cl {X Y : Type} (r : X → Y → Prop) (P : X → Prop) :=
  polar (fun y x => r x y) (polar r P)
variable {X Y : Type} (r : X → Y → Prop) (P : X → Prop)
theorem extens : ∀ x, P x → cl r P x := fun x h _ k => k x h
theorem exactTests : polar r (cl r P) = polar r P := by
  funext y; apply propext
  exact ⟨fun h x k => h x (extens _ _ x k),fun h x k => k y h⟩
theorem idem : cl r (cl r P) = cl r P := by unfold cl; rw [show polar r (polar (fun y x => r x y) (polar r P)) = polar r P from exactTests r P]
theorem principal (x z : X) :
    cl r (fun u => u = x) z ↔ ∀ y, r x y → r z y :=
  ⟨fun h y g => h y (by rintro _ rfl; exact g), fun h y g => h y (g x rfl)⟩

theorem frameClosure (A : Rights → Prop) (a : Rights) :
    cl Joinable A a ↔ ∀ p, (∀ b, A b → b p = none) → a p = none := by
  constructor
  · intro h p k
    exact (Joinable.ticket_iff (g := 0)).mp (h _ fun b hb => Joinable.ticket_iff.mpr (k b hb))
  · intro h b k; rw [Joinable.iff_disjoint]; intro p
    by_cases e : b p = none
    · exact .inr e
    · exact .inl (h p fun c hc => ((Joinable.iff_disjoint _ _).mp (k c hc) p).resolve_right e)
theorem duplicate (a : Rights) : Joinable a a ↔ a = noneHeld := by
  rw [Joinable.iff_disjoint]; constructor
  · intro h; funext p; exact (h p).elim id id
  · rintro rfl p; exact .inl rfl

structure State where
  h : Heap
  a : Rights
inductive Cmd where
  | issue (p : Addr) (v : Nat)
  | store (p : Addr) (v : Nat)
  | dispose (p : Addr)
  | swap (p q : Addr)
def vac (s : State) (p : Addr) := (s.h p).value = none
def own (s : State) (p : Addr) := s.a p ≠ none
def enabled (s : State) : Cmd → Prop
 | .issue p _ => vac s p
 | .store p _ | .dispose p => own s p
 | .swap p q => own s p ∧ own s q ∧ p ≠ q
def after (s : State) : Cmd → State
 | .issue p v => ⟨put s.h p ⟨(s.h p).gen,some v⟩,put s.a p (some (s.h p).gen)⟩
 | .store p v => ⟨write s.h p v,s.a⟩
 | .dispose p => ⟨free s.h p,put s.a p none⟩
 | .swap p q => ⟨exchange s.h p q,s.a⟩
def safe (s : State) : List Cmd → Prop
 | [] => True
 | c::cs => enabled s c ∧ safe (after s c) cs
theorem actual (s : State) (c : Cmd) (e : enabled s c) :
    Step s.h s.a (after s c).h (after s c).a := by
  have got (p) (h : own s p) : ∃ g, s.a p = some g := Option.ne_none_iff_exists'.mp h
  cases c with
  | issue p v =>
    exact .issue (p := p) (v := v) (alloc_iff.mpr ⟨e,rfl,rfl⟩)
  | store p v => obtain ⟨g,h⟩ := got p e; exact .store h
  | dispose p => obtain ⟨g,h⟩ := got p e; exact .dispose h
  | swap p q =>
    obtain ⟨g,h⟩ := got p e.1
    obtain ⟨j,k⟩ := got q e.2.1
    exact .swap h k e.2.2

variable {I : Type} [Nonempty I]
def covers (f : I → State) (s : State) :=
  (∀ p, (∀ i, vac (f i) p) → vac s p) ∧ (∀ p, (∀ i, own (f i) p) → own s p)
theorem push {f : I → State} {s : State} (h : covers f s) (c : Cmd) :
    covers (fun i => after (f i) c) (after s c) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rcases h with ⟨v,w⟩
  unfold covers
  constructor <;> intro j k
  · cases c with
    | issue p _ | store p _ | dispose p =>
      by_cases eq : j = p
      · simp [vac,after,put,write,free,eq] at *
      · exact (by simpa [vac,after,put,write,free,eq] using v j (by simpa [vac,after,put,write,free,eq] using k))
    | swap p q =>
      by_cases e : j = q
      · simpa [vac,after,exchange,put,e] using v p (by simpa [vac,after,exchange,put,e] using k)
      by_cases a : j = p
      · subst j; simpa [vac,after,exchange,put,e] using v q (by simpa [vac,after,exchange,put,e] using k)
      · simpa [vac,after,exchange,put,e,a] using v j (by simpa [vac,after,exchange,put,e,a] using k)
  · cases c with
    | issue p _ | dispose p =>
      by_cases e : j = p
      · simp [own,after,put,e] at *
      · simpa [own,after,put,e] using w j (by simpa [own,after,put,e] using k)
    | _ => exact w j k
theorem common {f : I → State} {s : State} :
    (∀ cs, (∀ i, safe (f i) cs) → safe s cs) ↔ covers f s := by
  constructor
  · intro h
    exact ⟨fun p k => (h [.issue p 0] fun i => ⟨k i,trivial⟩).1,
      fun p k => (h [.dispose p] fun i => ⟨k i,trivial⟩).1⟩
  · intro h cs
    induction cs generalizing f s with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      intro k
      refine ⟨?_,ih (push h c) (fun i => (k i).2)⟩
      cases c with
      | issue p _ => exact h.1 p (fun i => (k i).1)
      | store p _ | dispose p => exact h.2 p (fun i => (k i).1)
      | swap p q =>
        obtain ⟨j⟩ := ‹Nonempty I›
        exact ⟨h.2 p (fun i => (k i).1.1),h.2 q (fun i => (k i).1.2.1),(k j).1.2.2⟩
theorem operational (A : State → Prop) (s : State) :
    cl safe A s ↔ (∃ t, A t) ∧
    (∀ p, (∀ t, A t → vac t p) → vac s p) ∧ (∀ p, (∀ t, A t → own t p) → own s p) := by
  by_cases e : ∃ t, A t
  · letI : Nonempty {t // A t} := ⟨⟨e.choose,e.choose_spec⟩⟩
    simpa [cl,polar,covers,e] using (common (f := fun t : {t // A t} => t.val) (s := s))
  · constructor
    · intro h
      have k := h [.swap 0 0] (fun t a => (e ⟨t,a⟩).elim)
      exact (k.1.2.2 rfl).elim
    · exact fun k => (e k.1).elim
#print axioms operational
#print axioms duplicate
#print axioms frameClosure
#print axioms actual

def finish (s : State) (cs : List Cmd) := cs.foldl after s

theorem execution {s : State} {cs : List Cmd} (ok : safe s cs) :
    Trace s.h s.a (finish s cs).h (finish s cs).a := by
  induction cs generalizing s with
  | nil => exact .done
  | cons c cs ih => exact .more (actual _ _ ok.1) (ih ok.2)

theorem safe_append {s : State} {xs ys : List Cmd} :
    safe s (xs ++ ys) ↔ safe s xs ∧ safe (finish s xs) ys := by
  induction xs generalizing s with
  | nil => simp [safe,finish]
  | cons c cs ih => simp only [List.cons_append,safe,ih,and_assoc,finish,List.foldl_cons]

def emptyS : State := ⟨empty,noneHeld⟩
def heap0 := put empty 0 ⟨0,some 0⟩
def extS : State := ⟨heap0,noneHeld⟩
def mine : State := ⟨heap0,ticket 0 0⟩
def A (s : State) := s = emptyS ∨ s = extS
def valid (s : State) := ∃ f, Valid s.h s.a f
theorem validAll : valid emptyS ∧ valid extS ∧ valid mine := by
  have h := (allocValid initial (show alloc empty noneHeld 0 0 = some (heap0,mine.a) from rfl)).1
  exact ⟨⟨_,initial⟩,⟨_,h.comm⟩,⟨_,h⟩⟩
theorem gap : cl safe A mine ∧ (∀ s, A s → Joinable s.a s.a) ∧ ¬Joinable mine.a mine.a := by
  refine ⟨(operational A mine).mpr ⟨⟨emptyS,.inl rfl⟩,?_,?_⟩,?_,?_⟩
  · exact fun p k => k extS (.inr rfl)
  · intro p k; exact (k emptyS (.inl rfl) rfl).elim
  · rintro s (rfl|rfl) <;> exact (duplicate _).mpr rfl
  · intro h
    exact (by decide : mine.a 0 ≠ none) (congrFun ((duplicate _).mp h) 0)
theorem repeatWrite (s : State) (p v n : Nat) (h : own s p) :
    safe s (List.replicate n (.store p v)) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => rw [List.replicate_succ]; exact ⟨h, ih _ h⟩
theorem noRepeatFree (s : State) (p : Addr) :
    ¬safe s [.dispose p,.dispose p] := by simp [safe,enabled,own,after,put]
#print axioms validAll
#print axioms gap
#print axioms repeatWrite
#print axioms noRepeatFree
#print axioms idem
#print axioms exactTests

def both (s : State) : Sum (List Cmd) Rights → Prop
 | .inl cs => safe s cs
 | .inr f => Joinable s.a f
theorem joint (P : State → Prop) (s : State) :
    cl both P s ↔ cl safe P s ∧ (∀ p, (∀ t, P t → t.a p = none) → s.a p = none) := by
  let R := fun a => ∃ t, P t ∧ t.a = a
  have h : cl both P s ↔ cl safe P s ∧ cl Joinable R s.a := by
    constructor
    · intro z
      refine ⟨fun w k => z (.inl w) k,fun f k => z (.inr f) (fun t g => k _ ⟨t,g,rfl⟩)⟩
    · rintro ⟨a,b⟩ (w|f) k
      · exact a w k
      · apply b f; rintro _ ⟨t,g,rfl⟩; exact k t g
  rw [h,frameClosure]
  simp [R]
theorem jointCopy (P : State → Prop) (s : State) (e : cl both P s)
    (c : ∀ t, P t → Joinable t.a t.a) : Joinable s.a s.a := by
  apply (duplicate _).mpr; funext p
  exact ((joint P s).mp e).2 p fun t h => congrFun ((duplicate _).mp (c t h)) p
theorem strict : ¬cl both A mine := fun h => gap.2.2 (jointCopy _ _ h gap.2.1)
#print axioms joint
#print axioms jointCopy
#print axioms strict

end Research.Ownership.Observation
