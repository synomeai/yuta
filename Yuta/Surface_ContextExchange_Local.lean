import Yuta.Kernel_Closure_Principle

/-! UK-H69. A context sort can carry a public index and a resource ledger.
Rules, including nullaries, are shared. Hidden carriers need not coincide. -/
namespace Yuta.ContextExchange
open Closure

structure Schema where
  I : Type
  Obs : I → Type
  Op : {k : Nat} → (Fin k → I) → I → Type

variable {S : Schema}
structure Model (S : Schema) where
  X : S.I → Type
  view : ∀ i, X i → S.Obs i
  run : ∀ {k} {d : Fin k → S.I} {i}, S.Op d i → (∀ j, X (d j)) → X i

inductive Client (S : Schema) (V : S.I → Type) : S.I → Type where
  | input {i} (x : V i) : Client S V i
  | call {k} {d : Fin k → S.I} {i} (o : S.Op d i)
      (args : ∀ j, Client S V (d j)) : Client S V i

variable (M N K : Model S) {V : S.I → Type}
abbrev Env (M : Model S) (V : S.I → Type) := ∀ i, V i → M.X i
abbrev Answer (S : Schema) (V : S.I → Type) := ∀ i, Client S V i → S.Obs i

def eval (a : Env M V) : ∀ {i}, Client S V i → M.X i
  | _,.input x => a _ x
  | _,.call o args => M.run o fun j => eval a (args j)

def profile (a : Env M V) : Answer S V := fun i t => M.view i (eval M a t)

abbrev Pairing (M N : Model S) := Σ i, M.X i × N.X i
abbrev Rel (M N : Model S) := Pairing M N → Prop

variable (a : Env M V) (b : Env N V)

/-- No assumption of a largest compatible relation. -/
inductive Layer (P : Rel M N) : Rel M N where
  | input {i} (x : V i) : Layer P ⟨i,a i x,b i x⟩
  | call {k} {d : Fin k → S.I} {i} (o : S.Op d i)
      (x : ∀ j, M.X (d j)) (y : ∀ j, N.X (d j))
      (h : ∀ j, P ⟨d j,x j,y j⟩) : Layer P ⟨i,M.run o x,N.run o y⟩

theorem positive : Mono (Layer M N a b) := by
  intro P Q inc p h
  cases h with
  | input x => exact .input x
  | call o x y r => exact .call o x y (fun j => inc _ (r j))

abbrev Generated := Least (Layer M N a b)
def Agree (p : Pairing M N) := M.view p.1 p.2.1 = N.view p.1 p.2.2
def Safe (P : Rel M N) := Closed (Layer M N a b) P ∧ ∀ p, P p → Agree M N p
def Compatible := ∃ P, Safe M N a b P

theorem generate {i} (t : Client S V i) :
    Generated M N a b ⟨i,eval M a t,eval N b t⟩ := by
  induction t with
  | input x => exact close _ (positive M N a b) (.input x)
  | call o args ih => exact close _ (positive M N a b) (.call o _ _ ih)

/-- Each call has finitely many arguments, even when the sorts are infinite. -/
private theorem assemble {n : Nat} {X : Fin n → Type} {P : ∀ i, X i → Prop}
    (h : ∀ i, ∃ x, P i x) : ∃ f : ∀ i, X i, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := h ⟨0,Nat.zero_lt_succ n⟩
    obtain ⟨f,hf⟩ := ih (X := fun i => X i.succ) (P := fun i => P i.succ) (fun i => h i.succ)
    let args : ∀ i, X i
      | ⟨0,_⟩ => x
      | ⟨j+1,hj⟩ => f ⟨j,Nat.lt_of_succ_lt_succ hj⟩
    refine ⟨args,?_⟩
    rintro ⟨_|j,hj⟩
    · exact hx
    · exact hf ⟨j,Nat.lt_of_succ_lt_succ hj⟩

theorem witness {p} (h : Generated M N a b p) :
    ∃ t : Client S V p.1, eval M a t = p.2.1 ∧ eval N b t = p.2.2 := by
  refine h (fun q => ∃ t : Client S V q.1, eval M a t = q.2.1 ∧ eval N b t = q.2.2) ?_
  intro q r
  cases r with
  | input x => exact ⟨.input x,rfl,rfl⟩
  | call o x y z =>
    obtain ⟨ts,ht⟩ := assemble z
    refine ⟨.call o ts,?_,?_⟩
    · rw [eval]
      exact congrArg (M.run o) (funext fun j => (ht j).1)
    · rw [eval]
      exact congrArg (N.run o) (funext fun j => (ht j).2)

theorem leastTest : Compatible M N a b ↔ ∀ p, Generated M N a b p → Agree M N p := by
  constructor
  · rintro ⟨P,c,ok⟩ p h
    exact ok p (h P c)
  · exact fun h => ⟨_,close _ (positive M N a b),h⟩

/-- A concrete client generates its pair directly. No choice of witnesses is needed. -/
theorem Compatible.observe {M N : Model S} {a : Env M V} {b : Env N V}
    (h : Compatible M N a b) {i} (t : Client S V i) :
    M.view i (eval M a t) = N.view i (eval N b t) :=
  (leastTest M N a b).mp h _ (generate M N a b t)

theorem local_iff : Compatible M N a b ↔ profile M a = profile N b := by
  refine ⟨fun h => funext fun _ => funext fun t => h.observe t,fun eq => ?_⟩
  apply (leastTest M N a b).mpr
  intro p h
  obtain ⟨t,l,r⟩ := witness M N a b h
  unfold Agree
  rw [← l,← r]
  exact congrFun (congrFun eq p.1) t

/-- This is inclusion of images in a common space, even for distinct carriers. -/
def Included (V : S.I → Type) :=
  ∀ q : Answer S V, (∃ a, profile M a = q) → ∃ b, profile N b = q

def diag (M : Model S) : Env M M.X := fun _ x => x
def Exchange := ∃ f : Env N M.X, Compatible M N (diag M) f

/-- An operation-preserving map suffices for compatibility. Arbitrary
compatible maps need only preserve observations, not the underlying values. -/
theorem Compatible.ofHom {M N : Model S} {f : Env N M.X}
    (read : ∀ i x, M.view i x = N.view i (f i x))
    (run : ∀ {k} {d : Fin k → S.I} {i} (o : S.Op d i) (x : ∀ j, M.X (d j)),
      f i (M.run o x) = N.run o (fun j => f (d j) (x j))) :
    Compatible M N (diag M) f := by
  refine ⟨fun p => f p.1 p.2.1 = p.2.2,?_,?_⟩
  · intro p h
    cases h with
    | input => rfl
    | call o x y e => exact (run o x).trans (congrArg (N.run o) (funext e))
  · rintro ⟨i,x,y⟩ h
    exact (read i x).trans (congrArg (N.view i) h)

theorem reuse {f : Env N M.X} (ok : Compatible M N (diag M) f) :
    Compatible M N a (fun i x => f i (a i x)) := by
  obtain ⟨P,c,v⟩ := ok
  refine ⟨P,?_,v⟩
  intro q r
  cases r with
  | input x => exact c (.input (a _ x))
  | call o x y z => exact c (.call o x y z)

theorem Exchange.included {M N : Model S} (h : Exchange M N) (W : S.I → Type) :
    Included M N W := by
  obtain ⟨f,h⟩ := h
  rintro _ ⟨e,rfl⟩
  exact ⟨_,((local_iff _ _ _ _).mp (reuse M N e h)).symm⟩

theorem universal : Exchange M N ↔ Included M N M.X := by
  refine ⟨fun h => h.included _,fun h => ?_⟩
  obtain ⟨f,e⟩ := h _ ⟨diag M,rfl⟩
  exact ⟨f,(local_iff _ _ _ _).mpr e.symm⟩

theorem every : Exchange M N ↔ ∀ W : S.I → Type, Included M N W :=
  ⟨Exchange.included,fun h => (universal M N).mpr (h M.X)⟩

theorem compose {f : Env N M.X} {g : Env K N.X}
    (l : Compatible M N (diag M) f) (r : Compatible N K (diag N) g) :
    Compatible M K (diag M) (fun i x => g i (f i x)) :=
  (local_iff _ _ _ _).mpr (((local_iff _ _ _ _).mp l).trans
    ((local_iff _ _ _ _).mp (reuse N K f r)))

end Yuta.ContextExchange
