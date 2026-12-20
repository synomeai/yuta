import K2
import research.Ownership

/-! A concrete fragment: one linear slot per locally owned cell. The slot
    type is the client's interface, not evidence of an address or generation. -/
namespace Research.Linked
open Ownership Yuta.K2 Yuta.K2.Conv Yuta.K1 Yuta.Mixed

structure Handle where
  addr : Addr
  gen : Gen
  deriving DecidableEq

structure Packet (n : Nat) where
  heap : Heap
  localRights : Rights
  slots : Fin n → Handle

variable {n m : Nat} {Γ : Ctx n} {a : Packet n} {frame : Rights}

structure Backed (Γ : Ctx n) (a : Packet n) (frame : Rights) : Prop where
  ctx : Context Γ
  valid : Valid a.heap a.localRights frame
  linear : ∀ i, modes Γ i = .linear
  holds : ∀ i, a.localRights (a.slots i).addr = some (a.slots i).gen
  distinct : ∀ i j, (a.slots i).addr = (a.slots j).addr → i = j
  complete : ∀ p g, a.localRights p = some g → ∃ i, a.slots i = ⟨p,g⟩

inductive Reply (n : Nat) where
  | denied (old : Packet n)
  | granted (out : Packet (n+1))

def grant (a : Packet n) (p : Addr) (v : Nat) : Reply n :=
  match alloc a.heap a.localRights p v with
  | none => .denied a
  | some (h,b) => .granted ⟨h,b,Fin.cases ⟨p,(a.heap p).gen⟩ a.slots⟩

def ResultOK (Γ : Ctx n) (A : Term n) (a : Packet n) (frame : Rights)
    (p : Addr) (v : Nat) : Reply n → Prop
  | .denied old => old = a ∧ Backed Γ old frame ∧ (a.heap p).value.isSome = true
  | .granted out => Backed (.bind Γ .linear A) out frame ∧
      out.slots 0 = ⟨p,(a.heap p).gen⟩ ∧ (∀ i, out.slots i.succ = a.slots i) ∧
      (out.heap p).value = some v ∧ (∀ i, i ≠ p → out.heap i = a.heap i) ∧
      ∀ z, alloc out.heap out.localRights p z = none

theorem grantOK (s : Backed Γ a frame) {A S : Term n}
    (ty : Typed Γ A S) (level : Path S (.univ l)) (p v : Nat) :
    ResultOK Γ A a frame p v (grant a p v) := by
  unfold grant
  cases e : alloc a.heap a.localRights p v with
  | none =>
    refine ⟨rfl,s,?_⟩
    unfold alloc at e
    split at e <;> first | assumption | contradiction
  | some pair =>
    obtain ⟨h,b⟩ := pair
    obtain ⟨safe,fresh,val,rest⟩ := allocValid s.valid e
    have apart (i : Fin n) : (a.slots i).addr ≠ p := by
      intro eq
      obtain ⟨_,_,full⟩ := current s.valid (s.holds i)
      rw [eq] at full
      simp [alloc,full] at e
    refine ⟨⟨.bind s.ctx ty level ⟨_,.refl,rfl⟩,safe,?_,?_,?_,?_⟩,
      rfl,fun _ => rfl,val,fun i ne => (rest i ne).1,fun _ => noReissue e⟩
    · intro i; cases i using Fin.cases with
      | zero => rfl
      | succ i => exact s.linear i
    · intro i; cases i using Fin.cases with
      | zero => exact fresh
      | succ i => exact (rest _ (apart i)).2.trans (s.holds i)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cases_zero,Fin.cases_succ,Fin.succ_inj]
      · exact fun _ => True.intro
      · exact fun h => (apart _ h.symm).elim
      · exact fun h => (apart _ h).elim
      · exact s.distinct _ _
    · intro q g held
      by_cases eq : q = p
      · subst q
        change b p = some g at held
        rw [fresh] at held
        cases held; exact ⟨0,rfl⟩
      · obtain ⟨i,hi⟩ := s.complete q g ((rest q eq).2.symm.trans held)
        exact ⟨i.succ,hi⟩

-- The client can actually release the head, leaving precisely the tail.
def pop (a : Packet (n+1)) : Packet n :=
  ⟨free a.heap (a.slots 0).addr, put a.localRights (a.slots 0).addr none,
   fun i => a.slots i.succ⟩

theorem popOK {a : Packet (n+1)} {A : Term n} (s : Backed (.bind Γ .linear A) a frame) :
    Backed Γ (pop a) frame ∧ (pop a).localRights (a.slots 0).addr = none ∧
      ((pop a).heap (a.slots 0).addr).gen = (a.slots 0).gen + 1 := by
  have ctx : Context Γ := by cases s.ctx; assumption
  have apart (i : Fin n) : (a.slots i.succ).addr ≠ (a.slots 0).addr :=
    fun eq => Fin.succ_ne_zero _ (s.distinct _ _ eq)
  refine ⟨⟨ctx,release s.valid (s.holds 0),fun i => s.linear i.succ,?_,
    fun i j eq => Fin.succ_inj.mp (s.distinct i.succ j.succ eq),?_⟩,by simp [pop,put],?_⟩
  · intro i; simp [pop,put,apart i,s.holds i.succ]
  · intro p g held
    by_cases eq : p = (a.slots 0).addr
    · simp [pop,put,eq] at held
    simp [pop,put,eq] at held
    obtain ⟨i,hi⟩ := s.complete p g held
    cases i using Fin.cases with
    | zero => exact (eq (congrArg Handle.addr hi).symm).elim
    | succ i => exact ⟨i,hi⟩
  · simp [pop,free,put,(current s.valid (s.holds 0)).1]

-- The correspondence is an exact accounting statement for any K3 transport
-- into the returned packet. It makes no claim about arbitrary foreign code.
theorem link (s : Backed Γ a frame) {Δ : Ctx m} {t T : Term m}
    {d : Demand m} {p : Plan m} {σ : Sub m n} {M : Mat D n m} {P : Fin m → Plan n}
    (h : Summary Δ t T d p) (w : Transport Δ Γ σ M P)
    (ok : OK (modes Γ) (act M d)) :
    ∃ U, Yuta.K2.Join U (sub σ T) ∧ Summary Γ (sub σ t) U (act M d) (p.sub P) ∧
      ∀ addr g, a.localRights addr = some g →
        ∃ i, a.slots i = ⟨addr,g⟩ ∧ act M d i = 1 ∧
          ∀ j, (a.slots j).addr = addr → j = i := by
  obtain ⟨_,eq,subbed⟩ := h.subst s.ctx w ok
  refine ⟨_,eq,subbed,?_⟩
  intro addr g held
  obtain ⟨i,e⟩ := s.complete _ _ held
  have exactUse := Within.exact (q := act M d i)
    (fun c => ⟨ok.1 i c,ok.2 i c⟩) (.inl (s.linear i))
  rw [s.linear] at exactUse
  exact ⟨i,e,exactUse,fun j a => s.distinct j i (by rw [e]; exact a)⟩

end Research.Linked
