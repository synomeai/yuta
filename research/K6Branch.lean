import research.K6Handoff

namespace Research.K6.Branch
open Yuta.K1 Yuta.Mixed

-- A finite control tree. Charge the condition before entering the choice.
inductive Cost (n : Nat) where
  | use (v : Demand n)
  | seq (l r : Cost n)
  | alt (l r : Cost n)

variable {n m : Nat}

inductive Runs : Cost n → Demand n → Prop where
  | use : Runs (.use v) v
  | seq : Runs l v → Runs r w → Runs (.seq l r) (fun i => v i + w i)
  | left : Runs l v → Runs (.alt l r) v
  | right : Runs r v → Runs (.alt l r) v

abbrev Range := Nat × Nat
def boundsAt (i : Fin n) (c : Fin 2) : Cost n → Range
  | .use v => let a := rank ((v i).get c); (a,a)
  | .seq l r =>
    let x := boundsAt i c l
    let y := boundsAt i c r
    (min 2 (x.1+y.1),min 2 (x.2+y.2))
  | .alt l r =>
    let x := boundsAt i c l
    let y := boundsAt i c r
    (min x.1 y.1,max x.2 y.2)

def Fits (g : Env n) (t : Cost n) : Prop := ∀ i c,
  rank ((lo (g i)).get c) ≤ (boundsAt i c t).1 ∧
  (boundsAt i c t).2 ≤ rank ((hi (g i)).get c)

instance (g : Env n) (t : Cost n) : Decidable (Fits g t) := by
  unfold Fits
  infer_instance

def check (g : Env n) (t : Cost n) := decide (Fits g t)

theorem rankAdd (x y : D) (c) :
    rank ((x+y).get c) = min 2 (rank (x.get c) + rank (y.get c)) := by
  change rank (x.get c + y.get c) = _
  cases x.get c <;> cases y.get c <;> rfl

theorem between {t : Cost n} {v} (h : Runs t v) (i : Fin n) (c) :
    (boundsAt i c t).1 ≤ rank ((v i).get c) ∧
    rank ((v i).get c) ≤ (boundsAt i c t).2 := by
  induction h with
  | use => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | seq _ _ l r => simp only [boundsAt,rankAdd]; omega
  | left _ ih | right _ ih => simp only [boundsAt]; omega

-- The paths attaining the extrema may differ between slots and channels.
theorem attained (t : Cost n) (i : Fin n) (c) :
    (∃ u, Runs t u ∧ rank ((u i).get c) = (boundsAt i c t).1) ∧
    (∃ v, Runs t v ∧ rank ((v i).get c) = (boundsAt i c t).2) := by
  induction t with
  | use v => exact ⟨⟨v,.use,rfl⟩,⟨v,.use,rfl⟩⟩
  | seq l r a b =>
    obtain ⟨⟨_,lu,lo1⟩,⟨_,lv,hi1⟩⟩ := a
    obtain ⟨⟨_,ru,lo2⟩,⟨_,rv,hi2⟩⟩ := b
    exact ⟨⟨_,.seq lu ru,by simp only [rankAdd,boundsAt,lo1,lo2]⟩,
      ⟨_,.seq lv rv,by simp only [rankAdd,boundsAt,hi1,hi2]⟩⟩
  | alt l r a b =>
    obtain ⟨⟨_,lu,lo1⟩,⟨_,lv,hi1⟩⟩ := a
    obtain ⟨⟨_,ru,lo2⟩,⟨_,rv,hi2⟩⟩ := b
    constructor
    · by_cases le : (boundsAt i c l).1 ≤ (boundsAt i c r).1
      · exact ⟨_,.left lu,by simp only [boundsAt]; omega⟩
      · exact ⟨_,.right ru,by simp only [boundsAt]; omega⟩
    · by_cases le : (boundsAt i c l).2 ≥ (boundsAt i c r).2
      · exact ⟨_,.left lv,by simp only [boundsAt]; omega⟩
      · exact ⟨_,.right rv,by simp only [boundsAt]; omega⟩

theorem exactCheck (g : Env n) (t : Cost n) :
    check g t = true ↔ ∀ v, Runs t v → OK g v := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro h v run
    exact ⟨fun i c => Nat.le_trans (h i c).1 (between run i c).1,
      fun i c => Nat.le_trans (between run i c).2 (h i c).2⟩
  · intro h i c
    obtain ⟨⟨u,a,ea⟩,⟨v,b,eb⟩⟩ := attained t i c
    rw [← ea,← eb]
    exact ⟨(h u a).1 i c,(h v b).2 i c⟩

def subst (M : Mat D m n) : Cost n → Cost m
  | .use v => .use (act M v)
  | .seq l r => .seq (subst M l) (subst M r)
  | .alt l r => .alt (subst M l) (subst M r)

theorem image (M : Mat D m n) (t : Cost n) {w} (h : Runs (subst M t) w) :
    ∃ v, Runs t v ∧ w = act M v := by
  induction t generalizing w with
  | use v => cases h; exact ⟨_,.use,rfl⟩
  | seq l r a b =>
    cases h with
    | seq x y =>
      obtain ⟨_,u,rfl⟩ := a x
      obtain ⟨_,v,rfl⟩ := b y
      exact ⟨_,.seq u v,(act_add _ _ _).symm⟩
  | alt l r a b =>
    cases h with
    | left x => obtain ⟨_,u,e⟩ := a x; exact ⟨_,.left u,e⟩
    | right y => obtain ⟨_,v,e⟩ := b y; exact ⟨_,.right v,e⟩

theorem preserved {g : Env n} {h : Env m} {M : Mat D m n} {t : Cost n}
    (fit : Maps g h M) (ok : check g t = true) : check h (subst M t) = true := by
  apply (exactCheck _ _).mpr
  intro w path
  obtain ⟨v,run,rfl⟩ := image M t path
  exact fit v ((exactCheck _ _).mp ok _ run)

theorem mapRun (M : Mat D m n) {t : Cost n} {v} (path : Runs t v) :
    Runs (subst M t) (act M v) := by
  induction path with
  | use => exact .use
  | seq _ _ l r => rw [act_add]; exact .seq l r
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

section
open Yuta.K2 Yuta.K2.Conv
-- When a path is realized by a K2 term, use its actual typing and flow.
-- No claim is made that an arbitrary cost tree synthesizes such terms.
theorem typedPath {Γ : Ctx n} {Δ : Ctx m} {σ : Sub n m} {M : Mat D m n} {P}
    {t : Cost n} {v} {a A : Term n} {p}
    (ok : Branch.check (modes Γ) t = true) (path : Runs t v)
    (ctx : Context Γ) (ty : Typed Γ a A) (flow : Flow Γ a v p)
    (target : Context Δ) (tr : Transport Γ Δ σ M P) (fit : Maps (modes Γ) (modes Δ) M) :
    Runs (subst M t) (act M v) ∧
    ∃ U, Join U (sub σ A) ∧ Summary Δ (sub σ a) U (act M v) (p.sub P) := by
  have budget := (exactCheck _ _).mp ok _ path
  have term : Summary Γ a A v p := ⟨ctx,ty,flow,budget⟩
  exact ⟨mapRun M path,term.subst target tr (fit _ budget)⟩
end

namespace Client
open Handoff Linked K5 Yuta.K2 Yuta.K2.Conv.Strategy

-- Slot 0 is the release right. Slot 1 is the live length.
def env : Env 2 := Fin.cases .linear (fun _ => .reuse)

inductive Arm where
  | close | first | lose | twice
  deriving DecidableEq

def armCost : Arm → Cost 2
  | .close => .use (basis 0)
  | .first => .seq (.use (basis 1)) (.use (basis 0))
  | .lose => .use (fun _ => 0)
  | .twice => .seq (.use (basis 0)) (.use (basis 0))

structure Plan where
  empty : Arm
  positive : Arm

def cost (p : Plan) : Cost 2 :=
  .seq (.use (basis 1)) (.alt (armCost p.empty) (armCost p.positive))

def select (p : Plan) (k : Nat) := if k = 0 then p.empty else p.positive

theorem linear (p : Plan) (ok : check env (cost p) = true) (k : Nat) :
    select p k = .close ∨ select p k = .first := by
  have valid : ∀ l r, check env (cost ⟨l,r⟩) = true →
      (l = .close ∨ l = .first) ∧ (r = .close ∨ r = .first) := by
    intro l r
    cases l <;> cases r <;> decide
  unfold select
  split
  · exact (valid _ _ ok).1
  · exact (valid _ _ ok).2

-- Work is observed separately from the K5 allocation/release trace.
inductive Observation where
  | denied | skipped | byte (v : UInt8)
  deriving DecidableEq

def finish (b : Provider) (d : Packet 2) (k : Nat) (h : Handle)
    (arm : Arm) (bytes : Array UInt8) : Option (Observation × Result) :=
  match arm with
  | .close => some (.skipped, discharge b d k (some (k,h)))
  | .first => do
    let v ← bytes[0]?
    return (.byte v,discharge b d k (some (k,h)))
  | .lose | .twice => none

variable {s : Policy} {t : Term 4} {b : Provider} {g : Goal}

-- Index safety is a separate obligation from ownership.
def ready (p : Plan) := check env (cost p) && decide (p.empty ≠ .first)

-- Check both arms before allocation, dispatch on the returned length.
def run (binding : Binding g b) (receiver : Receiver s t) (p : Plan)
    (a : Packet 1) (addr : Nat) {k} (bytes : Vector UInt8 k) :
    Option (Observation × Result) := do
  guard (ready p)
  match request binding.entry a addr k with
  | .denied old => return (.denied,.done ([.alloc binding.entry addr k none],old))
  | .granted d =>
    let (len,h) ← resolve receiver.refs (table k (d.slots 0))
    finish binding.entry d len h (select p len) bytes.toArray

def readFirst : Plan := ⟨.close,.first⟩
def expectedByte {k} (bytes : Vector UInt8 k) : Observation :=
  if h : k = 0 then .skipped else .byte (bytes[0]'(by omega))

theorem runRead (binding : Binding g b) (receiver : Receiver s t)
    (a : Packet 1) (addr : Nat) {k} (bytes : Vector UInt8 k) :
    run binding receiver readFirst a addr bytes =
      some ((match request b a addr k with
        | .denied _ => Observation.denied
        | .granted _ => expectedByte bytes),Handoff.run binding receiver a addr k) := by
  unfold run Handoff.run
  rw [binding.selected,receiver.exactSlots]
  have fields (d : Packet 2) : resolve (1,0) (table k (d.slots 0)) =
      some (k,d.slots 0) := rfl
  cases request b a addr k with
  | denied => rfl
  | granted d =>
    cases k with
    | zero => rfl
    | succ k =>
      simp [fields,select,readFirst,finish,expectedByte]
      rfl

theorem validRun (binding : Binding g b) (receiver : Receiver s t)
    {p : Plan} (ok : ready p = true) {a : Packet 1} {f} (valid : Backed (ctx 0) a f)
    (addr : Nat) {k} (bytes : Vector UInt8 k) :
    ∃ obs tr out, run binding receiver p a addr bytes = some (obs,.done (tr,out)) ∧
      Backed (ctx 0) out f ∧ out.slots 0 = a.slots 0 := by
  obtain ⟨tr,out,h,backed,old⟩ := Handoff.restores binding receiver valid addr k
  suffices ∃ obs, run binding receiver p a addr bytes =
      some (obs,Handoff.run binding receiver a addr k) by
    obtain ⟨obs,e⟩ := this
    exact ⟨obs,tr,out,by rw [e,h],backed,old⟩
  have fields (d : Packet 2) : resolve receiver.refs (table k (d.slots 0)) =
      some (k,d.slots 0) := by rw [receiver.exactSlots]; rfl
  unfold run Handoff.run
  simp only [ok,guard,ite_true,pure]
  cases request binding.entry a addr k with
  | denied => exact ⟨.denied,rfl⟩
  | granted d =>
    simp only [fields,bind,Option.bind]
    have checks := Bool.and_eq_true_iff.mp ok
    rcases linear p checks.1 k with close|first
    · rw [close]; exact ⟨.skipped,rfl⟩
    · have pos : k ≠ 0 := by
        intro e
        simp [select,e] at first
        exact (of_decide_eq_true checks.2) first
      have lt : 0 < bytes.toArray.size := by simp; omega
      rw [first]
      exact ⟨.byte bytes.toArray[0],by simp only [finish,Array.getElem?_eq_getElem lt]; rfl⟩

theorem exchange (binding : Binding g b) (left : Receiver s t)
    {s' : Policy} {t' : Term 4} (right : Receiver s' t')
    {a : Packet 1} {f} (valid : Backed (ctx 0) a f) (addr : Nat) {k}
    (bytes : Vector UInt8 k) :
    run binding left readFirst a addr bytes = run binding right readFirst a addr bytes := by
  rw [runRead,runRead,Handoff.swap binding left right valid]

end Client
end Research.K6.Branch
