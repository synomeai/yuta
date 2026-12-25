import research.B64Derive.Boundary

namespace B64Compose
open YutaCore YutaUsage YutaRun B64Derive

abbrev lin := Mode.pass .linear
abbrev Stock := Measure → Nat

-- Full and runtime representations of the same value. A single stock
-- function records all choices of measurement, including individual origins.
structure Packet (x : Full) (v : Value) (w : Stock) : Prop where
  sim : Sim true x v
  own : ∀ μ, Own μ v (w μ)

variable {n : Nat} {Γ : Ctx n} {A B C : Term n}
  {g : List Full} {h : List Value} {x y : Full} {v : Value} {w : Stock}

-- The ambient context is fixed across the chain. Only indices and
-- unrestricted bindings can be shared across invocations.
structure Ambient (Γ : Ctx n) (g : List Full) (h : List Value) : Prop where
  share : ∀ i, unrestricted (modes Γ i) = true
  rep : Represents Γ g h
  fullLength : g.length = n
  stock : ∀ μ, Admitted Γ μ h (fun _ => 0)

def single (a : Nat) := push a (fun _ => 0)

theorem totalSingle (a n : Nat) : total (single a) (n+1) = a := by
  induction n with
  | zero => simp [B64Derive.total,single,push]
  | succ n ih => rw [B64Derive.total,ih]; rfl

theorem handoff (base : Ambient Γ g h) (a : Term n) (u : Packet x v w) :
    Represents (.bind Γ lin a) (x::g) (v::h) ∧
    ∀ μ, Admitted (.bind Γ lin a) μ (v::h) (single (w μ)) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => base.rep j) i
    exact fun _ => u.sim
  · intro μ
    have env := base.stock μ
    refine ⟨env.1.extend (u.own μ),by simp [env.2.1],?_⟩
    intro i
    refine Fin.cases (fun _ => rfl) ?_ i
    intro j ne
    exact absurd rfl ne

-- A and B are in the very same telescope. A stage may change the type,
-- but B cannot refer to the consumed input outside its scope.
structure Stage (Γ : Ctx n) (A B : Term n) where
  fuel : Nat
  term : Term (n+1)
  plan : Plan (n+1)
  code : Code
  ok : YutaCheck.check fuel (.bind Γ lin A) term (wk B) = .ok plan
  emitted : emit plan = some code
  gate : fragment plan = true

theorem stageSafe (s : Stage Γ A B) (base : Ambient Γ g h)
    (input : Packet x v w) (src : Before (x::g) s.plan y) :
    ∃ z, Packet y z w ∧ ∃ m, ∀ k ≥ m, eval k (v::h) s.code = .ok z := by
  obtain ⟨rep,env⟩ := handoff base A input
  obtain ⟨z,sim,runs,owns⟩ := automatic s.ok s.emitted s.gate rep src
  refine ⟨z,⟨sim,fun μ => ?_⟩,runs⟩
  simpa only [totalSingle] using owns μ _ (env μ)

inductive Chain (Γ : Ctx n) : Term n → Term n → Type where
  | nil {A : Term n} : Chain Γ A A
  | cons {A B C : Term n} : Stage Γ A B → Chain Γ B C → Chain Γ A C

namespace Chain

def drive (k : Nat) (h : List Value) : {A B : Term n} → Chain Γ A B → Value → YutaRun.E Value
  | _,_,.nil,v => .ok v
  | _,_,.cons s rest,v => do drive k h rest (← eval k (v::h) s.code)

inductive Trace (g : List Full) : {A B : Term n} → Chain Γ A B → Full → Full → Prop where
  | nil {A : Term n} {x : Full} : Trace g (.nil (A := A)) x x
  | cons {A B C : Term n} {x y z : Full} {s : Stage Γ A B} {rest : Chain Γ B C} :
      Before (x::g) s.plan y → Trace g rest y z → Trace g (.cons s rest) x z

theorem transfer {p : Chain Γ A B} (base : Ambient Γ g h)
    (input : Packet x v w) (src : Trace g p x y) :
    ∃ z, Packet y z w ∧ ∃ m, ∀ k ≥ m, drive k h p v = .ok z := by
  induction src generalizing v with
  | nil => exact ⟨_,input,0,fun _ _ => rfl⟩
  | @cons _ _ _ _ _ _ s rest first _ ih =>
    obtain ⟨mid,pkt,i,ri⟩ := stageSafe s base input first
    obtain ⟨z,out,j,rj⟩ := ih pkt
    refine ⟨z,out,max i j,fun k bound => ?_⟩
    rw [drive,ri k (by omega)]
    exact rj k (by omega)

end Chain

abbrev Inv := Full → Prop

-- A local contract is about the unprojected plan only. It does not
-- assume anything about VM execution or resource accounting.
def Meets (g : List Full) (s : Stage Γ A B) (P Q : Inv) :=
  ∀ x, P x → ∃ y, Before (x::g) s.plan y ∧ Q y

namespace Chain
inductive Ready (g : List Full) :
    {A B : Term n} → Chain Γ A B → Inv → Inv → Prop where
  | nil {A : Term n} {P Q : Inv} : (∀ x, P x → Q x) → Ready g (.nil (A := A)) P Q
  | cons {A B C : Term n} {s : Stage Γ A B} {p : Chain Γ B C} {P Q R S : Inv} :
      Meets g s P Q → (∀ y, Q y → R y) → Ready g p R S → Ready g (.cons s p) P S

variable {p : Chain Γ A B} {P Q : Inv}

theorem Ready.progress (r : Ready g p P Q) (start : P x) :
    ∃ y, Trace g p x y ∧ Q y := by
  induction r generalizing x with
  | nil sub => exact ⟨x,.nil,sub x start⟩
  | cons step link _ ih =>
    obtain ⟨mid,one,post⟩ := step x start
    obtain ⟨out,more,done⟩ := ih (link mid post)
    exact ⟨out,.cons one more,done⟩

-- No intermediate VM inputs, semantic links or resource certificates
-- are supplied by the user.
theorem automatic (base : Ambient Γ g h) (r : Ready g p P Q)
    (input : Packet x v w) (start : P x) :
    ∃ y z, Q y ∧ Packet y z w ∧ ∃ m, ∀ k ≥ m, drive k h p v = .ok z := by
  obtain ⟨y,src,post⟩ := r.progress start
  obtain ⟨z,out,run⟩ := transfer base input src
  exact ⟨y,z,post,out,run⟩

def append : {A B C : Term n} → Chain Γ A B → Chain Γ B C → Chain Γ A C
  | _,_,_,.nil,q => q
  | _,_,_,.cons s rest,q => .cons s (append rest q)

theorem Ready.weaken {U : Inv} (r : Ready g p P Q) (sub : ∀ x, U x → P x) :
    Ready g p U Q := by
  cases r with
  | nil h => exact .nil (fun x hx => h x (sub x hx))
  | cons step link rest => exact .cons (fun x hx => step x (sub x hx)) link rest

theorem Ready.link {q : Chain Γ B C} {R S : Inv} (left : Ready g p P Q)
    (adapt : ∀ y, Q y → R y) (right : Ready g q R S) :
    Ready g (append p q) P S := by
  induction left with
  | nil sub => exact right.weaken (fun x hx => adapt x (sub x hx))
  | cons step link _ ih => exact .cons step link (ih adapt right)

end Chain
end B64Compose
