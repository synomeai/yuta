import YutaLink.Link

/-! Pre-B0. An interface here is a scoped telescope, not a file, registry or world.
    A component from I to O fills O in the presence of I. -/
namespace ModuleBoundary
open YutaCore

structure Interface where
  n : Nat
  ctx : Ctx n
  formed : WellFormed ctx
  valid : ValidCtx ctx

def ceiling (I : Interface) : Demand I.n := Mode.weight ∘ modes I.ctx

structure Component (I O : Interface) where
  term : Sub O.n I.n
  plan : Plan.Images O.n I.n
  typed : TypedSub O.ctx I.ctx term
  valid : ∀ i, Valid (term i)
  safe : Safe O.ctx I.ctx (Plan.columns plan)
  supply : Supplied I.ctx term plan (ceiling O)

variable {I O P R : Interface}

-- A positive logical use through a positive column cannot cancel.
private theorem positive {n : Nat} (v : Vec Q n) (i : Fin n) (hi : v i ≠ 0) :
    total v ≠ 0 := by
  have h : rank (total (fun j => basis i j * v j)) ≤ rank (total v) := by
    apply sumMono
    intro j
    by_cases e : j = i
    · simp [basis,e,Rig.om]
    · simp [basis,e,Rig.zm]
      exact Nat.zero_le _
  rw [select] at h
  intro eq
  rw [eq] at h
  generalize v i = q at *
  cases q <;> first | contradiction | exact (by decide : ¬ _) h

private theorem flows {n m : Nat} (M : Mat D m n) (d : Demand n) (i : Fin n) (j : Fin m)
    (hi : (d i).get 0 ≠ 0) (hj : (M j i).get 0 ≠ 0) :
    (act M d j).get 0 ≠ 0 := by
  unfold act
  rw [total_get]
  apply positive _ i
  change (M j i).get 0 * (d i).get 0 ≠ 0
  generalize (M j i).get 0 = a at *
  generalize (d i).get 0 = b at *
  cases a <;> cases b <;> first | contradiction | decide

theorem Component.forDemand (f : Component I O) {d : Demand O.n} (b : Budget O.ctx d) :
    Supplied I.ctx f.term f.plan d := by
  intro i hi
  apply f.supply
  intro eq
  have le : rank ((d i).get 0) ≤ rank ((ceiling O i).get 0) := (b i 0).2
  rw [eq] at le
  generalize (d i).get 0 = q at *
  cases q <;> first | contradiction | exact (by decide : ¬ _) le

theorem Component.fill (f : Component I O) {t A : Term O.n} {p : Plan O.n}
    (h : Accepted O.ctx t A p) :
    Accepted I.ctx (sub f.term t) (sub f.term A) (p.replace f.plan) :=
  h.substitute (.ofSafe h f.typed I.valid f.valid f.safe (f.forDemand h.budget))

def ident (I : Interface) : Component I I where
  term := Term.var
  plan := Plan.var
  typed := .identity I.formed
  valid := fun _ => trivial
  safe := by
    intro d b
    change Budget I.ctx (act eye d)
    rwa [identity]
  supply := fun _ _ => .var

def chain (f : Component I O) (g : Component O P) : Component I P where
  term := sub f.term ∘ g.term
  plan := Plan.replace f.plan ∘ g.plan
  typed := g.typed.compose f.typed
  valid := fun i => validSub (g.valid i) f.valid
  safe := by rw [Plan.columns_comp]; exact g.safe.comp f.safe
  supply := by
    intro i hi
    apply (g.supply i hi).substitute f.typed.images (endpoints.mp f.safe).2
    have b := g.safe (ceiling P) (fun _ j => ⟨bounds _ j,Nat.le_refl _⟩)
    intro j hj
    exact f.forDemand b j (flows _ _ i j hi hj)

theorem same {f g : Component I O} (a : f.term = g.term) (b : f.plan = g.plan) : f = g := by
  cases f; cases g; simp_all

theorem left_id (f : Component I O) : chain (ident I) f = f := by
  apply same <;> funext i <;> simp [chain,ident]

theorem right_id (f : Component I O) : chain f (ident O) = f := by
  apply same <;> rfl

theorem associative (f : Component I O) (g : Component O P) (h : Component P R) :
    chain (chain f g) h = chain f (chain g h) := by
  apply same <;> funext i <;> simp [chain,sub_sub,Plan.replace_comp]

-- The unselected references and external key checks are deliberately NOT
-- recovered by this forgetful map. The link record stays in the product.
def empty : Interface := ⟨0,.nil,.nil,.nil⟩

def publicFace {n : Nat} (x : YutaLink.Client n) : Interface :=
  ⟨n,x.contract,x.checked.typed.context,x.checked.context⟩

def fromProduct {n : Nat} {x : YutaLink.Client n} {env choice allocation}
    (p : YutaLink.Product x env choice allocation) : Component empty (publicFace x) where
  term := YutaLink.images p.table
  plan := p.plans
  typed := p.admissible.typed
  valid := p.admissible.valid
  safe := fun _ _ i => Fin.elim0 i
  supply := fun i _ => (p.providers i).usage

-- A client allowed to ignore all exports cannot take responsibility
-- for consuming even one compulsory input (including erased rights).
theorem no_hidden_obligation (f : Component I O)
    (skip : Budget O.ctx (fun _ => 0)) : Budget I.ctx (fun _ => 0) := by
  have h := f.safe _ skip
  have z : act (Plan.columns f.plan) (fun _ => 0) = fun _ => 0 := by
    funext i
    unfold act
    simp only [Rig.mc _ (0 : D), Rig.zm, totalZero]
  rwa [z] at h

-- One imported ticket used by each of two exports looks correct in isolation.
-- The joint budget eliminates this alias. Both demands are mandatory.
private def lin := Mode.pass .linear
private def oneTicket := Ctx.bind .nil lin (.univ 0)
private def twoTickets := Ctx.bind oneTicket lin (.univ 0)

theorem single_ok : Safe oneTicket oneTicket (eye : Mat D 1 1) := by
  intro d h
  rwa [identity]

theorem duplicate_bad : ¬ Safe twoTickets oneTicket (fun _ _ => 1) := by
  intro h
  have b : Budget twoTickets (fun _ => 1) := by
    intro i c
    rcases (show i = 0 ∨ i = 1 from (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i) with rfl|rfl <;>
      rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide
  exact (by decide : ¬ Fits lin (1 + 1)) (h _ b 0)

-- A ghost identity can provide a ghost slot but not an executable one.
theorem no_promotion (A : Term 0) :
    ¬ Safe (.bind .nil (.pass .reuse) A) (.bind .nil (.pass .ghostReuse) A)
      (eye : Mat D 1 1) := by
  intro h
  have b : Budget (.bind .nil (.pass .reuse) A) (fun _ => 1) := by
    intro i
    rw [show i = 0 by omega]
    exact (by decide : Fits (.pass .reuse) 1)
  have hh := h _ b
  rw [identity] at hh
  exact (by decide : ¬ Fits (.pass .ghostReuse) 1) (hh 0)

end ModuleBoundary
