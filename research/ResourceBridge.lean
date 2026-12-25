import research.BranchReview
import research.ResourceAI

/- Transport the actual B2 static usage paths into the abstract domain. -/
namespace ResourceBridge
open YutaCore YutaUsage B20 BranchReview
namespace A
abbrev Box := ResourceAI.Box
end A
variable {n : Nat}

def enc (q : Q) : ResourceAI.Q := ⟨rank q,by cases q <;> decide⟩
theorem add (a b : Q) : enc (a+b) = ResourceAI.plus (enc a) (enc b) := by
  cases a <;> cases b <;> decide
theorem mul (a b : Q) : enc (a*b) = ResourceAI.times (enc a) (enc b) := by
  cases a <;> cases b <;> decide

def image (d : Demand n) : ResourceAI.Demand n := fun i =>
  ⟨fun c => enc ((d i).get c), (d i).ordered⟩

def summary (x : Flow n) : ResourceAI.Band n :=
  ⟨image (bound false x),image (bound true x),ordered x⟩

def paths (x : Flow n) : ResourceAI.Sem n := fun d =>
  ∃ p, Run x p ∧ image p = d

theorem tight (x : Flow n) : ResourceAI.Tight (paths x) (summary x) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨p,h,rfl⟩
    exact ⟨encloses h false,encloses h true⟩
  · intro i c
    obtain ⟨v,h,e⟩ := attained x i c false
    exact ⟨_,⟨v,h,rfl⟩,congrArg enc e⟩
  · intro i c
    obtain ⟨v,h,e⟩ := attained x i c true
    exact ⟨_,⟨v,h,rfl⟩,congrArg enc e⟩

theorem inhabited (x : Flow n) : ∃ d, Run x d := by
  induction x with
  | nil => exact ⟨_,.nil⟩
  | use => exact ⟨_,.use⟩
  | seq _ _ l r => exact ⟨_,.seq l.choose_spec r.choose_spec⟩
  | alt _ _ l _ => exact ⟨_,.left l.choose_spec⟩
  | scale _ _ ih => exact ⟨_,.scale ih.choose_spec⟩
  | scope _ ih => exact ⟨_,.scope ih.choose_spec⟩

theorem best (x : Flow n) (z : A.Box n) :
    ResourceAI.refines (some (summary x)) z ↔
    ResourceAI.refines (ResourceAI.alpha (paths x)) z := by
  obtain ⟨v,h⟩ := inhabited x
  exact ResourceAI.optimal ⟨_,v,h,rfl⟩ (tight x) z

def budget (g : Ctx n) : ResourceAI.Band n :=
  ⟨image (Mode.low ∘ modes g), image (Mode.weight ∘ modes g),
   fun i c => bounds (modes g i) c⟩

theorem agree (g : Ctx n) (x : Flow n) :
    ResourceAI.refines (ResourceAI.alpha (paths x)) (some (budget g)) ↔ FitsAll g x := by
  rw [← best]; rfl

theorem old (g : Ctx n) (p : Plan n) :
    ResourceAI.refines (ResourceAI.alpha (paths (project p))) (some (budget g)) ↔ Budget g p.demand :=
  (agree _ _).trans (oldBudget p)

theorem seqAgree (g : Ctx n) (x y : Flow n) :
    ResourceAI.refines (some (ResourceAI.seq (summary x) (summary y))) (some (budget g)) ↔
      FitsAll g (.seq x y) := by
  have l (h : Bool) (i : Fin n) (c : Fin 2) :
      enc ((bound h (.seq x y) i).get c) =
        ResourceAI.plus (enc ((bound h x i).get c)) (enc ((bound h y i).get c)) :=
    add _ _
  unfold FitsAll Below
  change _ ↔ (∀ i c, _ ≤ ResourceAI.rank (enc ((bound false (.seq x y) i).get c))) ∧
    (∀ i c, ResourceAI.rank (enc ((bound true (.seq x y) i).get c)) ≤ _)
  simp only [l]
  rfl

theorem verified (g : Ctx n) (r : ResourceAI.Pairs) [DecidableRel r]
    (f t : Bool → Flow n) (cs : ResourceAI.Cert)
    (p : ResourceAI.check (budget g) r (summary ∘ f) (summary ∘ t) cs = true) :
    ∀ a b, r a b → ∀ d, Run (.seq (f a) (t b)) d → Budget g d := by
  intro a b e
  exact (allPaths _ _).mp ((seqAgree _ _ _).mp (ResourceAI.checked p a b e))

-- Reject the same proof after widening the feasible relation.
#guard ResourceAI.check (budget (ctx lin)) ResourceAI.diagonal
  (summary ∘ onTrue ticket) (summary ∘ onFalse ticket) ResourceAI.correlated
#guard !ResourceAI.check (budget (ctx lin)) ResourceAI.independent
  (summary ∘ onTrue ticket) (summary ∘ onFalse ticket) ResourceAI.correlated

end ResourceBridge
