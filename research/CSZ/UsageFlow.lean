import research.CSZ.UsageTrace
import research.ResourceBridge
namespace UsageTrace
open YutaCore YutaUsage B20 BranchReview
variable {n m : Nat}

-- Discharge the local resource, keeping the order of outer events.
def dropLocal : Wiring (n+1) n := Fin.cases [] unit
theorem tail (w : Word (n+1)) :
    record (plug dropLocal w) = fun i => record w i.succ := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨j,b⟩ := e
    change record (mask b (dropLocal j) ++ plug dropLocal w) = _
    rw [concat,scale,ih,record]
    funext i
    cases j using Fin.cases with
    | zero =>
      change weight b * 0 + _ = _
      simp [basis,Fin.succ_ne_zero]
    | succ j =>
      change weight b * record (unit j) i + _ = _
      simp [singleton,basis]

-- Multiplicity is specified by a list of calls. Many may have any length >=2.
def amount : List Bool → D
  | [] => 0
  | b::bs => weight b + amount bs
def copies (bs : List Bool) (w : Word n) := bs.flatMap fun b => mask b w
theorem repeated (bs : List Bool) (w : Word n) :
    record (copies bs w) = fun i => amount bs * record w i := by
  induction bs with
  | nil => funext i; exact (Rig.zm _).symm
  | cons b bs ih =>
    change record (mask b w ++ copies bs w) = _
    rw [concat,scale,ih,amount]
    funext i
    rw [Rig.mc (_ + _) _,Rig.dist,Rig.mc _ (weight b),Rig.mc _ (amount bs)]

def calls : Fin 6 → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | 3 => [false,false]
  | 4 => [true,false]
  | 5 => [true,true]

theorem realizes (q : D) : ∃ bs, amount bs = q := by
  obtain ⟨i,rfl⟩ := OriginGrades.covers q
  refine ⟨calls i,Grade.ext ?_⟩
  intro c
  exact (by decide : ∀ j : Fin 6, ∀ k : Fin 2,
    (amount (calls j)).get k = (OriginGrades.grade j).get k) i c

inductive History : {n : Nat} → Flow n → Word n → Prop where
  | nil : History .nil []
  | use : History (.use j) (unit j)
  | seq : History x u → History y v → History (.seq x y) (u++v)
  | left : History x u → History (.alt x y) u
  | right : History y v → History (.alt x y) v
  | scale : History x u → amount bs = q → History (.scale q x) (copies bs u)
  | scope : History x u → History (.scope x) (plug dropLocal u)

theorem forget {x : Flow n} {w : Word n} (a : History x w) : Run x (record w) := by
  induction a with
  | nil => exact .nil
  | use => rw [singleton]; exact .use
  | seq _ _ l r => rw [concat]; exact .seq l r
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | scale _ e ih => rw [repeated,e]; exact .scale ih
  | scope _ ih => rw [tail]; exact .scope ih

theorem realize {x : Flow n} {d : Demand n} (a : Run x d) :
    ∃ w, History x w ∧ record w = d := by
  induction a with
  | nil => exact ⟨[],.nil,rfl⟩
  | use => exact ⟨_,.use,singleton _⟩
  | seq _ _ l r =>
    obtain ⟨u,h,rfl⟩ := l
    obtain ⟨v,k,rfl⟩ := r
    exact ⟨_,.seq h k,concat _ _⟩
  | left _ ih => obtain ⟨w,h,rfl⟩ := ih; exact ⟨w,.left h,rfl⟩
  | right _ ih => obtain ⟨w,h,rfl⟩ := ih; exact ⟨w,.right h,rfl⟩
  | scale _ ih =>
    obtain ⟨w,h,rfl⟩ := ih
    rename_i q _
    obtain ⟨bs,rfl⟩ := realizes q
    exact ⟨_,.scale h rfl,repeated bs w⟩
  | scope _ ih => obtain ⟨w,h,rfl⟩ := ih; exact ⟨_,.scope h,tail w⟩

def observations (x : Flow n) : ResourceAI.Sem n :=
  fun v => ∃ w, History x w ∧ ResourceBridge.image (record w) = v
theorem paths (x : Flow n) : observations x = ResourceBridge.paths x := by
  funext v
  apply propext
  constructor
  · rintro ⟨w,h,rfl⟩; exact ⟨_,forget h,rfl⟩
  · rintro ⟨d,h,rfl⟩
    obtain ⟨w,a,rfl⟩ := realize h
    exact ⟨w,a,rfl⟩

theorem optimal (x : Flow n) (z : ResourceAI.Box n) :
    ResourceAI.refines (some (ResourceBridge.summary x)) z ↔
    ResourceAI.refines (ResourceAI.alpha (observations x)) z := by
  rw [paths]; exact ResourceBridge.best _ _

theorem budgets (g : Ctx n) (x : Flow n) :
    FitsAll g x ↔ ∀ w, History x w → Budget g (record w) := by
  rw [allPaths]
  constructor
  · exact fun h w r => h _ (forget r)
  · intro h d r
    obtain ⟨w,a,rfl⟩ := realize r
    exact h w a

theorem interval {s : Images n m} {x : Flow n} {w : Word m}
    (a : History (replace s x) w) :
    Below (act (cols false s) (bound false x)) (record w) ∧
    Below (record w) (act (cols true s) (bound true x)) :=
  ⟨Below.trans (rescan false s x) (encloses (forget a) false),
   Below.trans (encloses (forget a) true) (rescan true s x)⟩

end UsageTrace

namespace UsageTrace
open YutaCore YutaUsage B20 BranchReview
variable {n m : Nat}

theorem recordPlan {p : Plan n} {w : Word n} (a : History (project p) w) :
    record w = p.demand := by
  have l : Below (bound false (project p)) (record w) := encloses (forget a) false
  have h : Below (record w) (bound true (project p)) := encloses (forget a) true
  rw [conservative] at l h
  funext i
  apply Grade.ext
  intro c
  have e := Nat.le_antisymm (h i c) (l i c)
  generalize (record w i).get c = x at *
  generalize (p.demand i).get c = y at *
  cases x <;> cases y <;> first | rfl | contradiction

theorem existsPlan (p : Plan n) : ∃ w, History (project p) w := by
  obtain ⟨_,h⟩ := ResourceBridge.inhabited (project p)
  obtain ⟨w,t,_⟩ := realize h
  exact ⟨w,t⟩

def Models (s : Wiring n m) (r : Plan.Images n m) :=
  ∀ j, History (project (r j)) (s j)
theorem matrixPlan {s : Wiring n m} {r : Plan.Images n m} (h : Models s r) :
    matrix s = Plan.columns r := by
  funext i j
  exact congrFun (recordPlan (h j)) i

theorem commutes {s : Wiring n m} {r : Plan.Images n m} (h : Models s r)
    {p : Plan n} {w : Word n} (a : History (project p) w) :
    record (plug s w) = (p.replace r).demand := by
  rw [exact,matrixPlan h,recordPlan a,Plan.replaceDemand]

theorem readCount {w : Word n} {p : Plan n} (e : record w = p.demand) (i : Fin n) :
    p.reads i = true ↔ 0 < actual w i := by
  rw [← OriginGrades.reads,← e]
  change OriginGrades.pos ((record w i).get 1) = true ↔ _
  rw [(counted w i).2.1]
  generalize actual w i = k
  match k with
  | 0 => decide
  | 1 => decide
  | _+2 => exact iff_of_true rfl (by omega)

end UsageTrace

namespace UsageTrace
open YutaCore YutaUsage B20
variable {n m : Nat}
def byName (ρ : Ren n m) : Wiring n m := unit ∘ ρ
def liftWire (s : Wiring n m) : Wiring (n+1) (m+1) :=
  Fin.cases (unit 0) (plug (byName Fin.succ) ∘ s)

theorem cancelLift (s : Wiring n m) :
    plug dropLocal ∘ liftWire s = plug s ∘ dropLocal := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    change plug dropLocal (plug (byName Fin.succ) (s j)) = plug s (unit j)
    have h : plug (dropLocal (n := m)) ∘ byName Fin.succ = unit := by
      funext i
      exact left dropLocal i.succ
    rw [assoc,h,right,left]

theorem copyPlug (s : Wiring n m) (w : Word n) (bs : List Bool) :
    plug s (copies bs w) = copies bs (plug s w) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change plug s (mask b w ++ copies bs w) = mask b (plug s w) ++ copies bs (plug s w)
    rw [app,masked,ih]

theorem renameHistory {x : Flow n} {w : Word n} (a : History x w) (ρ : Ren n m) :
    History (rename ρ x) (plug (byName ρ) w) := by
  induction a generalizing m with
  | nil => exact .nil
  | use => rw [left]; exact .use
  | seq _ _ l r => rw [app]; exact .seq (l ρ) (r ρ)
  | left _ ih => exact .left (ih ρ)
  | right _ ih => exact .right (ih ρ)
  | scale _ e ih => rw [copyPlug]; exact .scale (ih ρ) e
  | scope _ ih =>
    have e : byName (up ρ) = liftWire (byName ρ) := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (left (byName Fin.succ) (ρ j)).symm
    have u := History.scope (ih (up ρ))
    rw [e,assoc,cancelLift,← assoc] at u
    exact u

theorem plugHistory {x : Flow n} {w : Word n} (a : History x w)
    {s : Wiring n m} {r : Images n m} (ok : ∀ i, History (r i) (s i)) :
    History (replace r x) (plug s w) := by
  induction a generalizing m with
  | nil => exact .nil
  | use => rw [left]; exact ok _
  | seq _ _ l rr => rw [app]; exact .seq (l ok) (rr ok)
  | left _ ih => exact .left (ih ok)
  | right _ ih => exact .right (ih ok)
  | scale _ e ih => rw [copyPlug]; exact .scale (ih ok) e
  | scope _ ih =>
    have step : ∀ j, History (raise r j) (liftWire s j) := by
      intro j
      cases j using Fin.cases with
      | zero => exact .use
      | succ j => exact renameHistory (ok j) Fin.succ
    have u := History.scope (ih step)
    rw [assoc,cancelLift,← assoc] at u
    exact u

theorem projectRename (ρ : Ren n m) (p : Plan n) :
    project (Plan.rename ρ p) = rename ρ (project p) := by
  induction p generalizing m <;> simp [project,Plan.rename,rename, *]

theorem projectSub (r : Plan.Images n m) (p : Plan n) :
    project (p.replace r) = replace (project ∘ r) (project p) := by
  have liftEq {u v} (s : Plan.Images u v) :
      project ∘ Plan.raise s = raise (project ∘ s) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact projectRename Fin.succ (s j)
  induction p generalizing m <;> simp [project,Plan.replace,replace, *]

theorem planHistory {s : Wiring n m} {r : Plan.Images n m} (h : Models s r)
    {p : Plan n} {w : Word n} (a : History (project p) w) :
    History (project (p.replace r)) (plug s w) := by
  rw [projectSub]
  exact plugHistory a h
end UsageTrace
