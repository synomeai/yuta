import research.CSZ.UsageFlow
import YutaLink.Family
import YutaRun.Ready

namespace UsageTrace
open YutaCore YutaUsage YutaRun YutaRun.Meaning YutaRun.Binding
variable {n m : Nat} {S T : Type}

abbrev Rules (n : Nat) (S : Type) := Fin n → Bool → S → Option S
def execute (a : Rules n S) (w : Word n) (s : S) : Option S :=
  w.foldl (fun t e => t.bind (a e.1 e.2)) (some s)

theorem consRun (a : Rules n S) (e : Fin n × Bool) (w : Word n) (s : S) :
    execute a (e::w) s = (a e.1 e.2 s).bind (execute a w) := by
  simp only [execute,List.foldl_cons,Option.bind_some]
  cases e with
  | mk i b =>
    change List.foldl _ (a i b s) w = _
    cases h : a i b s with
    | some => rfl
    | none =>
      change List.foldl _ (none : Option S) w = none
      induction w with
      | nil => rfl
      | cons e w ih => exact ih

theorem appendRun (a : Rules n S) (u v : Word n) (s : S) :
    execute a (u++v) s = (execute a u s).bind (execute a v) := by
  induction u generalizing s with
  | nil => rfl
  | cons e w ih =>
    rw [List.cons_append,consRun,consRun]
    cases a e.1 e.2 s with
    | none => rfl
    | some z => exact ih z

def Sim (a : Rules n S) (b : Rules m T) (r : S → T → Prop) (f : Wiring n m) :=
  ∀ i phase x y z, r x y → a i phase x = some z →
    ∃ t, execute b (mask phase (f i)) y = some t ∧ r z t

theorem transfer (a : Rules n S) (b : Rules m T) (r : S → T → Prop) (f : Wiring n m) :
    Sim a b r f ↔ ∀ w x y z, r x y → execute a w x = some z →
      ∃ t, execute b (plug f w) y = some t ∧ r z t := by
  constructor
  · intro localStep w
    induction w with
    | nil =>
      intro x y z rel ok
      have e : x = z := Option.some.inj ok
      exact ⟨y,rfl,e ▸ rel⟩
    | cons e w ih =>
      intro x y z rel ok
      rw [consRun] at ok
      cases h : a e.1 e.2 x with
      | none => rw [h] at ok; contradiction
      | some u =>
        obtain ⟨v,done,next⟩ := localStep _ _ _ _ _ rel h
        rw [h] at ok
        obtain ⟨t,l,q⟩ := ih u v z next ok
        refine ⟨t,?_,q⟩
        change execute b (mask e.2 (f e.1) ++ plug f w) y = _
        rw [appendRun,done]; exact l
  · intro h i phase x y z e aok
    have t := h [(i,phase)] x y z e (by rw [consRun]; simp [aok,execute])
    simpa [plug] using t

variable {g : Ctx n} {h : Ctx m} {t A : Term n} {p : Plan n}
  {σ : Sub n m} {r : Plan.Images n m} {f : Wiring n m} {w : Word n}

theorem joint (a : Accepted g t A p) (subOK : Admissible g h σ r p)
    (cols : Models f r) (history : History (B20.project p) w)
    {src : Rules n S} {dst : Rules m T} {rel : S → T → Prop} (steps : Sim src dst rel f)
    {x z : S} {y : T} (start : rel x y) (ok : execute src w x = some z)
    {env target : List Value} {code : Code} (compiled : emit p = some code)
    (ready : Ready env target p r) :
    Accepted h (sub σ t) (sub σ A) (p.replace r) ∧
    Budget h (record (plug f w)) ∧
    (∀ i, (modes h i).live = false → actual (plug f w) i = 0) ∧
    (∃ u, execute dst (plug f w) y = some u ∧ rel z u) ∧
    ∃ c, emit (p.replace r) = some c ∧
      (∀ i : Fin m, c.reads i.val = true ↔ 0 < actual (plug f w) i) ∧
      (∀ v, Runs env code v → ∃ u, Runs target c u ∧ Same v u) ∧
      (∀ u, Runs target c u → ∃ v, Runs env code v ∧ Same u v) := by
  have acc := a.substitute subOK
  have eq := commutes cols history
  obtain ⟨c,out,both⟩ := YutaRun.Binding.substitute compiled ready
  refine ⟨acc,eq.symm ▸ acc.budget,?_,(transfer _ _ _ _).mp steps w _ _ _ start ok,
    c,out,?_,both⟩
  · intro i dead
    have zero := acc.silent i dead
    exact Nat.eq_zero_of_not_pos fun pos => Bool.false_ne_true
      (zero.symm.trans ((readCount eq i).mpr pos))
  · intro i; rw [emitReads out]; exact readCount eq i

end UsageTrace

namespace UsageTrace
open YutaCore YutaUsage ModuleBoundary YutaRun YutaRun.Binding YutaRun.Meaning YutaRun.Readiness
variable {I J : Interface} {S T : Type}

theorem moduleJoint (c : Component I J) {p : Plan J.n} {t A : Term J.n}
    (a : Accepted J.ctx t A p) {input : Profile I} {output : Profile J}
    (pr : Projects c input output) {g : List Value} (env : Realizes input g)
    {code : Code} (emitOK : emit p = some code)
    {w : Word J.n} (hist : History (B20.project p) w)
    {f : Wiring J.n I.n} (models : Models f c.plan)
    {src : Rules J.n S} {dst : Rules I.n T} {rel : S → T → Prop}
    (steps : Sim src dst rel f) {x z : S} {y : T} (start : rel x y)
    (run : execute src w x = some z) :
    Accepted I.ctx (sub c.term t) (sub c.term A) (p.replace c.plan) ∧
    History (B20.project (p.replace c.plan)) (plug f w) ∧
    Budget I.ctx (record (plug f w)) ∧
    (∀ i, (modes I.ctx i).live = false → actual (plug f w) i = 0) ∧
    (∃ u, execute dst (plug f w) y = some u ∧ rel z u) ∧
    ∃ d b, Realizes output d ∧ emit (p.replace c.plan) = some b ∧
      (∀ i : Fin I.n, b.reads i.val = true ↔ 0 < actual (plug f w) i) ∧
      (∀ v, Runs d code v → ∃ u, Runs g b u ∧ Same v u) ∧
      (∀ u, Runs g b u → ∃ v, Runs d code v ∧ Same u v) := by
  obtain ⟨d,fr,ready⟩ := derived pr env
  have ad := Admissible.ofSafe a c.typed I.valid c.valid c.safe (c.forDemand a.budget)
  obtain ⟨acc,bd,sil,world,b,hb,check,both⟩ :=
    joint a ad models hist steps start run emitOK (ready a)
  exact ⟨acc,planHistory models hist,bd,sil,world,d,b,fr,hb,check,both⟩

theorem argument {n : Nat} {g : Ctx (n+1)} {h : Ctx n} {t A : Term (n+1)}
    {p : Plan (n+1)} {v : Term n} {q : Plan n}
    (a : Accepted g t A p) (ad : Admissible g h (single v) (Fin.cases q Plan.var) p)
    {w : Word (n+1)} (hist : History (B20.project p) w)
    {u : Word n} (arg : History (B20.project q) u) :
    Accepted h (inst t v) (inst A v) (p.replace (Fin.cases q Plan.var)) ∧
    Budget h (record (plug (Fin.cases u unit) w)) := by
  have ok : Models (Fin.cases u unit) (Fin.cases q Plan.var) := by
    intro i
    cases i using Fin.cases with
    | zero => exact arg
    | succ j => exact .use
  rw [commutes ok hist]
  exact ⟨a.substitute ad,(a.substitute ad).budget⟩

open YutaCore.Family YutaCheck.Family
theorem constructorJoint {table : Table} (c : Component I J) (a : Intro table J.ctx)
    {f : Wiring J.n I.n} (h : Models f c.plan)
    {w : Word J.n} (e : record w = usage a.tag a.plans) :
    (c.fillIntro a).type = a.type.subst c.term ∧
    record (plug f w) = usage (c.fillIntro a).tag (c.fillIntro a).plans ∧
    Budget I.ctx (record (plug f w)) := by
  have t : record (plug f w) = usage a.tag (Plan.replace c.plan ∘ a.plans) := by
    rw [exact,matrixPlan h,e,usage_replace]
  exact ⟨c.fillIntro_type a,t,t.symm ▸
    (Bounds.point_iff _ _).mp (c.fillIntro a).accepted.budget⟩
end UsageTrace

namespace UsageTrace
open YutaCore YutaUsage ModuleBoundary YutaCheck.Family YutaCore.Family
variable {n m k : Nat} {I J : Interface} {S T U : Type}

theorem wireExists (r : Plan.Images n m) : ∃ f, Models f r :=
  ⟨fun i => (existsPlan (r i)).choose,fun i => (existsPlan (r i)).choose_spec⟩

theorem represent (v : Demand n) : ∃ w, record w = v := by
  induction n with
  | zero => exact ⟨[],funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih (fun i => v i.succ)
    obtain ⟨bs,b⟩ := realizes (v 0)
    refine ⟨copies bs (unit 0) ++ plug (byName Fin.succ) u,?_⟩
    rw [concat,repeated,b,singleton,exact,h]
    funext j
    cases j using Fin.cases with
    | zero =>
      have z : ∀ i : Fin n, matrix (byName Fin.succ) 0 i = 0 := by
        intro i
        change record (unit i.succ) 0 = _
        rw [singleton]; simp [basis,Ne.symm (Fin.succ_ne_zero i)]
      simp only [basis,ite_true,act,z,Rig.zm,totalZero]
      rw [Rig.ac,Rig.za,Rig.mc,Rig.om]
    | succ j =>
      have e : ∀ i : Fin n, matrix (byName Fin.succ) j.succ i = basis j i := by
        intro i
        change record (unit i.succ) j.succ = _
        rw [singleton]; simp [basis,eq_comm]
      simp only [basis,Fin.succ_ne_zero,ite_false,act,e]
      rw [Rig.mc _ (0 : D),Rig.zm,Rig.za]
      exact YutaUsage.select _ j

-- Use a representative field schedule; no allocation order is inferred.
theorem fieldSchedule {table : Table} (c : Component I J) (a : Intro table J.ctx) :
    ∃ (w : Word J.n) (s : Wiring J.n I.n),
      record w = usage a.tag a.plans ∧ Models s c.plan ∧
      record (plug s w) = usage (c.fillIntro a).tag (c.fillIntro a).plans ∧
      Budget I.ctx (record (plug s w)) := by
  obtain ⟨u,h⟩ := represent (Mode.weight ∘ modes a.tag.ctor.fields.ctx)
  obtain ⟨col,e⟩ := wireExists a.plans
  have count : record (plug col u) = usage a.tag a.plans := by
    rw [exact,matrixPlan e,h]; rfl
  obtain ⟨s,t⟩ := wireExists c.plan
  exact ⟨_,_,count,t,(constructorJoint c a t count).2⟩

theorem simChain {a : Rules n S} {b : Rules m T} {c : Rules k U}
    {r : S → T → Prop} {q : T → U → Prop} {f : Wiring n m} {h : Wiring m k}
    (l : Sim a b r f) (d : Sim b c q h) :
    Sim a c (fun x z => ∃ y, r x y ∧ q y z) (plug h ∘ f) := by
  apply (transfer _ _ _ _).mpr
  rintro w x z u ⟨y,s,t⟩ e
  obtain ⟨v,p,g⟩ := (transfer _ _ _ _).mp l w x y u s e
  obtain ⟨k,b,j⟩ := (transfer _ _ _ _).mp d _ y z v t p
  rw [assoc] at b
  exact ⟨k,b,v,g,j⟩
end UsageTrace
