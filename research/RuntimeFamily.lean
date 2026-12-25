import YutaRun.Handoff
import YutaRun.Guarantees
import Tests.Eliminate

namespace RuntimeFamily
open YutaCore YutaUsage YutaRun Meaning Readiness Direct Direct.Elim
variable {d : Decl} {ds : List Decl} {g : List Value} {c : Code} {P : Value → Prop}

structure MeaningTy where
  on : Bool
  holds : Value → Prop
  mode : ∀ {x}, holds x → live x = on

def old (a : Ty) : MeaningTy := ⟨a.on,Models a,fun h => h.mode⟩
def family (d : Decl) (P : Value → Prop) : MeaningTy :=
  ⟨true,Built d P,fun h => h.liveValue⟩

def sigma (a : MeaningTy) (b : Value → MeaningTy) : MeaningTy :=
  ⟨true,fun v => ∃ x y, v = .pair x y ∧ a.holds x ∧ (b x).holds y,
    by rintro _ ⟨_,_,rfl,_⟩; rfl⟩

def pi (a : MeaningTy) (b : Value → MeaningTy) : MeaningTy :=
  ⟨true,fun v => ∃ body env, v = .closure a.on body env ∧
    ∀ x, a.holds x → ∃ y, Runs (x::env) body y ∧ (b x).holds y,
    by rintro _ ⟨_,_,rfl,_⟩; rfl⟩

theorem oldPair (a b : Ty) :
    (sigma (old a) (fun _ => old b)).holds = Models (.pair a b) := by
  funext v; rw [Models]; rfl

theorem oldFn (a b : Ty) :
    (pi (old a) (fun _ => old b)).holds = Models (.fn a b) := by
  funext v; rw [Models]; rfl

def Returns (g : List Value) (c : Code) (a : MeaningTy) :=
  ∃ x, Runs g c x ∧ a.holds x

theorem total (a : MeaningTy) : Returns g c a ↔
    Guarantees.Safe g c ∧ Guarantees.Ensures g c a.holds ∧ Guarantees.Halts g c :=
  Guarantees.success

theorem application {a : MeaningTy} {b : Value → MeaningTy} {f u x}
    (fn : Returns g f (pi a b)) (arg : Runs g u x) (ok : a.holds x) :
    Returns g (.app f u) (b x) := by
  obtain ⟨_,r,body,env,rfl,call⟩ := fn
  obtain ⟨y,e,h⟩ := call x ok
  exact ⟨y,.app r arg (a.mode ok) e,h⟩

-- No restriction to constructor applications at the provider boundary.
theorem receive {t : Task d ds} {term} (prog : Program (d::ds) term t.selfTy) :
    Returns (frame (d::ds)) prog.code (family d P) ↔
      ∃ v, Built d P v ∧ Eventually prog.run v := by
  constructor
  · rintro ⟨v,h,b⟩
    exact ⟨v,b,h.eventually⟩
  · rintro ⟨v,b,n,h⟩
    exact ⟨v,of_eval (h n (Nat.le_refl n)),b⟩

theorem consume {t : Task d ds} {term R} (prog : Program (d::ds) term t.selfTy)
    (ok : Returns (frame (d::ds)) prog.code (family d P)) (cert : Certified t P R) :
    ∃ x y, Eventually prog.run x ∧ R x y ∧
      Eventually (fun n => do run cert.table n (← prog.run n)) y := by
  obtain ⟨x,r,b⟩ := ok
  let p : Producer t P := ⟨term,prog,x,r,b⟩
  obtain ⟨y,h,e⟩ := handoff p cert
  exact ⟨x,y,r.eventually,h,e⟩

open Tests.Direct Tests.Eliminate
abbrev natSem := family natD (fun _ => False)
def via : Term 3 := .app (.lam .once Binary.lin copyTask.selfTy (.var 0)) (numeral 0)
def prog : Program [natD] via copyTask.selfTy :=
  match h : compile 64 [natD] via copyTask.selfTy with
  | .ok p => p
  | .error _ => by contradiction

#guard !(derive (first natD []) (noFields _) 64 prog.code).isOk
theorem viaReturns : Returns (frame [natD]) prog.code natSem := by
  have f : Returns (frame [natD]) (.lam true (.slot 0)) (pi natSem (fun _ => natSem)) :=
    ⟨_,.lam,_,_,rfl,fun _ h => ⟨_,.slot rfl h.liveValue,h⟩⟩
  exact application (b := fun _ => natSem) (u := .app (.slot 0) .absent) f
    (of_eval (k := 8) rfl) (numberBuilt 0)

example : ∃ v, Eventually prog.run v ∧
    Eventually (fun n => do run copyTab n (← prog.run n)) v := by
  obtain ⟨x,y,r,eq,e⟩ := consume (t := copyTask) prog viaReturns ⟨copyTab,copies⟩
  cases eq
  exact ⟨x,r,e⟩

-- The selector never reads its sentinel. The structural runner does.
def trimmed := Value.closure true (selector natD z) []
theorem obstruction :
    Binding.Same (number 0) trimmed ∧ Models .data trimmed ∧
    Built natD (fun _ => False) (number 0) ∧ ¬ Built natD (fun _ => False) trimmed ∧
    unpack natD trimmed = .error "missing erased sentinel" := by
  refine ⟨.closure (.lam (.app (.bound (by decide)) .absent)),rfl,numberBuilt 0,?_,rfl⟩
  intro h
  generalize e : trimmed = v at h
  cases h with
  | make j xs len _ _ =>
    have bad := unpackNode j xs len
    rw [← e] at bad
    contradiction


-- Each boundary must specify which observations survive a rewrite.
def Stable (a : MeaningTy) (rel : Value → Value → Prop) :=
  ∀ ⦃x y⦄, rel x y → a.holds x → a.holds y

theorem notStable : ¬ Stable natSem Binding.Same := by
  intro h
  exact obstruction.2.2.2.1 (h obstruction.1 obstruction.2.2.1)

-- Even a successful rewrite of a closure under the ordinary VM
-- semantics may change the behavior of the structural client.
theorem observed :
    Binding.Same (number 0) trimmed ∧
    run copyTab 8 (number 0) = .ok (number 0) ∧
    run copyTab 8 trimmed = .error "missing erased sentinel" :=
  ⟨obstruction.1,rfl,rfl⟩

-- For a particular observation, clients may exchange representations
-- when their output relation factors through that observation.
theorem exchange {t : Task d ds} {d' ds'} {u : Task d' ds'} {P' R R'} {obs : Value → Value → Prop}
    (a : Certified t P R) (b : Certified u P' R')
    {x y} (hx : Built d P x) (hy : Built d' P' y)
    (agree : ∀ v w, R x v → R' y w → obs v w) :
    ∃ v w, Eventually (fun n => run a.table n x) v ∧
       Eventually (fun n => run b.table n y) w ∧ obs v w := by
  obtain ⟨v,hv,ev⟩ := realizes a.law hx
  obtain ⟨w,hw,ew⟩ := realizes b.law hy
  exact ⟨v,w,ev,ew,agree v w hv hw⟩

end RuntimeFamily
