import research.UK3.Spending
namespace UK3
open UK2
open YutaUsage (D Fits Mode)

variable {d : Env} {s : Sub} {g h : Ctx} {F : Uses → Uses}

structure Policy (d : Env) (g h : Ctx) (F : Uses → Uses) : Prop where
  linear : Linear F
  globals : ∀ e i, (e,i) ∈ d.globals.zipIdx → F (delta (g.length+i)) = delta (h.length+i)
  capture : ∀ u, Capture (resources d g) u → Capture (resources d h) (F u)

theorem deltaSucc (i : Nat) : delta (i+1) = insert (delta i) := by
  funext j
  cases j <;> simp [delta,insert,push] <;> rfl

theorem extendInsert (u : Uses) : extend F (insert u) = insert (F u) := rfl

theorem Policy.next (p : Policy d g h F) (s : Sub) (b : Binder) :
    Policy d (b::g) (onBinder s b::h) (extend F) := by
  refine ⟨p.linear.extendUp,?_,?_⟩
  · intro e i mem
    simp only [List.length_cons,Nat.succ_add,deltaSucc,extendInsert,p.globals e i mem]
  · intro u cap i v found
    cases i with
    | zero =>
      simp [resources] at found
      subst v
      exact cap 0 b rfl
    | succ i =>
      exact p.capture (tail u) (fun j c e => cap (j+1) c e) i v found

theorem insertion (d : Env) (g : Ctx) (b : Binder) : Policy d g (b::g) insert := by
  refine ⟨insertLinear,?_,?_⟩
  · intro e i _
    rw [List.length_cons,Nat.succ_add,deltaSucc]
  · intro u cap i v found
    cases i with
    | zero => exact Or.inr rfl
    | succ i => exact cap i v found

def Images (d : Env) (s : Sub) (g h : Ctx) (F : Uses → Uses) :=
  ∀ i b, g[i]? = some b → Spends d h (s i) (F (delta i))

theorem move (sig : Signature d) (P : Sub → Ctx → Ctx → (Uses → Uses) → Prop)
    (unpack : ∀ {s g h F}, P s g h F → Maps d s g h ∧ Policy d g h F ∧ Images d s g h F)
    (next : ∀ {s g h F}, P s g h F → ∀ b, P (up s) (b::g) (onBinder s b::h) (extend F))
    {t u} (j : Spends d g t u) :
    ∀ {s h F}, P s g h F → Spends d h (run s t) (F u) := by
  induction j using Spends.rec
    (motive_2 := fun g modes xs u _ => ∀ {s h F}, P s g h F →
      Actuals d h modes (xs.map (run s)) (F u))
    (motive_3 := fun g key cs u _ => ∀ {s h F}, P s g h F →
      Alternatives d h key (transformCases s cs) (F u)) with
  | var e =>
    intro s h F w
    rw [runVar]
    exact (unpack w).2.2 _ _ e
  | global mem eq =>
    intro s h F w
    rw [runGlobal,(unpack w).2.1.globals _ _ mem]
    exact .global mem eq
  | univ => intro s h F w; rw [runUniv,(unpack w).2.1.linear.empty]; exact .univ
  | pi => intro s h F w; rw [runPi,(unpack w).2.1.linear.empty]; exact .pi
  | sigma => intro s h F w; rw [runSigma,(unpack w).2.1.linear.empty]; exact .sigma
  | fam => intro s h F w; rw [runFam,(unpack w).2.1.linear.empty]; exact .fam
  | lam _ close cap body =>
    intro s h F w
    rw [runLam]
    exact .lam (body (next w _)) close (fun k => (unpack w).2.1.capture _ (cap k))
  | app fn view _ _ l r =>
    intro s h F w
    rw [runApp,(unpack w).2.1.linear.add]
    have v := view.mapped s
    rw [runPi] at v
    exact .app (substitution sig fn (unpack w).1) v (l w) (r w)
  | pack view _ ih =>
    intro s h F w
    rw [runPack]
    have v := view.mapped s
    rw [runSigma] at v
    exact .pack v (ih w)
  | split term view _ _ l r x body =>
    intro s h F w
    rw [runSplit,(unpack w).2.1.linear.add]
    have v := view.mapped s
    rw [runSigma] at v
    exact .split (substitution sig term (unpack w).1) v (x w) (body (next (next w _) _)) l r
  | intro f row _ args =>
    intro s h F w
    rw [runIntro]
    exact .intro f row (args w)
  | elim f p b _ _ x arms =>
    intro s h F w
    rw [runElim,(unpack w).2.1.linear.add]
    have a := arms w
    rw [transformZip] at a
    exact .elim f p (by simpa) (x w) a
  | nil =>
    rename_i s h F w
    rw [(unpack w).2.1.linear.empty]
    exact .nil
  | cons _ _ x xs =>
    rename_i s h F w
    rw [(unpack w).2.1.linear.add,(unpack w).2.1.linear.scale]
    exact .cons (fun c => x c w) (xs w)
  | empty => exact .empty
  | branch scope _ paid _ arm rest =>
    rename_i s h F w
    exact .branch scope (arm w) ((unpack w).2.1.linear.arms paid) (rest w)

theorem deltaHead (l : Linear F) : extend F (delta 0) = delta 0 := by
  have z : tail (delta 0) = zero := by funext i; simp [delta,tail,zero]
  unfold extend
  rw [z,l.empty]
  funext j
  cases j with
  | zero => rfl
  | succ j => change zero j = _; simp [zero,delta]

-- First transport variable-to-variable maps. This derives weakening
-- without assuming substitution is already available for open images.
def RenamePlan (d : Env) (s : Sub) (g h : Ctx) (F : Uses → Uses) :=
  Ren s g h ∧ Policy d g h F ∧
    ∀ i b, g[i]? = some b → ∃ j, s i = .var j ∧ F (delta i) = delta j

theorem weakenUse (sig : Signature d) {t u} (j : Spends d g t u) (b : Binder) :
    Spends d (b::g) (lift 1 t) (insert u) := by
  rw [← runShift]
  apply move sig (RenamePlan d) _ _ j
  · refine ⟨?_,insertion d g b,?_⟩
    · intro i c e
      exact ⟨i+1,c,by simpa using e,rfl,by rw [runShift,lift_add]⟩
    · intro i c _
      exact ⟨i+1,rfl,(deltaSucc i).symm⟩
  · intro s g h F w
    refine ⟨?_,w.2.1,?_⟩
    · intro i c e
      obtain ⟨k,v,found,eq,ty⟩ := w.1 i c e
      rw [eq,ty]
      exact .var found
    · intro i c e
      obtain ⟨k,v,found,eq,_⟩ := w.1 i c e
      obtain ⟨l,eq',u⟩ := w.2.2 i c e
      rw [eq] at eq'
      cases eq'
      rw [eq,u]
      exact .var found
  · intro s g h F w a
    refine ⟨renNext w.1 a,w.2.1.next s a,?_⟩
    intro i c e
    cases i with
    | zero => exact ⟨0,rfl,deltaHead w.2.1.linear⟩
    | succ i =>
      obtain ⟨k,eq,act⟩ := w.2.2 i c (by simpa using e)
      exact ⟨k+1,by simp [up,eq,lift,mapVars],by rw [deltaSucc,extendInsert,act,deltaSucc]⟩

def Assignment (d : Env) (s : Sub) (g h : Ctx) (F : Uses → Uses) :=
  Maps d s g h ∧ Policy d g h F ∧ Images d s g h F

theorem spendSub (sig : Signature d) {t u} (j : Spends d g t u)
    (w : Assignment d s g h F) : Spends d h (run s t) (F u) := by
  refine move sig (Assignment d) (fun a => a) ?_ j w
  intro s g h F a b
  refine ⟨mapsNext sig a.1 b,a.2.1.next s b,?_⟩
  intro i c e
  cases i with
  | zero =>
    rw [up,deltaHead a.2.1.linear]
    exact .var (b := onBinder s b) rfl
  | succ i =>
    rw [up,deltaSucc,extendInsert]
    exact weakenUse sig (a.2.2 i c (by simpa using e)) _

def InBudget (g : Ctx) (u : Uses) :=
  ∀ i : Fin g.length, Fits (g.get i).mode (u i.val)

def Safe (d : Env) (g h : Ctx) (F : Uses → Uses) :=
  ∀ u, InBudget (resources d g) u → InBudget (resources d h) (F u)

theorem conservation {q : Request} {t} (ok : q.check d t = .ok ())
    (w : Assignment d s q.ctx h F) (safe : Safe d q.ctx h F) :
    Judges d h (run s t) (run s q.expected) ∧
    ∃ u, q.measure d t true = .ok u ∧ Spends d h (run s t) (F u) ∧
      InBudget (resources d h) (F u) := by
  obtain ⟨u,measured,budget⟩ := inventory ok
  refine ⟨checkedSubstitution ok w.1,u,measured,?_,safe _ budget⟩
  unfold Request.measure Request.measureAt at measured
  simp only [bindOK,pureOK] at measured
  obtain ⟨_,_,_,chk,_,_,rfl⟩ := measured
  exact spendSub (signature (checkedEnv ok)) (counts d 512 chk) w

#print axioms conservation
end UK3
