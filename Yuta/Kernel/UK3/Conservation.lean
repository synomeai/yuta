import Yuta.Kernel.UK3.Spending
namespace UK3
open UK2
open YutaUsage (D Q Fits Mode rank)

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

/-! ## One theorem for usage

`N` marks the resources whose image has to be paid for. A variable or a global
that is only mentioned in types needs a typed image but no resource derivation. -/

def beyond (N : Nat → Prop) : Nat → Prop
  | 0 => True
  | i+1 => N i

/-- Every resource that `u` really uses is marked. -/
def Live (N : Nat → Prop) (u : Uses) := ∀ i, (u i).get 0 ≠ 0 → N i

namespace Live
variable {N : Nat → Prop} {u v : Uses}
theorem left (l : Live N (plus u v)) : Live N u := fun i n => l i fun z => n (by
  have k : ∀ x y : Q, x + y = 0 → x = 0 := by intro x y; cases x <;> cases y <;> decide
  exact k _ _ z)
theorem right (l : Live N (plus u v)) : Live N v := fun i n => l i fun z => n (by
  have k : ∀ x y : Q, x + y = 0 → y = 0 := by intro x y; cases x <;> cases y <;> decide
  exact k _ _ z)
theorem arg {m : Mode} (l : Live N (times m.weight u)) (c : m.consumes = true) : Live N u :=
  fun i n => l i fun z => n (by
    have k : ∀ x : Q, m.weight.get 0 * x = 0 → x = 0 := by
      cases m with
      | index | copied => contradiction
      | pass k => cases k <;> intro x <;> cases x <;> decide
    exact k _ z)
theorem arm {ms} (l : Live N v) (p : Pays ms u v) : Live N u := fun i n => l i fun z => n (by
  have k := p i 0
  rw [z] at k
  have e := k (by decide)
  simp only [show rank (0 : Q) = 0 from rfl,Nat.mul_zero,Nat.add_zero] at e
  revert e; cases (u i).get 0 <;> decide)
theorem bind (l : Live N (tail u)) : Live (beyond N) u
  | 0,_ => trivial
  | i+1,n => l i n
theorem all : Live (fun _ => True) u := fun _ _ => trivial
end Live

/-- The usage half of an action `(θ,s)`: `F` sends uses over `g` and the
globals of `d` to uses over `h` and the globals of `e`. -/
structure Carries (d e : Env) (θ : SigMap) (s : Sub) (g h : Ctx) (F : Uses → Uses)
    (N : Nat → Prop) : Prop where
  typed : Maps e s (g.map θ.binder) h
  linear : Linear F
  capture : ∀ u, Capture (resources d g) u → Capture (resources e h) (F u)
  vars : ∀ i b, g[i]? = some b → N i → Spends e h (s i) (F (delta i))
  globals : ∀ a i, (a,i) ∈ d.globals.zipIdx → N (g.length+i) →
    Spends e h (θ.glob a.name) (F (delta (g.length+i)))

theorem fieldModes {θ : SigMap} (key : String) (r : Row) :
    ((θ.row r).fields.map (Field.binding (θ.fam key))).map Binder.mode =
      (r.fields.map (Field.binding key)).map Binder.mode := by
  simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding,SigMap.binder]

theorem carry {e : Env} {abs : String → Bool} {θ : SigMap} (w : Sends d e abs θ) (sig : Signature e)
    (P : Sub → Ctx → Ctx → (Uses → Uses) → (Nat → Prop) → Prop)
    (unpack : ∀ {s g h F N}, P s g h F N → Carries d e θ s g h F N)
    (next : ∀ {s g h F N}, P s g h F N → ∀ b,
      P (up s) (b::g) (onBinder s (θ.binder b)::h) (extend F) (beyond N))
    {t u} (j : Spends d g t u) (ok : avoids abs t = true) :
    ∀ {s h F N}, P s g h F N → Live N u → Spends e h (run s (θ.act t)) (F u) := by
  have cl := w.closed
  induction j using Spends.rec
    (motive_2 := fun g modes xs u _ => (∀ x ∈ xs, avoids abs x = true) →
      ∀ {s h F N}, P s g h F N → Live N u → Actuals e h modes ((xs.map θ.act).map (run s)) (F u))
    (motive_3 := fun g key cs u _ => (∀ z ∈ cs, avoids abs z.2.2 = true) →
      ∀ {s h F N}, P s g h F N → (∀ p ∈ u, Live N p.2) →
      Alternatives e h (θ.fam key) (transformCases s (θ.cases cs)) (through F u)) with
  | @var g i b found =>
    intro s h F N p l
    rw [SigMap.act,runVar]
    exact (unpack p).vars _ _ found (l i (by simp [delta]))
  | @global a i key g mem eq =>
    intro s h F N p l
    subst key
    rw [SigMap.act,cl]
    exact (unpack p).globals _ _ mem (l _ (by simp [delta]))
  | univ => intro s h F N p _; rw [(unpack p).linear.empty]; simp only [SigMap.act,runUniv]; exact .univ
  | pi => intro s h F N p _; rw [(unpack p).linear.empty]; simp only [SigMap.act,runPi]; exact .pi
  | sigma => intro s h F N p _; rw [(unpack p).linear.empty]; simp only [SigMap.act,runSigma]; exact .sigma
  | fam => intro s h F N p _; rw [(unpack p).linear.empty]; simp only [SigMap.act,runFam]; exact .fam
  | lam _ close cap body =>
    intro s h F N p l
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act,runLam]
    exact .lam (body ok.2 (next p _) l.bind) close (fun k => (unpack p).capture _ (cap k))
  | app fn view _ _ l r =>
    intro s h F N p n
    simp only [avoids,Bool.and_eq_true] at ok
    have v := (SigMap.view cl view).mapped s
    rw [SigMap.act,runPi] at v
    rw [SigMap.act,runApp,(unpack p).linear.add]
    exact .app (w.at sig fn ok.1 (unpack p).typed) v (l ok.1 p n.left) (r (by simp [ok.2]) p n.right)
  | pack view _ ih =>
    intro s h F N p n
    simp only [avoids,Bool.and_eq_true] at ok
    have v := (SigMap.view cl view).mapped s
    rw [SigMap.act,runSigma] at v
    rw [SigMap.act,runPack]
    exact .pack v (ih (by simp [ok.1.2,ok.2]) p n)
  | split term view _ _ l r x body =>
    intro s h F N p n
    simp only [avoids,Bool.and_eq_true] at ok
    have v := (SigMap.view cl view).mapped s
    rw [SigMap.act,runSigma] at v
    rw [SigMap.act,runSplit,(unpack p).linear.add]
    exact .split (w.at sig term ok.1.1 (unpack p).typed) v (x ok.1.1 p n.left)
      (body ok.2 (next (next p _) _) n.right.bind.bind) l r
  | intro found tag _ args =>
    intro s h F N p n
    obtain ⟨f',found',tag'⟩ := w.row found tag
    rw [SigMap.act,runIntro]
    refine .intro found' tag' ?_
    rw [fieldModes]
    exact args (by simpa [avoids] using ok) p n
  | elim found lp lb _ _ bill hx hs =>
    intro s h F N q n
    simp only [avoids,Bool.and_eq_true,Bool.not_eq_true',List.all_map,List.all_eq_true,
      Function.comp_apply,id_eq] at ok
    obtain ⟨f',found',_,rows⟩ := w.families _ _ found
    simp only [ok.1.1.1,Bool.false_eq_true,ite_false] at rows
    have z := hs (fun z mem => ok.1.2 _ (mem_zip_arm mem)) q (fun _ mem => n.right.arm (bill.pays mem))
    rw [SigMap.casesZip,← rows,transformZip] at z
    rw [SigMap.act,runElim,(unpack q).linear.add]
    exact .elim found' (by simpa [rows] using lp) (by simpa [rows] using lb) (hx ok.2 q n.left) z
      ((unpack q).linear.bill bill)
  | nil =>
    rename_i _ s h F N p _
    rw [(unpack p).linear.empty]
    exact .nil
  | cons _ _ x xs =>
    rename_i ok s h F N p n
    rw [(unpack p).linear.add,(unpack p).linear.scale]
    exact .cons (fun c => x c (ok _ (List.mem_cons_self ..)) p (n.left.arg c))
      (xs (fun x mem => ok x (List.mem_cons_of_mem _ mem)) p n.right)
  | empty => exact .empty
  | branch scope _ _ arm rest =>
    rename_i ok s h F N p n
    exact .branch (b := θ.branch _) (SigMap.onScope cl scope) (arm (ok _ (List.mem_cons_self ..)) p (n _ (List.mem_cons_self ..)))
      (rest (fun x mem => ok x (List.mem_cons_of_mem _ mem)) p fun q mem => n q (List.mem_cons_of_mem _ mem))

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
  have k := carry (Sends.unit sig) sig (fun s g h F _ => RenamePlan d s g h F)
    (s := fun i => .var (i+1)) (h := b::g) (F := insert) (N := fun _ => True) ?_ ?_ j (avoidsNone t) ?_ Live.all
  · simpa only [SigMap.actUnit,id_eq,runShift] using k
  · intro s g h F N w
    refine ⟨?_,w.2.1.linear,w.2.1.capture,?_,?_⟩
    · simp only [SigMap.binderUnit,List.map_id]
      intro i c e
      obtain ⟨k,v,found,eq,ty⟩ := w.1 i c e
      rw [eq,ty]
      exact .var found
    · intro i c e _
      obtain ⟨k,v,found,eq,_⟩ := w.1 i c e
      obtain ⟨l,eq',u⟩ := w.2.2 i c e
      rw [eq] at eq'
      cases eq'
      rw [eq,u]
      exact .var found
    · intro a i mem _
      rw [w.2.1.globals _ _ mem]
      exact .global mem rfl
  · intro s g h F N w a
    rw [SigMap.binderUnit,id_eq]
    refine ⟨renNext w.1 a,w.2.1.next s a,?_⟩
    intro i c e
    cases i with
    | zero => exact ⟨0,rfl,deltaHead w.2.1.linear⟩
    | succ i =>
      obtain ⟨k,eq,act⟩ := w.2.2 i c (by simpa using e)
      exact ⟨k+1,by simp [up,eq,lift,mapVars],by rw [deltaSucc,extendInsert,act,deltaSucc]⟩
  · refine ⟨?_,insertion d g b,?_⟩
    · intro i c e
      exact ⟨i+1,c,by simpa using e,rfl,by rw [runShift,lift_add]⟩
    · intro i c _
      exact ⟨i+1,rfl,(deltaSucc i).symm⟩

theorem Carries.next {e : Env} {θ : SigMap} {N : Nat → Prop} (cl : θ.Closed) (sig : Signature e)
    (w : Carries d e θ s g h F N) (b : Binder) :
    Carries d e θ (up s) (b::g) (onBinder s (θ.binder b)::h) (extend F) (beyond N) := by
  refine ⟨mapsNext sig w.typed _,w.linear.extendUp,?_,?_,?_⟩
  · intro u cap i c found
    cases i with
    | zero =>
      simp [resources] at found
      subst c
      exact cap 0 b rfl
    | succ i => exact w.capture (tail u) (fun j c f => cap (j+1) c f) i c found
  · intro i c found n
    cases i with
    | zero =>
      rw [up,deltaHead w.linear]
      exact .var (b := onBinder s (θ.binder b)) rfl
    | succ i =>
      rw [up,deltaSucc,extendInsert]
      exact weakenUse sig (w.vars i c (by simpa using found) n) _
  · intro a i mem n
    rw [List.length_cons,Nat.succ_add] at n ⊢
    have k := weakenUse sig (w.globals a i mem n) (onBinder s (θ.binder b))
    rw [← runShift,cl] at k
    rwa [deltaSucc,extendInsert]

/-- Usage is preserved by filling the globals by `θ` and the variables by `s`. -/
theorem Carries.spends {e : Env} {abs : String → Bool} {θ : SigMap} {N : Nat → Prop}
    (c : Carries d e θ s g h F N) (w : Sends d e abs θ) (sig : Signature e)
    {t u} (j : Spends d g t u) (ok : avoids abs t = true) (l : Live N u) :
    Spends e h (run s (θ.act t)) (F u) :=
  carry w sig (Carries d e θ) (fun a => a) (fun a b => a.next w.closed sig b) j ok c l

def Assignment (d : Env) (s : Sub) (g h : Ctx) (F : Uses → Uses) :=
  Maps d s g h ∧ Policy d g h F ∧ Images d s g h F

theorem spendSub (sig : Signature d) {t u} (j : Spends d g t u)
    (w : Assignment d s g h F) : Spends d h (run s t) (F u) := by
  have c : Carries d d {} s g h F (fun _ => True) := by
    refine ⟨?_,w.2.1.linear,w.2.1.capture,fun i b e _ => w.2.2 i b e,?_⟩
    · simpa only [SigMap.binderUnit,List.map_id] using w.1
    · intro a i mem _
      rw [w.2.1.globals _ _ mem]
      exact .global mem rfl
  simpa only [SigMap.actUnit,id_eq] using c.spends (Sends.unit sig) sig j (avoidsNone t) Live.all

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
  exact spendSub (signature (checkedEnv ok)) (counts d _ chk) w

#print axioms Carries.spends
#print axioms conservation
end UK3
