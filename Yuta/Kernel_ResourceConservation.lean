import Yuta.Kernel_GlobalSubstitution
import Yuta.Kernel_Conservation
import Yuta.Kernel_EnvironmentSpending

open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Fits Grant rank)

variable {d : Env} {s : Sub} {g h : Ctx} {F : Uses → Uses}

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

theorem carry {e : Env} {abs : String → Bool} {θ : SigMap} (w : Sends d e abs θ) (sig : Signature e)
    (P : Sub → Ctx → Ctx → (Uses → Uses) → (Nat → Prop) → Prop)
    (unpack : ∀ {s g h F N}, P s g h F N → Carries d e θ s g h F N)
    (next : ∀ {s g h F N}, P s g h F N → ∀ b,
      P (up s) (b::g) (onBinder s (θ.binder b)::h) (extend F) (beyond N))
    {t u} (j : Spends d g t u) (ok : avoids abs t = true) :
    ∀ {s h F N}, P s g h F N → Live N u → Spends e h (run s (θ.act t)) (F u) := by
  have cl := w.closed
  induction j using Yuta.Typing.SpendsFor.rec
    (motive_2 := fun g modes xs u _ => (∀ x ∈ xs, avoids abs x = true) →
      ∀ {s h F N}, P s g h F N → Live N u → Actuals e h modes ((xs.map θ.act).map (run s)) (F u))
    (motive_3 := fun g n key cs u _ => n = 0 → (∀ z ∈ cs, avoids abs z.2.2 = true) →
      ∀ {s h F N}, P s g h F N → (∀ p ∈ u, Live N p.2) →
      Alternatives e h (θ.fam key) (transformCases s (θ.cases cs)) (through F u)) with
  | @var g i b found =>
    intro s h F N p l
    rw [SigMap.act,runVar]
    exact (unpack p).vars _ _ found (l i (by simp [delta]))
  | @global a i key g mem eq =>
    intro s h F N p l
    obtain ⟨entry,mem,name⟩ := sourceSlot mem
    rw [← eq,← name]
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
    have v := (SigMap.join cl view).runBoth s
    rw [SigMap.act,runPi] at v
    rw [SigMap.act,runApp,(unpack p).linear.add]
    exact .app (w.at sig fn ok.1 (unpack p).typed) v (l ok.1 p n.left) (r (by simp [ok.2]) p n.right)
  | pack view _ ih =>
    intro s h F N p n
    simp only [avoids,Bool.and_eq_true] at ok
    have v := (SigMap.join cl view).runBoth s
    rw [SigMap.act,runSigma] at v
    rw [SigMap.act,runPack]
    exact .pack v (ih (by simp [ok.1.2,ok.2]) p n)
  | split term view _ _ l r x body =>
    intro s h F N p n
    simp only [avoids,Bool.and_eq_true] at ok
    have v := (SigMap.join cl view).runBoth s
    rw [SigMap.act,runSigma] at v
    rw [SigMap.act,runSplit,(unpack p).linear.add]
    exact .split (act := id) (w.at sig term ok.1.1 (unpack p).typed) v (x ok.1.1 p n.left)
      (body ok.2 (next (next p _) _) n.right.bind.bind) l r
  | intro found tag _ args =>
    intro s h F N p n
    obtain ⟨_,src,rfl⟩ := Yuta.Typing.Ordered.sourceFamily found
    obtain ⟨f',found',tag'⟩ := w.row src tag
    rw [SigMap.act,runIntro]
    refine .intro (Yuta.Typing.Ordered.found found') tag' ?_
    rw [fieldModes]
    exact args (by simpa [avoids] using ok) p n
  | elim found lp lb _ _ bill hx hs =>
    intro s h F N q n
    simp only [avoids,Bool.and_eq_true,Bool.not_eq_true',List.all_map,List.all_eq_true,
      Function.comp_apply,id_eq] at ok
    obtain ⟨_,src,rfl⟩ := Yuta.Typing.Ordered.sourceFamily found
    obtain ⟨f',found',_,rows⟩ := w.families _ _ src
    simp only [ok.1.1.1,Bool.false_eq_true,ite_false] at rows
    have z := hs rfl (fun z mem => ok.1.2 _ (mem_zip_arm mem)) q (fun _ mem => n.right.arm (bill.pays mem))
    simp only [Yuta.Typing.Ordered.decl] at z lp lb
    rw [SigMap.casesZip,← rows,transformZip] at z
    rw [SigMap.act,runElim,(unpack q).linear.add]
    exact .elim (Yuta.Typing.Ordered.found found') (by simpa [Yuta.Typing.Ordered.decl,rows] using lp) (by simpa [Yuta.Typing.Ordered.decl,rows] using lb) (hx ok.2 q n.left) z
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
    rename_i zero ok s h F N p n
    cases zero
    obtain ⟨_,sc,eq⟩ := Yuta.Typing.scopeTransport (qs' := []) (m' := .var 0) scope
    rw [← eq]
    exact .branch (b := θ.branch _) (Yuta.Typing.Ordered.scopeZero.mp (SigMap.onScope cl (Yuta.Typing.Ordered.scopeZero.mpr sc))) (arm (ok _ (List.mem_cons_self ..)) p (n _ (List.mem_cons_self ..)))
      (rest rfl (fun x mem => ok x (List.mem_cons_of_mem _ mem)) p fun q mem => n q (List.mem_cons_of_mem _ mem))

-- First transport variable-to-variable maps. This derives weakening
-- without assuming substitution is already available for open images.
theorem weakenUse (sig : Signature d) {t u} (j : Spends d g t u) (b : Binder) :
    Spends d (b::g) (lift 1 t) (insert u) := by
  have k := carry (Sends.unit sig) sig (fun s g h F _ =>
    Ren s g h ∧ Policy d.globals (·.binding) g h F ∧
      ∀ i b, g[i]? = some b → ∃ j, s i = .var j ∧ F (delta i) = delta j)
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
    refine ⟨renNext w.1 a,w.2.1.next rfl,?_⟩
    intro i c e
    cases i with
    | zero => exact ⟨0,rfl,deltaHead w.2.1.linear⟩
    | succ i =>
      obtain ⟨k,eq,act⟩ := w.2.2 i c (by simpa using e)
      exact ⟨k+1,by simp [up,eq,lift,mapVars],by rw [deltaSucc,extendInsert,act,deltaSucc]⟩
  · refine ⟨?_,.insertion g b,?_⟩
    · intro i c e
      exact ⟨i+1,c,by simpa using e,rfl,by rw [runShift,lift_add]⟩
    · intro i c _
      exact ⟨i+1,rfl,(deltaSucc i).symm⟩

theorem Carries.next {e : Env} {θ : SigMap} {N : Nat → Prop} (cl : θ.Closed) (sig : Signature e)
    (w : Carries d e θ s g h F N) (b : Binder) :
    Carries d e θ (up s) (b::g) (onBinder s (θ.binder b)::h) (extend F) (beyond N) := by
  refine ⟨mapsNext sig w.typed _,w.linear.extendUp,captureNext rfl w.capture,?_,?_⟩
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
  Maps d s g h ∧ Policy d.globals (·.binding) g h F ∧
    ∀ i b, g[i]? = some b → Spends d h (s i) (F (delta i))

theorem spendSub (sig : Signature d) {t u} (j : Spends d g t u)
    (w : Assignment d s g h F) : Spends d h (run s t) (F u) := by
  have c : Carries d d {} s g h F (fun _ => True) := by
    refine ⟨?_,w.2.1.linear,w.2.1.capture,fun i b e _ => w.2.2 i b e,?_⟩
    · simpa only [SigMap.binderUnit,List.map_id] using w.1
    · intro a i mem _
      rw [w.2.1.globals _ _ mem]
      exact .global mem rfl
  simpa only [SigMap.actUnit,id_eq] using c.spends (Sends.unit sig) sig j (avoidsNone t) Live.all

def Safe (d : Env) (g h : Ctx) (F : Uses → Uses) :=
  ∀ u, InBudget (resources d g) u → InBudget (resources d h) (F u)

/-- A reusable demand leaves the greatest bill unchanged. An additive map
that preserves budgets therefore preserves reusability in both channels. -/
theorem Additive.reusable_of_budget (l : Additive F)
    (safe : ∀ u, InBudget g u → InBudget h (F u)) (u : Uses) (ok : Yuta.Typing.Reusable g u) :
    Yuta.Typing.Reusable h (F u) := by
  have absorb : plus (ceiling g) u = ceiling g := by
    funext i
    unfold plus ceiling
    cases e : g[i]? with
    | some b => exact ok i b e
    | none =>
      apply Usage.absorb_channels.mpr
      intro c _
      match c with | 0 | 1 => rfl
  have eq := congrArg F absorb
  rw [l] at eq
  have bound := Yuta.Typing.Budget.iff_fin.mpr ((l.budget_iff g h).mp safe)
  apply Yuta.Typing.Reusable.iff_channels.mpr
  intro i b e c used
  have many := Usage.absorb_channels.mp (congrFun eq i) c used
  exact ((Usage.small_iff ..).mp (Usage.fits_iff.mp (bound i b e) c)).elim
    (fun same => same.symm.trans many) id

theorem Linear.capture_of_budget (l : Linear F)
    (safe : ∀ u, InBudget g u → InBudget h (F u)) (u : Uses) (ok : Capture g u) :
    Capture h (F u) :=
  l.capture (l.add.reusable_of_budget safe) u ok

theorem conservation {q : Request} {t} (ok : q.check d t = .ok ())
    (w : Assignment d s q.ctx h F) (safe : Safe d q.ctx h F) :
    Yuta.Typing.Types (asSig d) h (run s t) (run s q.expected) ∧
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
end Yuta.Metatheory
