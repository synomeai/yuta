import Yuta.Kernel.Parameters.Unique
import Yuta.Kernel.Parameters.Demand
import Yuta.Kernel.UK3.ResourceSteps

/-! Counting in a column. A term is written with the names of the column and
typed with the bodies in their places. One theorem moves an account along a
map `θ` of the names and a map `s` of the variables: weakening, substitution,
filling a hole and unfolding the bodies are instances. -/
namespace Param
open UK2 UK3 Expr
open YutaUsage (Mode Fits)

mutual
inductive Spends (d : Column) : Ctx → Expr → Uses → Prop where
  | var : g[i]? = some b → Spends d g (.var i) (delta i)
  | global : (e,i) ∈ d.slots.zipIdx → e.name = key → Spends d g (.global key) (delta (g.length+i))
  | univ : Spends d g (.univ l) zero
  | pi : Spends d g (.pi k b a e) zero
  | sigma : Spends d g (.sigma b c a e) zero
  | fam : Spends d g (.fam key xs) zero
  | lam : Spends d (⟨b,d.view.act a⟩::g) t u → Fits b (u 0) →
      (k = .many → Capture (resources d g) (tail u)) → Spends d g (.lam k b a t) (tail u)
  | app : Types d.sig g (d.view.act f) ty → Join ty (.pi k b a e) → Spends d g f u →
      Actuals d g [b] [x] v → Spends d g (.app f x) (plus u v)
  | pack : Join (d.view.act a) (.sigma b c l r) → Actuals d g [b,c] [x,y] u → Spends d g (.pack a x y) u
  | split : Types d.sig g (d.view.act x) ty → Join ty (.sigma b c a e) → Spends d g x u →
      Spends d (⟨c,e⟩::⟨b,a⟩::g) t v → Fits b (v 1) → Fits c (v 0) →
      Spends d g (.split x m t) (plus u (tail (tail v)))
  | intro : d.sig.find key = some f → f.shape.rows[j]? = some row →
      Actuals d g ((row.fields.map (Field.binding key)).map Binder.mode) xs u →
      Spends d g (.intro key j xs) u
  | elim : d.sig.find key = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Spends d g x u → Alternatives d g f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps → Bill ps v →
      Spends d g (.elim key p m bs x) (plus u v)
inductive Actuals (d : Column) : Ctx → List Mode → List Expr → Uses → Prop where
  | nil : Actuals d g [] [] zero
  | cons : (b.consumes = true → Spends d g x u) → Actuals d g bs xs v →
      Actuals d g (b::bs) (x::xs) (plus (times b.weight u) v)
/-- Only the recursive results of a branch matter here, so any parameters and
any motive may be used to lay it out. -/
inductive Alternatives (d : Column) : Ctx → Nat → String → Cases → Bills → Prop where
  | empty : Alternatives d g n key [] []
  | branch : branchScope n key qs row bits m = .ok b → Spends d g arm u →
      Alternatives d g n key rest ps → Alternatives d g n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end

/-! ## Moving an account -/

/-- `θ` moves the names and `η` what they stand for. The families in `abs` have
no constructors in `d`. -/
structure Moves (d e : Column) (θ η : SigMap) (abs : String → Bool := nothing) : Prop where
  sends : Links abs d.sig e.sig η
  clean : ∀ k, avoids abs (d.view.glob k) = true
  tidy : Tidy e.sig
  view : e.view.Closed
  fam : θ.fam = η.fam
  over : ∀ t, e.view.act (θ.act t) = η.act (d.view.act t)

theorem avoidsView {d : Column} {abs} (clean : ∀ k, avoids abs (d.view.glob k) = true) {t} (h : avoids abs t = true) :
    avoids abs (d.view.act t) = true := by
  induction t using Expr.rec (motive_2 := fun xs => (xs.map (avoids abs)).all id = true → ((xs.map d.view.act).map (avoids abs)).all id = true) with
  | global k => rw [SigMap.act]; exact clean k
  | elim key _ m bs x a b c =>
    simp only [avoids,SigMap.act,Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1,a h.1.1.2⟩,b h.1.2⟩,c h.2⟩
  | _ => simp_all [avoids,SigMap.act]

/-- The usage half of an action. `N` marks the resources whose image is paid for. -/
structure Carries (d e : Column) (θ η : SigMap) (s : Sub) (g h : Ctx) (F : Uses → Uses) (N : Nat → Prop) : Prop where
  typed : Maps e.sig (e.view.act ∘ s) (g.map η.binder) h
  linear : Linear F
  capture : ∀ u, Capture (resources d g) u → Capture (resources e h) (F u)
  vars : ∀ i b, g[i]? = some b → N i → Spends e h (s i) (F (delta i))
  globals : ∀ a i, (a,i) ∈ d.slots.zipIdx → N (g.length+i) → Spends e h (run s (θ.glob a.name)) (F (delta (g.length+i)))

def movedCases (η : SigMap) (f : Expr → Expr) (cs : Cases) : Cases :=
  cs.map fun x => ((η.row x.1.1,x.1.2),x.2.1,f x.2.2)

theorem movedZip (η : SigMap) (f : Expr → Expr) (rs : List Row) (p : Routes) (bs : List Expr) :
    movedCases η f (rs.zipIdx.zip (p.zip bs)) = (rs.map η.row).zipIdx.zip (p.zip (bs.map f)) := by
  suffices ∀ n, movedCases η f ((rs.zipIdx n).zip (p.zip bs)) =
      ((rs.map η.row).zipIdx n).zip (p.zip (bs.map f)) from this 0
  induction rs generalizing p bs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro n
    cases p <;> cases bs <;> simp [movedCases] at ih ⊢
    exact ih _ _ _

section
variable {d e : Column} {θ η : SigMap} {abs : String → Bool} {s : Sub} {g h : Ctx} {F : Uses → Uses} {N : Nat → Prop}

theorem viewRun (cl : e.view.Closed) (s : Sub) (t : Expr) :
    e.view.act (run s t) = run (e.view.act ∘ s) (e.view.act t) := SigMap.actRun cl s t

theorem viewUp (cl : e.view.Closed) (s : Sub) : e.view.act ∘ up s = up (e.view.act ∘ s) := by
  funext i; cases i with
  | zero => simp [up,SigMap.act]
  | succ i => exact SigMap.actLift cl 1 (s i)

theorem Moves.image (w : Moves d e θ η abs) (s : Sub) (t : Expr) :
    e.view.act (run s (θ.act t)) = run (e.view.act ∘ s) (η.act (d.view.act t)) := by
  rw [viewRun w.view,w.over]

theorem Moves.typedAt (w : Moves d e θ η abs) {t a} (ok : avoids abs t = true) (j : Types d.sig g (d.view.act t) a)
    (m : Maps e.sig (e.view.act ∘ s) (g.map η.binder) h) :
    Types e.sig h (e.view.act (run s (θ.act t))) (run (e.view.act ∘ s) (η.act a)) := by
  rw [w.image]; exact w.sends.at w.tidy j (avoidsView w.clean ok) m

theorem Moves.meets (w : Moves d e θ η abs) {a b} (s : Sub) (v : Join a b) : Join (run s (η.act a)) (run s (η.act b)) :=
  (SigMap.join w.sends.closed v).runBoth s

theorem fieldModes {η : SigMap} (key : String) (r : Row) :
    ((η.row r).fields.map (Field.binding (η.fam key))).map Binder.mode = (r.fields.map (Field.binding key)).map Binder.mode := by
  simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding,SigMap.binder]

theorem carry (w : Moves d e θ η abs)
    (P : Sub → Ctx → Ctx → (Uses → Uses) → (Nat → Prop) → Prop)
    (unpack : ∀ {s g h F N}, P s g h F N → Carries d e θ η s g h F N)
    (next : ∀ {s g h F N}, P s g h F N → ∀ b,
      P (up s) (b::g) (onBinder (e.view.act ∘ s) (η.binder b)::h) (extend F) (beyond N))
    {t u} (j : Spends d g t u) : avoids abs t = true → ∀ {s h F N}, P s g h F N → Live N u → Spends e h (run s (θ.act t)) (F u) := by
  have cl := w.sends.closed
  induction j using Spends.rec
    (motive_2 := fun g modes xs u _ => (xs.map (avoids abs)).all id = true → ∀ {s h F N}, P s g h F N → Live N u →
      Actuals e h modes ((xs.map θ.act).map (run s)) (F u))
    (motive_3 := fun g n key cs u _ => (∀ z ∈ cs, avoids abs z.2.2 = true) → ∀ {s h F N}, P s g h F N → (∀ p ∈ u, Live N p.2) →
      Alternatives e h n (η.fam key) (movedCases η (fun t => run s (θ.act t)) cs) (through F u)) with
  | @var g i b found =>
    intro _ s h F N p l
    rw [SigMap.act,runVar]
    exact (unpack p).vars _ _ found (l i (by simp [delta]))
  | @global a i key g mem eq =>
    intro _ s h F N p l
    subst key
    rw [SigMap.act]
    exact (unpack p).globals _ _ mem (l _ (by simp [delta]))
  | univ => intro _ s h F N p _; rw [(unpack p).linear.empty]; simp only [SigMap.act,runUniv]; exact .univ
  | pi => intro _ s h F N p _; rw [(unpack p).linear.empty]; simp only [SigMap.act,runPi]; exact .pi
  | sigma => intro _ s h F N p _; rw [(unpack p).linear.empty]; simp only [SigMap.act,runSigma]; exact .sigma
  | fam => intro _ s h F N p _; rw [(unpack p).linear.empty]; simp only [SigMap.act,runFam]; exact .fam
  | lam _ close cap body =>
    intro ok s h F N p l
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act,runLam]
    have z : Spends e (⟨_,run (e.view.act ∘ s) (η.act (d.view.act _))⟩::h) _ _ := body ok.2 (next p _) l.bind
    rw [← w.image] at z
    exact .lam z close (fun k => (unpack p).capture _ (cap k))
  | app fn view _ _ l r =>
    intro ok s h F N p n
    simp only [avoids,Bool.and_eq_true] at ok
    have v := w.meets (e.view.act ∘ s) view
    rw [SigMap.act,runPi] at v
    rw [SigMap.act,runApp,(unpack p).linear.add]
    exact .app (w.typedAt ok.1 fn (unpack p).typed) v (l ok.1 p n.left) (r (by simp [ok.2]) p n.right)
  | pack view _ ih =>
    intro ok s h F N p n
    simp only [avoids,Bool.and_eq_true] at ok
    have v := w.meets (e.view.act ∘ s) view
    rw [SigMap.act,runSigma,← w.image] at v
    rw [SigMap.act,runPack]
    exact .pack v (ih (by simp [ok.1.2,ok.2]) p n)
  | split term view _ _ l r x body =>
    intro ok s h F N p n
    simp only [avoids,Bool.and_eq_true] at ok
    have v := w.meets (e.view.act ∘ s) view
    rw [SigMap.act,runSigma] at v
    rw [SigMap.act,runSplit,(unpack p).linear.add]
    have z := body ok.2 (next (next p _) _) n.right.bind.bind
    rw [viewUp w.view] at z
    exact .split (w.typedAt ok.1.1 term (unpack p).typed) v (x ok.1.1 p n.left) z l r
  | @intro key f j row _ _ _ found tag _ args =>
    intro ok s h F N p n
    rw [avoids] at ok
    obtain ⟨f',found',_,_,rows⟩ := w.sends.families _ _ found
    have rows : f'.shape.rows = f.shape.rows.map η.row := by
      split at rows
      · rw [rows] at tag; simp at tag
      · exact rows
    rw [SigMap.act,runIntro,w.fam]
    refine .intro found' (row := η.row row) (by simp [rows,tag]) ?_
    rw [fieldModes]
    exact args ok p n
  | elim found lp lb _ _ bill hx hs =>
    intro ok s h F N q n
    simp only [avoids,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨no,_⟩,okB⟩,okX⟩ := ok
    obtain ⟨f',found',np,_,rows⟩ := w.sends.families _ _ found
    rw [ite_eq_right (by simpa using no)] at rows
    have z := hs (fun z mem => List.all_eq_true.mp okB _ (List.mem_map_of_mem (List.of_mem_zip (List.of_mem_zip mem).2).2)) q (fun _ mem => n.right.arm (bill.pays mem))
    rw [movedZip,← rows,← np] at z
    rw [SigMap.act,runElim,(unpack q).linear.add,w.fam]
    refine .elim found' (by simpa [rows] using lp) (by simpa [rows] using lb) (hx okX q n.left) ?_
      ((unpack q).linear.bill bill)
    simpa [List.map_map,Function.comp_def] using z
  | nil =>
    rename_i _ s h F N p _
    rw [(unpack p).linear.empty]
    exact .nil
  | cons _ _ x xs =>
    rename_i ok s h F N p n
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at ok
    rw [(unpack p).linear.add,(unpack p).linear.scale]
    exact .cons (fun c => x c ok.1 p (n.left.arg c)) (xs ok.2 p n.right)
  | empty => exact .empty
  | branch scope _ _ arm rest =>
    rename_i ok s h F N p n
    exact .branch (b := η.branch _) (onScope cl scope) (arm (ok _ (List.mem_cons_self ..)) p (n _ (List.mem_cons_self ..)))
      (rest (fun z m => ok z (List.mem_cons_of_mem _ m)) p fun q mem => n q (List.mem_cons_of_mem _ mem))

/-! ## Weakening, then every other instance -/

theorem Moves.unit (t : Tidy d.sig) (cl : d.view.Closed) : Moves d d {} {} :=
  ⟨(Sends.unit t).links,fun _ => avoidsNone _,t,cl,rfl,fun t => by simp only [SigMap.actUnit,id_eq]⟩

/-- `F` moves the local variables and leaves the constants alone. -/
structure Policy (d : Column) (g h : Ctx) (F : Uses → Uses) : Prop where
  linear : Linear F
  globals : ∀ a i, (a,i) ∈ d.slots.zipIdx → F (delta (g.length+i)) = delta (h.length+i)
  capture : ∀ u, Capture (resources d g) u → Capture (resources d h) (F u)

theorem captureNext {e : Column} {b c : Binder} (m : c.mode = b.mode)
    (k : ∀ u, Capture (resources d g) u → Capture (resources e h) (F u)) (u : Uses)
    (cap : Capture (resources d (b::g)) u) : Capture (resources e (c::h)) (extend F u) := by
  intro i v found
  cases i with
  | zero =>
    simp [resources] at found
    subst v
    rw [m]; exact cap 0 b rfl
  | succ i => exact k (tail u) (fun j c e => cap (j+1) c e) i v found

theorem Policy.next (p : Policy d g h F) {b c : Binder} (m : c.mode = b.mode) : Policy d (b::g) (c::h) (extend F) := by
  refine ⟨p.linear.extendUp,?_,captureNext m p.capture⟩
  intro e i mem
  simp only [List.length_cons,Nat.succ_add,deltaSucc,extendInsert,p.globals e i mem]

theorem insertion (d : Column) (g : Ctx) (b : Binder) : Policy d g (b::g) insert := by
  refine ⟨insertLinear,?_,?_⟩
  · intro e i _
    rw [List.length_cons,Nat.succ_add,deltaSucc]
  · intro u cap i v found
    cases i with
    | zero => exact Or.inr rfl
    | succ i => exact cap i v found

theorem weakenUse (sig : Tidy d.sig) (cl : d.view.Closed) {t u} (j : Spends d g t u) (b : Binder) :
    Spends d (b::g) (lift 1 t) (insert u) := by
  let P := fun s g h F (_ : Nat → Prop) => UK3.Ren s g h ∧ Policy d g h F ∧ ∀ i, ∃ j, s i = .var j ∧ F (delta i) = delta j
  have view : ∀ {s : Sub} {F : Uses → Uses}, (∀ i, ∃ j, s i = Expr.var j ∧ F (delta i) = delta j) → d.view.act ∘ s = s := by
    intro s F r
    funext i
    obtain ⟨j,e,_⟩ := r i
    simp [e,SigMap.act]
  have k := carry (Moves.unit sig cl) P (s := fun i => .var (i+1)) (h := b::g) (F := insert) (N := fun _ => True) ?_ ?_ j (avoidsNone t) ?_ Live.all
  · simpa only [SigMap.actUnit,id_eq,runShift] using k
  · intro s g h F N w
    refine ⟨?_,w.2.1.linear,w.2.1.capture,?_,?_⟩
    · simp only [SigMap.binderUnit,List.map_id,view w.2.2]
      intro i c e
      obtain ⟨k,v,found,eq,ty⟩ := w.1 i c e
      rw [eq,ty]
      exact .var found
    · intro i c e _
      obtain ⟨k,v,found,eq,_⟩ := w.1 i c e
      obtain ⟨l,eq',u⟩ := w.2.2 i
      rw [eq] at eq'
      cases eq'
      rw [eq,u]
      exact .var found
    · intro a i mem _
      rw [w.2.1.globals _ _ mem,runGlobal]
      exact .global mem rfl
  · intro s g h F N w a
    rw [SigMap.binderUnit,id_eq,view w.2.2]
    refine ⟨renNext w.1 a,w.2.1.next rfl,fun i => ?_⟩
    cases i with
    | zero => exact ⟨0,rfl,deltaHead w.2.1.linear⟩
    | succ i =>
      obtain ⟨k,eq,act⟩ := w.2.2 i
      exact ⟨k+1,by simp [up,eq,lift,mapVars],by rw [deltaSucc,extendInsert,act,deltaSucc]⟩
  · refine ⟨?_,insertion d g b,?_⟩
    · intro i c e
      exact ⟨i+1,c,by simpa using e,rfl,by rw [runShift,lift_add]⟩
    · intro i
      exact ⟨i+1,rfl,(deltaSucc i).symm⟩

theorem Carries.next (cl : θ.Closed) (sig : Tidy e.sig) (view : e.view.Closed)
    (w : Carries d e θ η s g h F N) (b : Binder) :
    Carries d e θ η (up s) (b::g) (onBinder (e.view.act ∘ s) (η.binder b)::h) (extend F) (beyond N) := by
  refine ⟨?_,w.linear.extendUp,captureNext rfl w.capture,?_,?_⟩
  · rw [viewUp view]; exact mapsNext sig w.typed _
  · intro i c found n
    cases i with
    | zero =>
      rw [up,deltaHead w.linear]
      exact .var (b := onBinder (e.view.act ∘ s) (η.binder b)) rfl
    | succ i =>
      rw [up,deltaSucc,extendInsert]
      exact weakenUse sig view (w.vars i c (by simpa using found) n) _
  · intro a i mem n
    rw [List.length_cons,Nat.succ_add] at n ⊢
    have k := weakenUse sig view (w.globals a i mem n) (onBinder (e.view.act ∘ s) (η.binder b))
    rw [cl] at k ⊢
    rw [← runShift,cl] at k
    rwa [deltaSucc,extendInsert]

/-- An account moves with the names filled by `θ` and the variables by `s`. -/
theorem Carries.spends (c : Carries d e θ η s g h F N) (w : Moves d e θ η abs) (cl : θ.Closed)
    {t u} (j : Spends d g t u) (ok : avoids abs t = true) (l : Live N u) : Spends e h (run s (θ.act t)) (F u) :=
  carry w (Carries d e θ η) (fun a => a) (fun a b => a.next cl w.tidy w.view b) j ok c l

/-! ## Substitution in one column -/

/-- A variable that is only mentioned in types needs a typed image but no account. -/
structure Partial (d : Column) (s : Sub) (g h : Ctx) (F : Uses → Uses) : Prop where
  typed : Maps d.sig (d.view.act ∘ s) g h
  policy : Policy d g h F
  images : ∀ i b, g[i]? = some b → b.mode.consumes = true → Spends d h (s i) (F (delta i))

theorem Partial.next (sig : Tidy d.sig) (cl : d.view.Closed) (p : Partial d s g h F) (a : Binder) :
    Partial d (up s) (a::g) (onBinder (d.view.act ∘ s) a::h) (extend F) := by
  refine ⟨by rw [viewUp cl]; exact mapsNext sig p.typed a,p.policy.next rfl,?_⟩
  intro i b e c
  cases i with
  | zero =>
    rw [up,deltaHead p.policy.linear]
    exact .var (b := onBinder (d.view.act ∘ s) a) rfl
  | succ i =>
    rw [up,deltaSucc,extendInsert]
    exact weakenUse sig cl (p.images i b (by simpa using e) c) _

theorem spendSub (sig : Tidy d.sig) (cl : d.view.Closed) {t u} (j : Spends d g t u)
    (w : Partial d s g h F) (hi : Usage.Upper (resources d g) u) : Spends d h (run s t) (F u) := by
  have c : Carries d d {} {} s g h F (Usage.Paid (resources d g)) := by
    refine ⟨?_,w.policy.linear,w.policy.capture,?_,?_⟩
    · simpa only [SigMap.binderUnit,List.map_id] using w.typed
    · intro i b e n
      exact w.images i b e (n b (by
        rw [resources,List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]; exact e))
    · intro a i mem _
      rw [w.policy.globals _ _ mem,runGlobal]
      exact .global mem rfl
  simpa only [SigMap.actUnit,id_eq] using c.spends (Moves.unit sig cl) (fun _ _ => runGlobal _ _) j (avoidsNone t) hi.live

/-- An account stays when a type in the context is replaced by an equal one. -/
theorem changeUse (sig : Tidy d.sig) (cl : d.view.Closed) {g' : Ctx} {t u} (use : Spends d g t u)
    (len : g'.length = g.length) (w : ∀ (i : Nat) (b : Binder), g[i]? = some b → ∃ b' : Binder, g'[i]? = some b' ∧ b'.mode = b.mode ∧
      Join (lift (i+1) b'.ty) (lift (i+1) b.ty)) : Spends d g' t u := by
  have back : ∀ (i : Nat) (b : Binder), g'[i]? = some b → ∃ b' : Binder, g[i]? = some b' ∧ b'.mode = b.mode := by
    intro i b e
    have l := (List.getElem?_eq_some_iff.mp e).choose
    obtain ⟨b',x,y,_⟩ := w i _ (List.getElem?_eq_getElem (len ▸ l))
    rw [e] at x; cases x
    exact ⟨_,List.getElem?_eq_getElem (len ▸ l),y.symm⟩
  have c : Carries d d {} {} Expr.var g g' id (fun _ => True) := by
    refine ⟨?_,⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun a => a⟩,?_,?_,?_⟩
    · intro i b e
      rw [show d.view.act ∘ Expr.var = Expr.var from funext fun i => by simp [SigMap.act],idRun,id_eq]
      simp only [SigMap.binderUnit,List.map_id] at e
      obtain ⟨b',x,_,y⟩ := w i b e
      exact .conv (.var x) y
    · intro v k i z e
      by_cases l : i < g'.length
      · rw [resources,List.getElem?_append_left l] at e
        obtain ⟨b',x,y⟩ := back i z e
        rw [← y]
        exact k i b' (by rw [resources,List.getElem?_append_left (len ▸ l)]; exact x)
      · rw [resources,List.getElem?_append_right (by omega)] at e
        exact k i z (by rw [resources,List.getElem?_append_right (by omega),← len]; exact e)
    · intro i b e _
      obtain ⟨b',x,_⟩ := w i b e
      exact .var x
    · intro a i mem _
      rw [runGlobal,id_eq,← len]
      exact .global mem rfl
  simpa only [SigMap.actUnit,idRun,id_eq] using c.spends (Moves.unit sig cl) (fun _ _ => runGlobal _ _) use (avoidsNone t) Live.all

#print axioms Carries.spends
#print axioms spendSub
#print axioms changeUse
end
end Param
