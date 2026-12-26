import Yuta.Kernel.UK3.ArmCosts
import Yuta.Kernel.UK3.Reduction
namespace UK3
open UK2
open YutaUsage (D Q Mode Fits Rig rank)
namespace Usage

variable {d : Env} {g h : Ctx} {u v w z : Uses} {b : Binder}

abbrev Small (x y : Q) := rank x ≤ rank y ∧ (rank y ≤ 1 → x = y)
theorem smaller {x y a b} (h : Small x y) (k : Small a b) : Small (x+a) (y+b) := by
  revert h k; cases x <;> cases y <;> cases a <;> cases b <;> decide +revert
theorem scaled (x) {a b} (k : Small a b) : Small (x*a) (x*b) := by
  revert k; cases x <;> cases a <;> cases b <;> decide +revert

theorem self (u : Uses) : Within u u := fun _ _ => ⟨Nat.le_refl _,fun _ => rfl⟩
theorem trans (a : Within u v) (b : Within v w) : Within u w := by
  intro i c
  exact ⟨Nat.le_trans (a i c).1 (b i c).1,fun h => ((a i c).2 (Nat.le_trans (b i c).1 h)).trans ((b i c).2 h)⟩
theorem add (a : Within u v) (b : Within w z) : Within (plus u w) (plus v z) :=
  fun i c => smaller (a i c) (b i c)
theorem scale (x : D) (a : Within u v) : Within (times x u) (times x v) :=
  fun i c => scaled (x.get c) (a i c)
theorem down (a : Within u v) : Within (tail u) (tail v) := fun i => a (i+1)
theorem fits {m : Mode} (a : Within u v) (i) (k : Fits m (v i)) : Fits m (u i) := by
  intro c
  have hp : ∀ x y : Q, Small x y → rank (m.low.get c) ≤ rank y →
      rank y ≤ rank (m.weight.get c) → rank (m.low.get c) ≤ rank x := by
    intro x y
    match c with
    | 0 | 1 => cases m with
      | index | copied => cases x <;> cases y <;> decide
      | pass l => cases l <;> cases x <;> cases y <;> decide
  exact ⟨hp _ _ (a i c) (k c).1 (k c).2,Nat.le_trans (a i c).1 (k c).2⟩
theorem cap (a : Within u v) (k : Capture g v) : Capture g u := by
  intro i c f
  rcases k i c f with e|e
  · exact .inl e
  · exact .inr (((a i 0).2 (by rw [e]; decide)).trans e)
theorem pays {ms} (a : Within u v) (k : Pays ms v w) : Pays ms u w := by
  intro i c small
  have h := k i c small
  rw [(a i c).2 (by omega)]
  exact h

-- Only the logical upper bound is needed to rule out capture.
def Upper (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b →
  rank ((u i).get 0) ≤ rank (b.mode.weight.get 0)
theorem upperBudget (a : InBudget g u) : Upper g u := by
  intro i b e
  obtain ⟨p,rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact (a ⟨i,p⟩ 0).2
theorem Upper.lower (h : Upper g v) (e : Within u v) : Upper g u :=
  fun i b f => Nat.le_trans (e i 0).1 (h i b f)
theorem Upper.left (h : Upper g (plus u v)) : Upper g u := by
  intro i b f
  have le : ∀ x y : Q, rank x ≤ rank (x+y) := by intro x y; cases x <;> cases y <;> decide
  exact Nat.le_trans (le _ _) (h i b f)
theorem Upper.right (h : Upper g (plus u v)) : Upper g v := by rw [plusComm] at h; exact h.left
theorem Upper.arg {m : Mode} (h : Upper g (times m.weight u)) (c : m.consumes = true) : Upper g u := by
  intro i b f
  have le : ∀ x : Q, rank x ≤ rank (m.weight.get 0 * x) := by
    cases m with
    | index | copied => contradiction
    | pass k => cases k <;> intro x <;> cases x <;> decide
  exact Nat.le_trans (le _) (h i b f)
theorem Upper.arm {ms} (h : Upper g v) (p : Pays ms u v) : Upper g u := by
  intro i b f
  have h1 := h i b f
  by_cases l : rank ((v i).get 0) ≤ 1
  · have a := p i 0 l; omega
  · have le : ∀ x : Q, rank x ≤ 2 := by intro x; cases x <;> decide
    have := le ((u i).get 0)
    omega

theorem Upper.bind (h : Upper g (tail u)) (f : Fits b.mode (u 0)) : Upper (b::g) u := by
  intro i z e
  cases i with
  | zero => simp at e; subst z; exact (f 0).2
  | succ i => exact h i z e

theorem Upper.reusable (h : Upper g (times b.mode.weight u)) (he : b.mode.weight.get 0 = .many) :
    Capture g u := by
  intro i c f
  have le := h i c f
  change rank (b.mode.weight.get 0 * (u i).get 0) ≤ _ at le
  rw [he] at le
  revert le
  cases (u i).get 0 <;> cases c.mode.weight.get 0 <;> decide

/-- The resources that are not type-only. -/
def Paid (frame : Ctx) (i : Nat) := ∀ b, frame[i]? = some b → b.mode.consumes = true

theorem Upper.live (h : Upper g u) : Live (Paid g) u := by
  intro i n b e
  have k := h i b e
  cases m : b.mode with
  | pass => rfl
  | index | copied =>
    rw [m] at k
    revert k n
    cases (u i).get 0 <;> decide

-- At a type-only variable we need a typed image but no resource derivation.
structure Partial (d : Env) (s : Sub) (g h : Ctx) (F : Uses → Uses) : Prop where
  typed : Maps d s g h
  policy : Policy d g h F
  images : ∀ i b, g[i]? = some b → b.mode.consumes = true → Spends d h (s i) (F (delta i))

variable {s : Sub} {F : Uses → Uses}
theorem Partial.next (sig : Signature d) (p : Partial d s g h F) (a : Binder) :
    Partial d (up s) (a::g) (onBinder s a::h) (extend F) := by
  refine ⟨mapsNext sig p.typed a,p.policy.next s a,?_⟩
  intro i b e c
  cases i with
  | zero =>
    rw [up,deltaHead p.policy.linear]
    exact .var (b := onBinder s a) rfl
  | succ i =>
    rw [up,deltaSucc,extendInsert]
    exact weakenUse sig (p.images i b (by simpa using e) c) _

theorem partialMove (sig : Signature d) {t} (j : Spends d g t u)
    (w : Partial d s g h F) (hi : Upper (resources d g) u) : Spends d h (run s t) (F u) := by
  have c : Carries d d {} s g h F (Paid (resources d g)) := by
    refine ⟨?_,w.policy.linear,w.policy.capture,?_,?_⟩
    · simpa only [SigMap.binderUnit,List.map_id] using w.typed
    · intro i b e n
      exact w.images i b e (n b (by
        rw [resources,List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]; exact e))
    · intro a i mem _
      rw [w.policy.globals _ _ mem]
      exact .global mem rfl
  simpa only [SigMap.actUnit,id_eq] using c.spends (Sends.unit sig) sig j (avoidsNone t) hi.live

def replaceTop (x u : Uses) := plus (times (u 0) x) (tail u)
theorem replaceLinear (x) : Linear (replaceTop x) where
  empty := by funext i; change 0 * x i + 0 = (0:D); rw [Rig.zm,Rig.za]
  add := by
    intro u v; funext i
    change (u 0 + v 0) * x i + (u (i+1) + v (i+1)) = _
    rw [Rig.mc,Rig.dist,Rig.mc (x i),Rig.mc (x i),Rig.aa,← Rig.aa (v 0 * x i),
      Rig.ac (v 0 * x i),Rig.aa,← Rig.aa]
    rfl
  scale := by
    intro a u; funext i
    change (a * u 0) * x i + a * u (i+1) = a * (u 0 * x i + u (i+1))
    rw [Rig.ma,Rig.dist]
  arms := by
    intro J ms u v k i c
    have e := ((k 0 c).scale ((x i).get c)).add (k (i+1) c)
    simp only [Rig.mc ((x i).get c)] at e
    exact e

theorem replaceInsert (x u) : replaceTop x (insert u) = u := by
  funext i; change 0 * x i + u i = _; rw [Rig.zm,Rig.za]
theorem replaceFirst (x) : replaceTop x (delta 0) = x := by
  funext i; change 1 * x i + 0 = _
  rw [Rig.om,Rig.ac,Rig.za]

theorem plugOne {x} (ty : Judges d g x b.ty)
    (paid : b.mode.consumes = true → Spends d g x u)
    (hi : Upper (resources d g) (times b.mode.weight u)) :
    Partial d (plug [x]) (b::g) g (replaceTop u) := by
  refine ⟨?_,⟨replaceLinear u,?_,?_⟩,?_⟩
  · intro i z e
    cases i with
    | zero => simp at e; subst z; erw [skipLift [x] 0,lift_zero]; exact ty
    | succ i => erw [skipLift [x] (i+1)]; exact .var (i := i) e
  · intro e i _
    rw [List.length_cons,Nat.succ_add,deltaSucc,replaceInsert]
  · intro v cap i z e
    rcases cap (i+1) z e with ok|skip
    · exact .inl ok
    change _ ∨ (v 0).get 0 * (u i).get 0 + (v (i+1)).get 0 = 0
    rw [skip,Rig.ac,Rig.za]
    rcases cap 0 b rfl with m|off
    · exact (hi.reusable m i z e).imp_right (fun h => by rw [h,Rig.mc,Rig.zm])
    · exact .inr (by rw [off,Rig.zm])
  · intro i z e c
    cases i with
    | zero => simp at e; subst z; rw [replaceFirst]; exact paid c
    | succ i => rw [deltaSucc,replaceInsert]; exact .var (i := i) e

theorem weight {m : Mode} {x} (a : Fits m x) (u) : Within (times x u) (times m.weight u) := by
  intro i c
  change Small (x.get c * (u i).get c) (m.weight.get c * (u i).get c)
  rw [Rig.mc,Rig.mc (m.weight.get c)]
  apply scaled
  refine ⟨(a c).2,?_⟩
  have h := a c
  revert h
  match c with
  | 0 | 1 =>
    cases m with
    | index | copied => first | cases x.get 0 <;> decide | cases x.get 1 <;> decide
    | pass l => cases l <;> first | cases x.get 0 <;> decide | cases x.get 1 <;> decide

theorem changeType (sig : Signature d) {m A B t} (eq : Join A B)
    (use : Spends d (⟨m,A⟩::g) t u) : Spends d (⟨m,B⟩::g) t u := by
  have w : Assignment d Expr.var (⟨m,A⟩::g) (⟨m,B⟩::g) id := by
    refine ⟨?_,⟨⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun a => a⟩,fun _ _ _ => rfl,?_⟩,?_⟩
    · intro i z e
      rw [idRun,id_eq]
      cases i with
      | zero =>
        simp at e; subst z
        exact .conv (.var (b := ⟨m,B⟩) rfl) (.joined (eq.symm.map (lift 1) (fun h => h.shifted 1)))
      | succ i => exact .var e
    · intro v k i z e
      cases i with
      | zero => simp [resources] at e; subst z; exact k 0 ⟨m,A⟩ rfl
      | succ i => exact k (i+1) z e
    · intro i z e
      cases i with
      | zero => exact .var (b := ⟨m,B⟩) rfl
      | succ i => exact .var e
  simpa only [idRun,id_eq] using spendSub sig use w

theorem changeTwo (sig : Signature d) {m n A B C E t} (eq : Join A B) (eq' : Join C E)
    (use : Spends d (⟨n,C⟩::⟨m,A⟩::g) t u) : Spends d (⟨n,E⟩::⟨m,B⟩::g) t u := by
  have w : Assignment d Expr.var (⟨n,C⟩::⟨m,A⟩::g) (⟨n,E⟩::⟨m,B⟩::g) id := by
    refine ⟨?_,⟨⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun a => a⟩,fun _ _ _ => rfl,?_⟩,?_⟩
    · intro i z e
      rw [idRun,id_eq]
      match i with
      | 0 =>
        simp at e; subst z
        exact .conv (.var (b := ⟨n,E⟩) rfl) (.joined (eq'.symm.map (lift 1) (fun h => h.shifted 1)))
      | 1 =>
        simp at e; subst z
        exact .conv (.var (b := ⟨m,B⟩) rfl) (.joined (eq.symm.map (lift 2) (fun h => h.shifted 2)))
      | i+2 => exact .var e
    · intro v k i z e
      match i with
      | 0 => simp [resources] at e; subst z; exact k 0 ⟨n,C⟩ rfl
      | 1 => simp [resources] at e; subst z; exact k 1 ⟨m,A⟩ rfl
      | i+2 => exact k (i+2) z e
    · intro i z e
      match i with
      | 0 => exact .var (b := ⟨n,E⟩) rfl
      | 1 => exact .var (b := ⟨m,B⟩) rfl
      | i+2 => exact .var e
  simpa only [idRun,id_eq] using spendSub sig use w

/-- The bills of the arms after a step: the same slots, each using less. -/
inductive Lighter : Bills → Bills → Prop where
  | nil : Lighter [] []
  | cons {ms : List Mode} {a b : Uses} {ps qs : Bills} : Within a b → Lighter ps qs →
      Lighter ((ms,a)::ps) ((ms,b)::qs)

theorem Lighter.back {ps qs} (h : Lighter ps qs) {p} (m : p ∈ ps) :
    ∃ u, (p.1,u) ∈ qs ∧ Within p.2 u := by
  induction h with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self ..,a⟩
    · obtain ⟨u,m,w⟩ := ih m; exact ⟨u,List.mem_cons_of_mem _ m,w⟩
theorem Lighter.forth {ps qs} (h : Lighter ps qs) {q} (m : q ∈ qs) :
    ∃ v, (q.1,v) ∈ ps ∧ Within v q.2 := by
  induction h with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self ..,a⟩
    · obtain ⟨u,m,w⟩ := ih m; exact ⟨u,List.mem_cons_of_mem _ m,w⟩

/-- A step in an arm leaves the total of the elimination as it was. -/
theorem Lighter.bill {ps qs k} (h : Lighter ps qs) (b : Bill qs k) : Bill ps k := by
  intro i c
  refine ⟨fun ⟨p,m⟩ => ?_,fun one => ?_⟩
  · obtain ⟨u,m,w⟩ := h.back m
    exact pays w (b.pays m) i c
  · obtain ⟨⟨q,m⟩,e⟩ := (b i c).2 one
    obtain ⟨v,m,w⟩ := h.forth m
    refine ⟨⟨_,m⟩,?_⟩
    simp only at e ⊢
    rw [(w i c).2 (by rw [e]; decide),e]

def Reduced (d : Env) (g : Ctx) (t : Expr) (u : Uses) :=
  ∃ v, Spends d g t v ∧ Within v u

theorem beta (sig : Signature d) {x t k m A l c B U Y}
    (fn : Judges d g (.lam k m A t) U) (view : View U (.pi l c B Y))
    (arg : Judges d g x B)
    (body : Spends d g (.lam k m A t) u) (xs : Actuals d g [c] [x] v)
    (hi : Upper (resources d g) (plus u v)) : Reduced d g (UK2.subst [x] t) (plus u v) := by
  obtain ⟨_,_,p⟩ := fn.shape
  obtain ⟨rfl,rfl,e,_⟩ := (p.trans view.meaning).pi
  cases body with
  | lam tUse close _ =>
    cases xs with
    | cons xUse rest =>
      cases rest
      rw [plusZero] at hi ⊢
      have a := plugOne (b := ⟨m,A⟩) (arg.cast e.symm) xUse hi.right
      have z := partialMove sig tUse a (hi.left.bind close)
      rw [runPlug] at z
      refine ⟨_,z,?_⟩
      rw [plusComm]
      exact add (weight close _) (self _)

theorem pair (sig : Signature d) {x y t S U m n A B}
    (subj : Judges d g (.pack S x y) U) (view : View U (.sigma m n A B))
    (vals : Spends d g (.pack S x y) u)
    (body : Spends d (⟨n,B⟩::⟨m,A⟩::g) t v)
    (c1 : Fits m (v 1)) (c0 : Fits n (v 0))
    (hi : Upper (resources d g) (plus u (tail (tail v)))) :
    Reduced d g (UK2.subst [y,x] t) (plus u (tail (tail v))) := by
  obtain ⟨_,_,_,_,z,args,p⟩ := subj.shape
  have want := p.trans view.meaning
  obtain ⟨rfl,rfl,e,r⟩ := (want.symm.trans z).sigma
  cases args with
  | cons a rest =>
    cases rest with
    | cons h _ =>
      rw [runEmpty,id_eq] at a
      cases vals with
      | pack vis pays =>
        obtain ⟨rfl,rfl,_,_⟩ := (want.symm.trans vis.meaning).sigma
        cases pays with
        | @cons _ _ wx _ _ _ _ px more =>
          cases more with
          | @cons _ _ wy _ _ _ _ py endArgs =>
            cases endArgs
            rw [plusZero] at hi ⊢
            have ax := plugOne (b := ⟨m,A⟩) (a.cast e.symm) px hi.left.left
            have ay := plugOne (b := ⟨n,UK2.subst [x] B⟩) (h.cast (r.symm.plugBoth _)) py hi.left.right
            have h1 := partialMove sig body (ax.next sig ⟨n,B⟩) ((hi.right.bind c1).bind c0)
            have h2 : Upper (resources d g) (replaceTop wx (tail v)) := by
              have upper : Upper (resources d g) (plus (times m.weight wx) (tail (tail v))) := by
                rw [plusAssoc,plusLeft] at hi
                exact hi.right
              exact upper.lower (add (weight c1 _) (self _))
            rw [onBinder,runPlug] at h1
            have h3 := partialMove sig h1 ay (h2.bind c0)
            rw [runPlug,openOne] at h3
            refine ⟨_,h3,?_⟩
            rw [plusAssoc,plusLeft]
            exact add (weight c0 _) (add (weight c1 _) (self _))

theorem Reduced.weaken {t} (p : Reduced d g t u) (h : Within u v) : Reduced d g t v := by
  obtain ⟨_,x,k⟩ := p
  exact ⟨_,x,trans k h⟩

theorem parallelFrom (sc : d.scoped = true) (names : UniqueNames d.globals) {t a t'} (j : Judges d g t a)
    (p : Par t t') (use : Spends d g t u) (hi : Upper (resources d g) u) :
    Reduced d g t' u := by
  have sig := signature sc
  induction j using Judges.rec
    (motive_2 := fun g _ bs xs _ => ∀ {ys u}, Pars xs ys → Actuals d g (bs.map Binder.mode) xs u →
      Upper (resources d g) u → ∃ v, Actuals d g (bs.map Binder.mode) ys v ∧ Within v u)
    (motive_3 := fun g key _ cs _ => ∀ {ds u}, CasePar cs ds → Alternatives d g key cs u →
      (∀ p ∈ u, Upper (resources d g) p.2) → ∃ v, Alternatives d g key ds v ∧ Lighter v u) generalizing u t' with
  | var | global | univ => cases p; exact ⟨_,use,self _⟩
  | pi => cases use; cases p; exact ⟨_,.pi,self _⟩
  | sigma => cases use; cases p; exact ⟨_,.sigma,self _⟩
  | fam => cases use; cases p; exact ⟨_,.fam,self _⟩
  | conv _ _ ih => exact ih p use hi
  | lam _ _ _ ih =>
    cases use with
    | lam body close capture =>
      cases p with
      | lam a t =>
        obtain ⟨_,cur,h⟩ := ih t body (hi.bind close)
        exact ⟨_,.lam (changeType sig a.join cur) (fits h 0 close)
          (fun e => cap (down h) (capture e)),down h⟩
  | app fn view args l r =>
    cases use with
    | app other alternate fUse paid =>
      obtain ⟨_,eq,_,_⟩ := (view.meaning.symm.trans ((uniqueByNames names fn other).trans alternate.meaning)).pi
      cases eq
      cases p with
      | app f x =>
        obtain ⟨_,fn',hf⟩ := l f fUse hi.left
        obtain ⟨_,args',hx⟩ := r (.cons x .nil) paid hi.right
        exact ⟨_,.app (parallelType sc fn f) view fn' args',add hf hx⟩
      | beta t x =>
        obtain ⟨_,fn',hf⟩ := l (.lam (.same _) t) fUse hi.left
        obtain ⟨_,args',hx⟩ := r (.cons x .nil) paid hi.right
        cases args with
        | cons arg _ =>
          rw [runEmpty,id_eq] at arg
          exact (beta sig (parallelType sc fn (.lam (.same _) t)) view (parallelType sc arg x)
            fn' args' (hi.lower (add hf hx))).weaken (add hf hx)
  | pack _ view _ _ r =>
    cases use with
    | pack other paid =>
      obtain ⟨rfl,rfl,_,_⟩ := (view.meaning.symm.trans other.meaning).sigma
      cases p with
      | pack s x y =>
        obtain ⟨_,args',h⟩ := r (.cons x (.cons y .nil)) paid hi
        exact ⟨_,.pack (.joined (s.join.symm.trans view.meaning)) args',h⟩
  | split subj view _ _ l _ r =>
    cases use with
    | split other alternate val body close1 close0 =>
      obtain ⟨rfl,rfl,e,f⟩ := (alternate.meaning.symm.trans
        ((uniqueByNames names other subj).trans view.meaning)).sigma
      have cur := changeTwo sig e f body
      cases p with
      | split x _ z =>
        obtain ⟨_,val',h⟩ := l x val hi.left
        obtain ⟨_,body',k⟩ := r z cur ((hi.right.bind close1).bind close0)
        exact ⟨_,.split (parallelType sc subj x) view val' body' (fits k 1 close1) (fits k 0 close0),
          add h (down (down k))⟩
      | pair z x y =>
        obtain ⟨_,val',h⟩ := l (.pack (.same _) x y) val hi.left
        obtain ⟨_,body',k⟩ := r z cur ((hi.right.bind close1).bind close0)
        have bound := add h (down (down k))
        exact (pair sig (parallelType sc subj (.pack (.same _) x y)) view val' body'
          (fits k 1 close1) (fits k 0 close0) (hi.lower bound)).weaken bound
  | intro f tag _ r =>
    cases use with
    | intro other row paid =>
      rw [f] at other; cases other
      rw [tag] at row; cases row
      cases p with
      | intro xs =>
        obtain ⟨_,args',h⟩ := r xs paid hi
        exact ⟨_,.intro f tag args',h⟩
  | elim f routes arms motive subj view methods _ l r =>
    cases use with
    | elim other _ _ val choices bill =>
      rw [f] at other; cases other
      cases p with
      | elim a b x =>
        obtain ⟨_,val',h⟩ := l x val hi.left
        obtain ⟨_,alt,light⟩ := r (zipPar b _ _) choices fun _ m => hi.right.arm (bill.pays m)
        exact ⟨_,.elim f routes (b.size.symm.trans arms) val' alt (light.bill bill),add h (self _)⟩
      | iota a b xs arm path _ =>
        obtain ⟨_,val',h⟩ := l (.intro xs) val hi.left
        obtain ⟨_,alt,light⟩ := r (zipPar b _ _) choices fun _ m => hi.right.arm (bill.pays m)
        have ty := parallelType sc (.elim f routes arms motive subj view methods) (.elim a b (.intro xs))
        obtain ⟨_,out,bound⟩ := armCosts sc ty (.elim f routes (b.size.symm.trans arms) val' alt (light.bill bill)) arm path
        exact ⟨_,out,trans bound (add h (self _))⟩
  | nil =>
    rename_i _ _ par a _
    cases a; cases par; exact ⟨_,.nil,self _⟩
  | @cons _ _ _ _ _ b _ _ head tail =>
    rename_i _ _ par a upper
    cases par with
    | cons x xs =>
      cases a with
      | cons paid rest =>
        obtain ⟨_,rest',h⟩ := tail xs rest upper.right
        by_cases c : b.mode.consumes = true
        · obtain ⟨_,v,k⟩ := head x (paid c) (upper.left.arg c)
          exact ⟨_,.cons (fun _ => v) rest',add (scale _ k) h⟩
        · exact ⟨_,.cons (fun e => False.elim (c e)) rest',add (self _) h⟩
  | empty => rename_i _ _ par a _; cases par; cases a; exact ⟨_,.empty,.nil⟩
  | branch _ _ _ l r =>
    rename_i _ _ par a upper
    cases par with
    | cons x xs =>
      cases a with
      | branch scope paid rest =>
        obtain ⟨_,pay',h⟩ := l x paid (upper _ (List.mem_cons_self ..))
        obtain ⟨_,rest',k⟩ := r xs rest fun _ m => upper _ (List.mem_cons_of_mem _ m)
        exact ⟨_,.branch scope pay' rest',.cons h k⟩

theorem parallel (ok : d.audit true = .ok ()) {t a t'} (j : Judges d g t a)
    (p : Par t t') (use : Spends d g t u) (hi : Upper (resources d g) u) :
    Reduced d g t' u :=
  parallelFrom (Env.auditScoped ok) (auditNames ok) j p use hi

theorem multiFrom (sc : d.scoped = true) (names : UniqueNames d.globals) {t a t'} (j : Judges d g t a)
    (p : Star t t') (use : Spends d g t u) (hi : Upper (resources d g) u) :
    Reduced d g t' u := by
  induction p generalizing u with
  | refl => exact ⟨_,use,self _⟩
  | cons l _ ih =>
    obtain ⟨_,s,h⟩ := parallelFrom sc names j l use hi
    exact (ih (parallelType sc j l) s (hi.lower h)).weaken h

theorem multi (ok : d.audit true = .ok ()) {t a t'} (j : Judges d g t a)
    (p : Star t t') (use : Spends d g t u) (hi : Upper (resources d g) u) :
    Reduced d g t' u :=
  multiFrom (Env.auditScoped ok) (auditNames ok) j p use hi

end Usage

-- Every finite reduction independently admits a valid terminal account.
-- The checker is never called on the intermediate or terminal terms.
theorem multiSafety {q : Request} {d t t'} (ok : q.check d t = .ok ()) (p : Star t t') :
    Judges d q.ctx t' q.expected ∧ ∃ before after,
      q.measure d t true = .ok before ∧ Spends d q.ctx t' after ∧ Within after before ∧
      InBudget (resources d q.ctx) after := by
  obtain ⟨pre,measured,budget⟩ := inventory ok
  refine ⟨checkedMulti ok p,pre,?_⟩
  have original := measured
  unfold Request.measure Request.measureAt at measured
  simp only [bindOK,pureOK] at measured
  obtain ⟨_,_,_,chk,_,_,rfl⟩ := measured
  have form := (accepted ok).1
  unfold Request.form at form
  rw [bindOK] at form
  obtain ⟨_,audit,_⟩ := form
  obtain ⟨v,use,bound⟩ := Usage.multi audit (checkedType ok) p (counts d _ chk)
    (Usage.upperBudget budget)
  exact ⟨v,original,use,bound,bound.budget budget⟩

theorem normSafety {q : Request} {d t t' n} (ok : q.check d t = .ok ()) (p : computeAt n t = .ok t') :
    Judges d q.ctx t' q.expected ∧ ∃ before after,
      q.measure d t true = .ok before ∧ Spends d q.ctx t' after ∧ Within after before ∧
      InBudget (resources d q.ctx) after := multiSafety ok (Compute.star p)

#print axioms multiSafety
#print axioms normSafety

end UK3
