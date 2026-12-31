import Yuta.Kernel.ResourceSteps
import research.GlobalSubstitution
import research.TypedReduction
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Mode Fits Rig rank)
theorem Judges.elimInfo {d g key p m bs x A}
    (ty : Judges d g (.elim key p m bs x) A) :
    ∃ f a, Elimination d g key p m bs f ∧ Judges d g x a := by
  generalize eq : Expr.elim key p m bs x = t at ty
  induction ty using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | conv _ _ ih => exact ih eq
  | elim f r l h s _ b _ _ _ => cases eq; exact ⟨_,_,⟨f,r,l,⟨_,h⟩,b⟩,s⟩
  | _ => first | trivial | contradiction

theorem armCosts {d g key p m bs j xs u bits arm A} (ok : d.scoped = true)
    (ty : Judges d g (.elim key p m bs (.intro key j xs)) A)
    (use : Spends d g (.elim key p m bs (.intro key j xs)) u)
    (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    ∃ v, Spends d g (apps arm (inputs key p m bs xs bits)) v ∧ Within v u := by
  obtain ⟨_,_,el,subj⟩ := ty.elimInfo
  obtain ⟨_,_,found,tag,args,_⟩ := subj.shape
  rw [el.found] at found; cases found
  cases use with
  | elim f _ _ h arms bill =>
    rw [el.found] at f; cases f
    cases h with
    | intro fi t src =>
      rw [el.found] at fi; cases fi
      rw [tag] at t; cases t
      exact payBranch (rowScopes ok) el tag args src arms bill a r
#print axioms armCosts

namespace Usage

variable {d : Env} {g h : Ctx} {u v w z : Uses} {b : Binder}

-- At a type-only variable we need a typed image but no resource derivation.
structure Partial (d : Env) (s : Sub) (g h : Ctx) (F : Uses → Uses) : Prop where
  typed : Maps d s g h
  policy : Policy d.globals (·.binding) g h F
  images : ∀ i b, g[i]? = some b → b.mode.consumes = true → Spends d h (s i) (F (delta i))

variable {s : Sub} {F : Uses → Uses}
theorem Partial.next (sig : Signature d) (p : Partial d s g h F) (a : Binder) :
    Partial d (up s) (a::g) (onBinder s a::h) (extend F) := by
  refine ⟨mapsNext sig p.typed a,p.policy.next rfl,?_⟩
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

theorem plugOne {x} (ty : Judges d g x b.ty)
    (paid : b.mode.consumes = true → Spends d g x u)
    (hi : Upper (resources d g) (times b.mode.weight u)) :
    Partial d (plug [x]) (b::g) g (replaceTop u) := by
  refine ⟨?_,.replace hi,?_⟩
  · intro i z e
    cases i with
    | zero => simp at e; subst z; erw [skipLift [x] 0,lift_zero]; exact ty
    | succ i => erw [skipLift [x] (i+1)]; exact .var (i := i) e
  · intro i z e c
    cases i with
    | zero => simp at e; subst z; rw [replaceFirst]; exact paid c
    | succ i => rw [deltaSucc,replaceInsert]; exact .var (i := i) e

theorem changeType (sig : Signature d) {m A B t} (eq : Join A B)
    (use : Spends d (⟨m,A⟩::g) t u) : Spends d (⟨m,B⟩::g) t u := by
  have w : Assignment d Expr.var (⟨m,A⟩::g) (⟨m,B⟩::g) id := by
    refine ⟨?_,⟨Yuta.Typing.idLinear,fun _ _ _ => rfl,?_⟩,?_⟩
    · intro i z e
      rw [idRun,id_eq]
      cases i with
      | zero =>
        simp at e; subst z
        exact .conv (.var (b := ⟨m,B⟩) rfl) (eq.symm.map (lift 1) (fun h => h.shifted 1))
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
    refine ⟨?_,⟨Yuta.Typing.idLinear,fun _ _ _ => rfl,?_⟩,?_⟩
    · intro i z e
      rw [idRun,id_eq]
      match i with
      | 0 =>
        simp at e; subst z
        exact .conv (.var (b := ⟨n,E⟩) rfl) (eq'.symm.map (lift 1) (fun h => h.shifted 1))
      | 1 =>
        simp at e; subst z
        exact .conv (.var (b := ⟨m,B⟩) rfl) (eq.symm.map (lift 2) (fun h => h.shifted 2))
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

def Reduced (d : Env) (g : Ctx) (t : Expr) (u : Uses) :=
  ∃ v, Spends d g t v ∧ Within v u

theorem beta (sig : Signature d) {x t k m A l c B U Y}
    (fn : Judges d g (.lam k m A t) U) (view : Join U (.pi l c B Y))
    (arg : Judges d g x B)
    (body : Spends d g (.lam k m A t) u) (xs : Actuals d g [c] [x] v)
    (hi : Upper (resources d g) (plus u v)) : Reduced d g (Yuta.Term.subst [x] t) (plus u v) := by
  obtain ⟨_,_,_,p⟩ := fn.shape
  obtain ⟨rfl,rfl,e,_⟩ := (p.trans view).pi
  cases body with
  | lam tUse close _ =>
    cases xs with
    | cons xUse rest =>
      cases rest
      rw [plusZero] at hi ⊢
      have a := plugOne (b := ⟨m,A⟩) (arg.conv e.symm) xUse hi.right
      have z := partialMove sig tUse a (hi.left.bind close)
      rw [runPlug] at z
      refine ⟨_,z,?_⟩
      rw [plusComm]
      exact add (weight close _) (self _)

theorem pair (sig : Signature d) {x y t S U m n A B}
    (subj : Judges d g (.pack S x y) U) (view : Join U (.sigma m n A B))
    (vals : Spends d g (.pack S x y) u)
    (body : Spends d (⟨n,B⟩::⟨m,A⟩::g) t v)
    (c1 : Fits m (v 1)) (c0 : Fits n (v 0))
    (hi : Upper (resources d g) (plus u (tail (tail v)))) :
    Reduced d g (Yuta.Term.subst [y,x] t) (plus u (tail (tail v))) := by
  obtain ⟨_,_,_,_,_,z,args,p⟩ := subj.shape
  have want := p.trans view
  obtain ⟨rfl,rfl,e,r⟩ := (want.symm.trans z).sigma
  cases args with
  | cons a rest =>
    cases rest with
    | cons h _ =>
      rw [runEmpty,id_eq] at a
      cases vals with
      | pack vis pays =>
        obtain ⟨rfl,rfl,_,_⟩ := (want.symm.trans vis).sigma
        cases pays with
        | @cons _ _ wx _ _ _ _ px more =>
          cases more with
          | @cons _ _ wy _ _ _ _ py endArgs =>
            cases endArgs
            rw [plusZero] at hi ⊢
            have ax := plugOne (b := ⟨m,A⟩) (a.conv e.symm) px hi.left.left
            have ay := plugOne (b := ⟨n,Yuta.Term.subst [x] B⟩) (h.conv (r.symm.plugBoth _)) py hi.left.right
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
      obtain ⟨_,eq,_,_⟩ := (view.symm.trans ((uniqueByNames names fn other).trans alternate)).pi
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
      obtain ⟨rfl,rfl,_,_⟩ := (view.symm.trans other).sigma
      cases p with
      | pack s x y =>
        obtain ⟨_,args',h⟩ := r (.cons x (.cons y .nil)) paid hi
        exact ⟨_,.pack (s.join.symm.trans view) args',h⟩
  | split subj view _ _ l _ r =>
    cases use with
    | split other alternate val body close1 close0 =>
      obtain ⟨rfl,rfl,e,f⟩ := (alternate.symm.trans
        ((uniqueByNames names other subj).trans view)).sigma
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
  have audit := checkedAudit ok
  obtain ⟨v,use,bound⟩ := Usage.multi audit (checkedType ok) p (counts d _ chk)
    (Usage.upperBudget budget)
  exact ⟨v,original,use,bound,bound.budget budget⟩

theorem normSafety {q : Request} {d t t' n} (ok : q.check d t = .ok ()) (p : computeAt n t = .ok t') :
    Judges d q.ctx t' q.expected ∧ ∃ before after,
      q.measure d t true = .ok before ∧ Spends d q.ctx t' after ∧ Within after before ∧
      InBudget (resources d q.ctx) after := multiSafety ok (Compute.star p)

#print axioms multiSafety
#print axioms normSafety

end Yuta.Metatheory
