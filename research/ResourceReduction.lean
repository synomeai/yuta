import Yuta.Kernel.FamilyReduction
import Yuta.Kernel.ResourceSteps
import research.GlobalSubstitution
import research.TypedReduction

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Grant Fits Rig rank)
theorem _root_.Yuta.Typing.TypesWith.elimInfo {d g key p m bs x A}
    (ty : TypesWith Listed (asSig d) g (.elim key p m bs x) A) :
    ∃ f a, Elimination d g key p m bs f ∧ TypesWith Listed (asSig d) g x a := by
  obtain ⟨_,_,_,f,r,l,h,s,b,_⟩ := ty.shape
  exact ⟨_,_,⟨f,r,l,⟨_,h⟩,b⟩,s⟩

theorem armCosts {d g key p m bs j xs u bits arm A} (ok : d.scoped = true)
    (ty : TypesWith Listed (asSig d) g (.elim key p m bs (.intro key j xs)) A)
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

theorem plugOne {x} (ty : TypesWith Listed (asSig d) g x b.ty)
    (paid : b.mode.consumes = true → Spends d g x u)
    (hi : Upper (resources d g) (times b.mode.weight u)) :
    Partial d (plug [x]) (b::g) g (replaceTop u) := by
  refine ⟨Yuta.Typing.Maps.single ty,.replace hi,?_⟩
  · intro i z e c
    cases i with
    | zero => simp at e; subst z; rw [replaceFirst]; exact paid c
    | succ i => rw [deltaSucc,replaceInsert]; exact .var (i := i) e

theorem retypeUse (sig : Signature d) (w : Yuta.Typing.Retypes g h)
    (len : h.length = g.length) {t} (use : Spends d g t u) : Spends d h t u := by
  have a : Assignment d Expr.var g h id := by
    refine ⟨w.listedMaps,w.policy len _ _,?_⟩
    intro i b e
    obtain ⟨_,x,_⟩ := w i b e
    exact .var x
  simpa only [idRun,id_eq] using spendSub sig use a

theorem changeType (sig : Signature d) {m A B t} (eq : Join A B)
    (use : Spends d (⟨m,A⟩::g) t u) : Spends d (⟨m,B⟩::g) t u :=
  retypeUse sig (.cons .refl eq) rfl use

theorem changeTwo (sig : Signature d) {m n A B C E t} (eq : Join A B) (eq' : Join C E)
    (use : Spends d (⟨n,C⟩::⟨m,A⟩::g) t u) : Spends d (⟨n,E⟩::⟨m,B⟩::g) t u :=
  retypeUse sig (.cons (.cons .refl eq) eq') rfl use

def Reduced (d : Env) (g : Ctx) (t : Expr) (u : Uses) :=
  ∃ v, Spends d g t v ∧ Within v u

theorem beta (sig : Signature d) {x t k m A l c B U Y}
    (fn : TypesWith Listed (asSig d) g (.lam k m A t) U) (view : Join U (.pi l c B Y))
    (arg : TypesWith Listed (asSig d) g x B)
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
    (subj : TypesWith Listed (asSig d) g (.pack S x y) U) (view : Join U (.sigma m n A B))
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

open Yuta.Typing (flat flatAct)
open Yuta.Typing.Ordered (AgreeGlobals judges_eq_iff agreeOfUnique found sourceFamily scopeZero listed)

theorem flatResources (d : Env) (g : Ctx) :
    Yuta.Typing.frame (asSig d) g = resources d g := by
  simp only [Yuta.Typing.frame,Yuta.Typing.resources,resources,flat,asSig,List.map_map]
  rfl

/-- Membership and lookup need only agree on the types of homonyms. -/
theorem toFlat (ok : AgreeGlobals d) {t} (j : Spends d g t u) :
    Yuta.Typing.Spends (flat (asSig d)) g t u := by
  induction j using Spends.rec
    (motive_2 := fun g ms xs u _ => Yuta.Typing.Actuals (flat (asSig d)) g ms xs u)
    (motive_3 := fun g key cs u _ => Yuta.Typing.Alternatives (flat (asSig d)) g 0 key cs u) with
  | var e => exact .var e
  | @global e i g key mem eq =>
    refine .global (e := ⟨Yuta.Typing.Ordered.asConst e,none⟩) ?_ eq
    rw [List.mem_zipIdx_iff_getElem?] at mem ⊢
    simp [flat,asSig,mem]
  | univ => exact .univ
  | pi => exact .pi
  | sigma => exact .sigma
  | fam => exact .fam
  | lam _ c k h => exact .lam (by rw [flatAct]; exact h) c (by rw [← flatResources] at k; exact k)
  | app j v _ _ f x => exact .app (by rw [flatAct]; rw [judges_eq_iff.mpr ok] at j; exact j) v f x
  | pack v _ xs => exact .pack (by rw [flatAct]; exact v) xs
  | split j v _ _ c b x t =>
    exact .split (by rw [flatAct]; rw [judges_eq_iff.mpr ok] at j; exact j) v x t c b
  | intro h tag _ xs => exact .intro (found h) tag xs
  | elim h r a _ _ bill x bs => exact .elim (found h) r a x bs bill
  | nil => exact .nil
  | cons _ _ x xs => exact .cons x xs
  | empty => exact .empty
  | branch h _ _ x xs => exact .branch (scopeZero.mp h) x xs

/-- Every selected declaration is listed, even without agreement. -/
theorem ofFlat {t} (j : Yuta.Typing.Spends (flat (asSig d)) g t u) : Spends d g t u := by
  induction j using Yuta.Typing.Spends.rec
    (motive_2 := fun g ms xs u _ => Actuals d g ms xs u)
    (motive_3 := fun g n key cs u _ => n = 0 → Alternatives d g key cs u) with
  | var e => exact .var e
  | global mem eq =>
    rw [List.mem_zipIdx_iff_getElem?] at mem
    simp only [flat,asSig,List.getElem?_map,Option.map_map] at mem
    obtain ⟨e,h,rfl⟩ := Option.map_eq_some_iff.mp mem
    exact .global (List.mem_zipIdx_iff_getElem?.mpr h) eq
  | univ => exact .univ
  | pi => exact .pi
  | sigma => exact .sigma
  | fam => exact .fam
  | lam _ c k h => rw [flatAct] at h; exact .lam h c (by rw [← flatResources]; exact k)
  | app j v _ _ f x => rw [flatAct] at j; exact .app (listed j) v f x
  | pack v _ xs => rw [flatAct] at v; exact .pack v xs
  | split j v _ _ c b x t => rw [flatAct] at j; exact .split (listed j) v x t c b
  | intro h tag _ xs =>
    obtain ⟨_,f,rfl⟩ := sourceFamily h
    exact .intro f tag xs
  | elim h r a _ _ bill x bs =>
    obtain ⟨_,f,rfl⟩ := sourceFamily h
    exact .elim f r a x (bs rfl) bill
  | nil => exact .nil
  | cons _ _ x xs => exact .cons x xs
  | empty => exact .empty
  | branch h _ _ x xs =>
    rename_i zero; cases zero
    obtain ⟨_,sc,e⟩ := Yuta.Typing.scopeTransport (qs' := []) (m' := .var 0) h
    rw [← e]
    exact .branch (scopeZero.mpr sc) x (xs rfl)

theorem spends_iff (ok : AgreeGlobals d) {t} :
    Spends d g t u ↔ Yuta.Typing.Spends (flat (asSig d)) g t u :=
  ⟨toFlat ok,ofFlat⟩

theorem parallelFrom (sc : d.scoped = true) (ok : AgreeGlobals d) {t a t'} (j : TypesWith Listed (asSig d) g t a)
    (p : Par t t') (use : Spends d g t u) (hi : Upper (resources d g) u) :
    Reduced d g t' u := by
  rw [judges_eq_iff.mpr ok] at j
  obtain ⟨_,s,h⟩ := Yuta.Typing.parallelUse (signature sc).tidy j p (toFlat ok use)
    (by rw [flatResources]; exact hi)
  exact ⟨_,ofFlat s,h⟩

theorem parallel (ok : d.audit true = .ok ()) {t a t'} (j : TypesWith Listed (asSig d) g t a)
    (p : Par t t') (use : Spends d g t u) (hi : Upper (resources d g) u) :
    Reduced d g t' u :=
  parallelFrom (Env.auditScoped ok) (agreeOfUnique (auditNames ok)) j p use hi

theorem multiFrom (sc : d.scoped = true) (ok : AgreeGlobals d) {t a t'} (j : TypesWith Listed (asSig d) g t a)
    (p : Star t t') (use : Spends d g t u) (hi : Upper (resources d g) u) :
    Reduced d g t' u := by
  rw [judges_eq_iff.mpr ok] at j
  obtain ⟨_,s,h⟩ := Yuta.Typing.multiUse (signature sc).tidy j p (toFlat ok use)
    (by rw [flatResources]; exact hi)
  exact ⟨_,ofFlat s,h⟩

theorem multi (ok : d.audit true = .ok ()) {t a t'} (j : TypesWith Listed (asSig d) g t a)
    (p : Star t t') (use : Spends d g t u) (hi : Upper (resources d g) u) :
    Reduced d g t' u :=
  multiFrom (Env.auditScoped ok) (agreeOfUnique (auditNames ok)) j p use hi

end Usage

-- Every finite reduction independently admits a valid terminal account.
-- The checker is never called on the intermediate or terminal terms.
theorem multiSafety {q : Request} {d t t'} (ok : q.check d t = .ok ()) (p : Star t t') :
    Yuta.Typing.Types (asSig d) q.ctx t' q.expected ∧ ∃ before after,
      q.measure d t true = .ok before ∧ Spends d q.ctx t' after ∧ Within after before ∧
      InBudget (resources d q.ctx) after := by
  obtain ⟨pre,measured,budget⟩ := inventory ok
  refine ⟨checkedMulti ok p,pre,?_⟩
  have original := measured
  unfold Request.measure Request.measureAt at measured
  simp only [bindOK,pureOK] at measured
  obtain ⟨_,_,_,chk,_,_,rfl⟩ := measured
  have audit := checkedAudit ok
  obtain ⟨v,use,bound⟩ := Usage.multi audit (Yuta.Typing.Ordered.listed (checkedType ok)) p (counts d _ chk)
    (Usage.upperBudget budget)
  exact ⟨v,original,use,bound,bound.budget budget⟩

theorem normSafety {q : Request} {d t t' n} (ok : q.check d t = .ok ()) (p : computeAt n t = .ok t') :
    Yuta.Typing.Types (asSig d) q.ctx t' q.expected ∧ ∃ before after,
      q.measure d t true = .ok before ∧ Spends d q.ctx t' after ∧ Within after before ∧
      InBudget (resources d q.ctx) after := multiSafety ok (Compute.star p)

#print axioms multiSafety
#print axioms normSafety

end Yuta.Metatheory
