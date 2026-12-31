import Yuta.Kernel.Header
import research.TelescopeDecision

open Yuta.Typing (MayShare TypesWith Listed Head Has)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open Real
open Yuta.Typing (flat flatAct Column)
open Yuta.Typing.Ordered (decl)
variable {d : Env} {g : Ctx}

theorem armsZero (k m live rs p xs) (go : ChildRules xs) :
    Yuta.Typing.arms 0 k [] m live rs p xs go = arms k m live rs p xs go := by
  induction rs generalizing p xs with
  | nil => cases p <;> cases xs <;> rfl
  | cons z rs ih =>
    obtain ⟨r,i⟩ := z
    cases p <;> cases xs <;> try rfl
    rename_i bits ps x ys
    have same : (Yuta.Typing.branchScope 0 k [] r bits m).toOption = (branchScope k r bits m).toOption := by
      apply Option.ext
      intro s
      constructor <;> intro e
      · rw [Yuta.Typing.Ordered.scopeZero.mpr (fromSome e)]; rfl
      · rw [Yuta.Typing.Ordered.scopeZero.mp (fromSome e)]; rfl
    simp only [Yuta.Typing.arms,arms,same,ih]

private theorem armsTyped {p : Routes} {bs : List Expr} {rs : List (Row × Nat)} {k m}
    (a : Methods d g k m (rs.zip (p.zip bs))) (l : p.length = rs.length) (n : bs.length = rs.length) :
    ∀ x ∈ bs, Has (asSig d) g x Listed := by
  intro x mem
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
  have hi := List.getElem?_eq_some_iff.mp h |>.choose
  have hr : i < rs.length := n ▸ hi
  have hp : i < p.length := l.symm ▸ hr
  exact Yuta.Typing.armsHave a (rs[i],p[i],x) (List.mem_of_getElem? (zipAt (i := i) (by simp [hr]) (zipAt (by simp [hp]) h)))

private theorem globalEq (d : Env) (g : Ctx) (k : String) (live : Bool) :
    Column.admit (MayShare (TypesWith Listed (asSig d)) (Shareable d.data)) (flat (asSig d)) g live (.global k) =
      Allow d g live (.global k) := by
  have eq (i) : (Column.account (MayShare (TypesWith Listed (asSig d)) (Shareable d.data)) (flat (asSig d))).lookup g k i ↔
      ∃ z, found (d.globals.zipIdx.find? (fun z => z.1.name == k)) z ∧ g.length + z.2 = i := by
    simp [Column.account,flat,asSig,List.map_map,List.zipIdx_map,List.find?_map,found,
      Function.comp_def,Prod.map,Yuta.Typing.Ordered.asConst]
    constructor
    · rintro ⟨_,j,⟨a,h,_⟩,v⟩; exact ⟨a,j,h,v⟩
    · rintro ⟨a,j,h,v⟩; exact ⟨_,j,⟨a,h,rfl⟩,v⟩
  rw [Allow]
  funext u; apply propext; constructor
  · intro h; cases h with
    | useGlobal p => obtain ⟨_,j,rfl⟩ := (eq _).mp p; exact ⟨_,j,rfl⟩
  · rintro ⟨_,j,rfl⟩; exact .useGlobal ((eq _).mpr ⟨_,j,rfl⟩)

private theorem familyHead {k ix x} (b : Basis d) (sc : Schema d) (w : Formed d g)
    (j : TypesWith Listed (asSig d) g x (.fam k ix)) :
    ∃ ys, Head (Yuta.Typing.Types (asSig d)) g x (.fam k ys) := by
  obtain ⟨_,h,⟨_,l,r⟩,_⟩ := b.head sc w j
  obtain ⟨ys,e,_⟩ := l.famIndices
  exact ⟨ys,by rw [← b.judgments]; exact (h.2.2 r |>.trans e) ▸ h⟩

open Yuta.Typing (Accounting)
open Yuta.Admission (Demand)

/-- For a typed subject the parameter-free demand has the same meaning in a
flat column. The sharing predicate remains the environment's own predicate. -/
theorem allowEq (b : Basis d) (sc : Schema d) {g : Ctx} (w : Formed d g)
    (t : Expr) (h : Has (asSig d) g t Listed) (live : Bool) :
    Column.admit (MayShare (TypesWith Listed (asSig d)) (Shareable d.data)) (flat (asSig d)) g live t = Allow d g live t := by
  let inColumn := Column.admit (MayShare (TypesWith Listed (asSig d)) (Shareable d.data)) (flat (asSig d))
  cases t
  case global k => exact globalEq d g k live
  all_goals rw [Allow]
  case univ =>
    funext u; apply propext; constructor
    · intro p; cases p; rfl
    · rintro rfl; exact .useUniv
  case var =>
    funext u; apply propext; constructor
    · intro p; cases p with | useVar j => exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩; exact .useVar j
  case pi k m a e =>
    obtain ⟨_,_,l,r,_⟩ := h.choose_spec.shape
    simp only [← allowEq b sc w a ⟨_,l⟩,← allowEq b sc (.cons (b := ⟨m,a⟩) w l) e ⟨_,r⟩]
    funext u; apply propext; constructor
    · intro p; cases p with
      | usePi s x y =>
        simp only [Accounting.act,Accounting.bind,Accounting.asks,Column.account,flatAct] at s y
        exact ⟨s,_,x,_,y,rfl⟩
    · rintro ⟨s,_,x,_,y,rfl⟩
      exact .usePi (by simpa only [Accounting.act,Accounting.asks,Column.account,flatAct] using s) x
        (by simp only [Accounting.act,Accounting.bind,Column.account,flatAct]; exact y)
  case sigma m n a e =>
    obtain ⟨_,_,l,r,_⟩ := h.choose_spec.shape
    simp only [← allowEq b sc w a ⟨_,l⟩,← allowEq b sc (.cons (b := ⟨m,a⟩) w l) e ⟨_,r⟩]
    funext u; apply propext; constructor
    · intro p; cases p with
      | useSigma s t x y =>
        simp only [Accounting.act,Accounting.bind,Accounting.asks,Column.account,flatAct] at s t y
        exact ⟨s,t,_,x,_,y,rfl⟩
    · rintro ⟨s,t,_,x,v,y,rfl⟩
      refine .useSigma (v := v) ?_ ?_ x ?_ <;>
        simp only [Accounting.act,Accounting.bind,Accounting.asks,Column.account,flatAct] <;> assumption
  case lam k m a e =>
    obtain ⟨⟨_,l⟩,_,r,_⟩ := h.choose_spec.shape
    simp only [← allowEq b sc w a ⟨_,l⟩,← allowEq b sc (.cons (b := ⟨m,a⟩) w l) e ⟨_,r⟩]
    have frame : Yuta.Typing.resources (flat (asSig d)) g = resources d g := by
      simp [Yuta.Typing.resources,resources,flat,asSig,List.map_map,Function.comp_def,Yuta.Typing.Ordered.asConst]
    rw [← frame]
    funext u; apply propext; constructor
    · intro p; cases p with
      | useLam s x y f =>
        simp only [Accounting.act,Accounting.bind,Accounting.asks,Column.account,flatAct] at s y
        exact ⟨s,_,x,_,y,f,rfl⟩
    · rintro ⟨s,_,x,_,y,f,rfl⟩
      refine .useLam ?_ x ?_ f <;>
        simp only [Accounting.act,Accounting.bind,Accounting.asks,Column.account,flatAct] <;> assumption
  case app f x =>
    obtain ⟨_,_,_,_,j,z,_⟩ := h.choose_spec.shape
    simp only [← allowEq b sc w f ⟨_,j⟩,← allowEq b sc w x ⟨_,z⟩,b.judgments,plusZero]
    funext u; apply propext; constructor
    · intro p; cases p with
      | @useApp _ k m a e _ _ _ _ _ _ reg j p q _ =>
        simp only [Accounting.act,Column.account,flatAct] at j
        exact ⟨.pi k m a e,⟨reg.1,j,reg.2⟩,_,p,_,q,rfl⟩
    · intro p
      obtain ⟨_,_,_,_,⟨w,j,n⟩,_,x,_,y,rfl⟩ := viaPi_inv p
      rw [← flatAct (asSig d) f] at j
      exact .useApp ⟨w,n⟩ j x y trivial
  case pack s x y =>
    obtain ⟨⟨_,j⟩,_,_,_,_,_,l,r⟩ := h.pack
    simp only [← allowEq b sc w s ⟨_,j⟩,← allowEq b sc w x ⟨_,l⟩,← allowEq b sc w y ⟨_,r⟩,b.judgments,plusZero]
    funext u; apply propext; constructor
    · intro p; cases p with
      | @usePack _ _ m n a e _ _ _ _ _ _ _ j p x y _ _ =>
        simp only [Accounting.pair,Column.account,flatAct] at j
        exact ⟨.sigma m n a e,j,_,p,_,x,_,y,rfl⟩
    · intro p
      obtain ⟨_,_,_,_,j,_,s',_,x,_,y,rfl⟩ := viaPair_inv p
      rw [← flatAct (asSig d) s] at j
      exact .usePack j s' x y trivial trivial
  case split x m t =>
    let agrees (g : Ctx) (l : Bool) (t : Expr) :=
      inColumn g l t = Allow d g l t
    have sub {i c A B} (head : Head (TypesWith Listed (asSig d)) g x (.sigma i c A B)) :
        agrees g live x ∧ agrees (.index (.sigma i c A B)::g) false m ∧
        agrees (⟨c,B⟩::⟨i,A⟩::g) live t := by
      obtain ⟨mt,body⟩ := splitNeeds b head.2.1 h
      obtain ⟨_,h',_,ty⟩ := b.head sc w head.2.1
      have same : One (Head (TypesWith Listed (asSig d)) g x) := Head.one (uniqueByNames b.names)
      rw [same h' head] at ty
      have wm : Formed d (.index (.sigma i c A B)::g) := by obtain ⟨_,u⟩ := ty; exact .cons w u
      exact And.intro (allowEq b sc w x ⟨_,head.2.1⟩ live) (And.intro (allowEq b sc wm m ⟨_,mt.choose_spec⟩ false)
        (allowEq b sc (pairScope w ty) t ⟨_,body⟩ live))
    funext u; apply propext; constructor
    · intro p; cases p with
      | @useSplit _ _ i c A B _ _ vx _ vm _ vy _ j st v r y f =>
        cases st with
        | stable s =>
          have hd : Head (TypesWith Listed (asSig d)) g x (.sigma i c A B) := by
            rw [b.judgments,← flatAct (asSig d) x]; exact ⟨s.1,j,s.2⟩
          obtain ⟨hx,hm,ht⟩ := sub hd
          unfold agrees at hx hm ht
          refine ⟨_,hd,vx,?_,vm,?_,vy,?_,f,rfl⟩
          · rw [← hx]; exact v
          · rw [← hm]; exact r
          · rw [← ht]; exact y
    · intro p
      obtain ⟨_,_,_,_,hd,_,v,_,r,_,y,f,rfl⟩ := viaPair_inv p
      obtain ⟨hx,hm,ht⟩ := sub hd
      unfold agrees at hx hm ht
      rw [← hx] at v; rw [← hm] at r; rw [← ht] at y
      rw [b.judgments,← flatAct (asSig d) x] at hd
      exact .useSplit (l := 0) hd.2.1 (.stable ⟨hd.1,hd.2.2⟩) v r y f
  case fam k xs =>
    obtain ⟨f,e,i,_⟩ := h.choose_spec.shape
    have eq : (fun x (_ : x ∈ xs) l => inColumn g l x) =
        (fun x _ l => Allow d g l x) := by
      funext x mem l; exact allowEq b sc w x (Yuta.Typing.instHas i x mem) l
    rw [← eq,e]; simp only [Except.toOption,thenSome]
    have key := Yuta.Typing.Ordered.found e
    funext u; apply propext; constructor
    · intro p; cases p with
      | useFam j p _ => cases key.symm.trans j; exact ⟨_,Column.pass_iff.mp p,rfl⟩
    · rintro ⟨_,p,rfl⟩; exact .useFam key (Column.pass_iff.mpr p) trivial
  case intro k j xs =>
    obtain ⟨f,_,e,_,i,_⟩ := h.choose_spec.shape
    have eq : (fun x (_ : x ∈ xs) l => inColumn g l x) =
        (fun x _ l => Allow d g l x) := by
      funext x mem l; exact allowEq b sc w x (Yuta.Typing.instHas i x mem) l
    rw [← eq,e]; simp only [Except.toOption,thenSome]
    have key := Yuta.Typing.Ordered.found e
    funext u; apply propext; constructor
    · intro p; cases p with
      | useIntro j r p _ => cases key.symm.trans j; exact ⟨_,r,Column.pass_iff.mp p⟩
    · rintro ⟨_,r,p⟩; exact .useIntro key r (Column.pass_iff.mpr p) trivial
  case elim k p m bs x =>
    obtain ⟨f,ix,_,e,l,n,j,z,a,_⟩ := h.choose_spec.shape
    have eq : (fun x (_ : x ∈ bs) l => inColumn g l x) =
        (fun x _ l => Allow d g l x) := by
      funext x mem l; exact allowEq b sc w x (armsTyped a (by simpa) (by simpa) x mem) l
    simp only [← eq,← allowEq b sc w m ⟨_,j⟩,← allowEq b sc w x ⟨_,z⟩,e,Except.toOption,thenSome,← armsZero]
    have key := Yuta.Typing.Ordered.found e
    obtain ⟨_,hd⟩ := familyHead b sc w z
    rw [← flatAct (asSig d) x] at hd
    funext u; apply propext; constructor
    · intro p; cases p with
      | useElim j _ _ m x br =>
        cases key.symm.trans j
        refine ⟨⟨l,n⟩,_,m,_,x,_,?_,rfl⟩
        exact (Column.bills_iff (by simpa using l) (by simpa using n)).mpr ⟨_,br,rfl⟩
    · rintro ⟨_,_,m,_,x,_,t,rfl⟩
      obtain ⟨_,br,rfl⟩ := (Column.bills_iff (by simpa using l) (by simpa using n)).mp t
      exact .useElim key l ⟨n,_,_,hd⟩ m x br
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

open Yuta.Typing (Column flatReady)

def shareR (v : Ready d) (w : Formed d g) (a : Binder) (u : TypeOf d g a.ty) :
    Decidable (MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g a) := by
  rw [v.toBasis.judgments]
  exact Yuta.Typing.decideSharing (fun x => decidable_of_iff _ (shareShape_iff d.data x))
    (v.toBasis.ready v.schema) (v.toBasis.formed ▸ w) a (v.toBasis.typeOf ▸ u)

def project (v : Ready d) (w : Formed d g) (t : Expr) :
    Yuta.Typing.Answer (asSig d) g t × (Has (asSig d) g t → ∀ l, Real (Allow d g l t)) := by
  let b := v.toBasis
  let s := v.schema
  let share := MayShare (TypesWith Listed (asSig d)) (Shareable d.data)
  have test : ∀ {g}, Yuta.Typing.Formed (asSig d) g → ∀ a : Binder,
      Yuta.Typing.TypeOf (asSig d) g a.ty → Decidable (share g a) := by
    unfold Yuta.Typing.TypeOf
    rw [← b.formed,← b.judgments]
    exact fun w a u => shareR v w a u
  let r := Column.checkWith (cv := Yuta.Typing.Conversion.direct) (share := share) d test (flatReady (b.ready s)) (b.formed ▸ w) t
  have e : r.out = t := r.eq.trans (flatAct _ t)
  refine ⟨?_,fun h l => ?_⟩
  · rw [← e]; exact r.ans
  · have old : Has (asSig d) g t Listed := by unfold Has; rw [b.judgments]; exact h
    rw [← allowEq b s w t old l]
    exact r.use (e.symm ▸ h) l

/-- The demand of a term at a given type, both from one walk. -/
def claimR (v : Ready d) (w : Formed d g) {a : Expr} (ty : TypeOf d g a) (live : Bool) (t : Expr) :
    Real (require (Yuta.Typing.Types (asSig d) g t a) (Allow d g live t)) :=
  let r := project v w t
  letI := Yuta.Typing.Conversion.direct
  Yuta.Typing.Answer.demand r.1
    (v.toBasis.ready v.schema) (v.toBasis.formed ▸ w) (v.toBasis.typeOf ▸ ty) (fun j => r.2 j live)

/-- A type may be formed and charged nothing. -/
def TypeOK (d : Env) (g : Ctx) (a : Expr) (level : Option Nat := none) :=
  level.elim (TypeOf d g a) (fun l => TypesWith Listed (asSig d) g a (.univ l)) ∧ ∃ u, Allow d g false a u

def typeR (v : Ready d) (w : Formed d g) (a : Expr) : Decidable (TypeOK d g a) := by
  let r := project v w a
  simp only [TypeOK,Option.elim]
  rw [v.toBasis.typeOf]
  exact both (match Yuta.Typing.asSort (v.toBasis.ready v.schema) (v.toBasis.formed ▸ w) r.1 with
    | .yes i j => .isTrue ⟨i,j⟩ | .no bad => .isFalse bad)
    fun ty => existsR (r.2 (ty.elim fun _ j => ⟨_,j⟩) false)

def binderR (v : Ready d) (w : Formed d g) (b : Binder) :
    Decidable (TypeOK d g b.ty ∧ MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g b) :=
  both (typeR v w b.ty) fun h => shareR v w b h.1

def frameR (v : Ready d) : (g : Ctx) → Decidable (Formed d g ∧ FrameOK d g)
  | [] => .isTrue ⟨.nil,trivial⟩
  | b::g =>
    match frameR v g with
    | .isFalse bad => .isFalse fun | ⟨.cons w _,f⟩ => bad ⟨w,f.1⟩
    | .isTrue h =>
      match binderR v h.1 b with
      | .isFalse bad => .isFalse fun | ⟨.cons _ j,f⟩ => bad ⟨⟨⟨_,j⟩,f.2.2⟩,f.2.1⟩
      | .isTrue k => .isTrue ⟨k.1.1.elim fun _ j => .cons h.1 j,h.2,k.2,k.1.2⟩

-- The context decision can be shared across every output.
def factorWith (v : Ready d) (g : Ctx) (frame : Decidable (Formed d g ∧ FrameOK d g))
    (a t : Expr) : Real (Factor d g a t) :=
  let r := under frame fun w => under (typeR v w.1 a) fun ty => claimR v w.1 ty.1 true t
  ⟨r.run,fun u => (r.iff_run u).trans
    ⟨fun ⟨⟨w,f⟩,⟨ty,e⟩,j,p⟩ => ⟨w,ty,Yuta.Typing.Ordered.listed j,f,e,p⟩,
     fun ⟨w,ty,j,f,e,p⟩ => ⟨⟨w,f⟩,⟨ty,e⟩,v.toBasis.judgments ▸ j,p⟩⟩⟩

def factorR (v : Ready d) (g : Ctx) := factorWith v g (frameR v g)

def decideRequest (ok : Ready d) (q : Request) (t : Expr) :
    Decidable (RequestOK d q t) :=
  satisfies (factorR ok q.ctx q.expected t) (budgetR (resources d q.ctx))

def admitIn (ok : d.audit true = .ok ()) (q : Request) (t : Expr) :
    Decidable (Admits d q t) := by
  cases decideRequest (Ready.legacy ok) q t with
  | isTrue h => exact .isTrue ⟨auditSound ok,h⟩
  | isFalse h => exact .isFalse fun a => h a.2

def acceptIn (ok : d.audit true = .ok ()) (q : Request) (t : Expr) : Bool :=
  @decide _ (admitIn ok q t)

theorem acceptIn_iff (ok : d.audit true = .ok ()) (q : Request) (t : Expr) :
    acceptIn ok q t = true ↔ Admits d q t :=
  @decide_eq_true_iff _ (admitIn ok q t)

-- The bounded audit is a prerequisite of this entry point only.
def accept (d : Env) (q : Request) (t : Expr) : Bool :=
  match ok : d.audit true with
  | .error _ => false
  | .ok () => acceptIn ok q t

theorem accept_iff (d : Env) (q : Request) (t : Expr) :
    accept d q t = true ↔ d.audit true = .ok () ∧ Admits d q t := by
  unfold accept
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h,acceptIn_iff]

theorem accept_sound {q t} (h : accept d q t = true) : Admits d q t :=
  ((accept_iff _ _ _).mp h).2

theorem soundAcceptance {q t} (h : accept d q t = true) :
    Yuta.Typing.Types (asSig d) q.ctx t q.expected ∧ ∃ u, Spends d q.ctx t u ∧ InBudget (resources d q.ctx) u := by
  rw [← auditTyping ((accept_iff _ _ _).mp h).1]
  exact consequences (accept_sound h)

#print axioms accept_iff
#print axioms soundAcceptance
#print axioms factorR
#print axioms acceptIn_iff
end Yuta.Decision.Total
