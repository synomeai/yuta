import HeapRelation
import TransportMemory
import Yuta.Kernel.Dependencies

namespace AutoRegion.ResourceMap
open Yuta.Term Yuta.Admission IssuedMemory
open Research.Ownership (Rights noneHeld)
open Surface.Machine (used)
variable {D : Fams} {S U V : Scope} {t A : Expr} {u : Uses}
  {env : IssuedMemory.Env} {loc : Place} {h : Regions.Heap} {m : Mem} {a f : Rights}

/-! A substitution acts on meanings through Extends and on named
resources through the very same renaming. No heap mutation at this
boundary: an evaluated argument or implementation is supplied separately.
Fresh names must admit zero demand. -/
variable {r q : Ren}

structure Map (D : Fams) (S U : Scope) where
  ren : Ren
  change : Extends D ren S U
  fresh : ∀ i b, ren.back i = none → U.names[i]? = some b → YutaUsage.Fits b 0

def route (r : Ren) (env : IssuedMemory.Env) : IssuedMemory.Env :=
  fun i => (r.back i).bind env

theorem route_then (r q : Ren) : route (r.then q) env = route q (route r env) := by
  funext i
  simp only [route,Ren.then]
  cases q.back i <;> rfl

theorem route_hit (r : Ren) (i : Nat) : route r env (r.to i) = env i := by
  simp [route,r.hit]

theorem mode (e : Extends D r S U) (i : Nat) : U.names[r.to i]? = S.names[i]? := by
  obtain ⟨_,⟨_⟩,wide⟩ := e
  exact wide.names i

def ofFollows (e : Follows D S U) : Map D S U :=
  ⟨.same,⟨U,e,fun _ => rfl,rfl,rfl⟩,fun _ _ impossible => by cases impossible⟩

def identity (ok : Yuta.Typing.Formed D.sig S.ctx) : Map D S S := ofFollows (.refl ok)

def Map.then (p : Map D S U) (z : Map D U V) (ready : Yuta.Typing.Ready D.sig) :
    Map D S V where
  ren := p.ren.then z.ren
  change := p.change.trans ready z.change
  fresh := by
    intro i b no hit
    change (z.ren.back i).bind p.ren.back = none at no
    cases e : z.ren.back i with
    | none => exact z.fresh i b e hit
    | some j =>
      rw [e] at no
      exact p.fresh j b no (by rw [← mode z.change j,z.ren.only _ _ e]; exact hit)

theorem laws (p : Map D S U) (z : Map D U V) (ready : Yuta.Typing.Ready D.sig) :
    Yuta.Metatheory.run (p.then z ready).ren.sub t = Yuta.Metatheory.run z.ren.sub (Yuta.Metatheory.run p.ren.sub t) ∧
    (p.then z ready).ren.pull u = z.ren.pull (p.ren.pull u) ∧
    route (p.then z ready).ren env = route z.ren (route p.ren env) := by
  refine ⟨?_,Ren.pull_then _ _ _,route_then _ _⟩
  rw [Yuta.Metatheory.runRun]
  apply congrArg (fun s => Yuta.Metatheory.run s t)
  funext i
  exact (Yuta.Metatheory.runVar z.ren.sub (p.ren.to i)).symm

private theorem preimage (r : Ren) {i} (d : used (r.pull u) i) :
    ∃ j, r.back i = some j ∧ used u j ∧ r.to j = i := by
  cases e : r.back i with
  | none =>
    unfold used at d
    rw [r.pullNo e] at d
    exact (d rfl).elim
  | some j =>
    unfold used at d
    rw [r.pullAt e] at d
    exact ⟨j,rfl,d,r.only _ _ e⟩

theorem reflect (e : Extends D r S U)
    (w : Fits U env loc (r.pull u) h m a f) :
    Fits S (env ∘ r.to) loc u h m a f := by
  apply w.pull r.to
  · intro i d
    unfold used
    rw [r.pullAt (r.hit i)]
    exact d
  · intro i _
    rw [mode e]
  · intro i _ _ j _ eq
    exact Option.some.inj (by rw [← r.hit j,← r.hit i,eq])
  · intro i d _
    obtain ⟨j,_,read,eq⟩ := preimage r d
    exact ⟨j,read,eq⟩


theorem forward (e : Extends D r S U) (w : Fits S env loc u h m a f) :
    Fits U (route r env) loc (r.pull u) h m a f := by
  have usedAt (i) : used (r.pull u) (r.to i) ↔ used u i := by
    unfold used; rw [r.pullAt (r.hit i)]
  have same (x) : Holds U (route r env) loc (r.pull u) x ↔ Holds S env loc u x := by
    constructor
    · rintro ⟨i,b,l,d,g,k⟩
      obtain ⟨j,_,read,rfl⟩ := preimage r d
      rw [mode e] at l
      rw [route_hit] at g
      exact ⟨j,b,l,read,g,k⟩
    · rintro ⟨i,b,l,d,g,k⟩
      exact ⟨r.to i,b,(mode e i).trans l,(usedAt i).mpr d,(route_hit r i).trans g,k⟩
  refine ⟨w.valid,fun x => (w.assigned x).trans (same x).symm,w.ok,w.stored,?_,?_,
    fun p n hit b child own => w.fields p n hit b child ((same _).mp own)⟩
  · intro i p d g
    obtain ⟨j,_,read,rfl⟩ := preimage r d
    rw [route_hit] at g
    exact w.live j p read g
  · intro i p l d g j b read hit addr
    obtain ⟨i',_,di,rfl⟩ := preimage r d
    obtain ⟨j',_,dj,rfl⟩ := preimage r read
    rw [route_hit] at g hit
    rw [mode e] at l
    exact congrArg r.to (w.privateRoot _ _ l di g _ _ dj hit addr)

theorem ownership_iff (e : Extends D r S U) :
    Fits U (route r env) loc (r.pull u) h m a f ↔ Fits S env loc u h m a f := by
  have back : route r env ∘ r.to = env := funext (route_hit r)
  exact ⟨fun w => back ▸ reflect e w,forward e⟩

/-- This condition is both necessary and sufficient for this judgment.
The same local and caller rights are retained, including their generations. -/
theorem exactCriterion (ready : Yuta.Typing.Ready D.sig) (e : Extends D r S U)
    (j : TermOK D S t A u) (w : Fits S env loc u h m a f) :
    (TermOK D U (Yuta.Metatheory.run r.sub t) (Yuta.Metatheory.run r.sub A) (r.pull u) ∧
      Fits U (route r env) loc (r.pull u) h m a f) ↔
      ∀ i b, r.back i = none → U.names[i]? = some b → YutaUsage.Fits b 0 := by
  rw [and_iff_left (forward e w),e.term_iff ready j]

theorem Map.send (p : Map D S U) (ready : Yuta.Typing.Ready D.sig)
    (j : TermOK D S t A u) (w : Fits S env loc u h m a f) :
    TermOK D U (Yuta.Metatheory.run p.ren.sub t) (Yuta.Metatheory.run p.ren.sub A) (p.ren.pull u) ∧
      Fits U (route p.ren env) loc (p.ren.pull u) h m a f :=
  (exactCriterion ready p.change j w).mpr p.fresh

theorem Map.issued (p : Map D S U) (ready : Yuta.Typing.Ready D.sig) (known : Known D U)
    (src : Issued D S t) (dst : Issued D U (Yuta.Metatheory.run p.ren.sub t))
    (w : Fits S env loc src.cost.den h m a f) :
    Issued.Transports p.ren src dst ∧ Fits U (route p.ren env) loc dst.cost.den h m a f := by
  have e := p.change.commutes ready known src dst
  exact ⟨e,by rw [e.2.1]; exact forward p.change w⟩


/-- Non-variable images are allowed. They live in the underlying context.
A name keeps its use count even when its meaning becomes an expression. -/
def substitute {σ : Yuta.Metatheory.Sub} {Γ : Ctx} (e : Moved D σ S.ctx Γ) :
    Map D S (S.map σ Γ) := ofFollows (.mk e)

theorem Map.meaning (p : Map D S U) :
    ∃ σ, Yuta.Typing.Maps D.sig σ S.ctx U.ctx ∧
      ∀ x, U.at_ (Yuta.Metatheory.run p.ren.sub x) = Yuta.Metatheory.run σ (S.at_ x) := by
  obtain ⟨σ,ty,eq,_⟩ := p.change.substitution
  exact ⟨σ,ty,eq⟩

theorem composedMeaning (p : Map D S U) (z : Map D U V) (ready : Yuta.Typing.Ready D.sig) :
    ∃ σ τ, Yuta.Typing.Maps D.sig σ S.ctx U.ctx ∧ Yuta.Typing.Maps D.sig τ U.ctx V.ctx ∧
      Yuta.Typing.Maps D.sig (Yuta.Metatheory.run τ ∘ σ) S.ctx V.ctx ∧
      ∀ x, V.at_ (Yuta.Metatheory.run (p.then z ready).ren.sub x) = Yuta.Metatheory.run τ (Yuta.Metatheory.run σ (S.at_ x)) := by
  obtain ⟨σ,m,l⟩ := p.meaning
  obtain ⟨τ,n,k⟩ := z.meaning
  refine ⟨σ,τ,m,n,HeapRelation.composeMaps ready m n,fun x => ?_⟩
  rw [(laws (t := x) (u := Yuta.Metatheory.zero) (env := fun _ => none) p z ready).1,k,l]

theorem sameName (p : Map D S U) (same : p.ren = .same) (ready : Yuta.Typing.Ready D.sig)
    (j : TermOK D S t A u) (w : Fits S env loc u h m a f) :
    TermOK D U t A u ∧ Fits U env loc u h m a f := by
  have z := p.send ready j w
  rw [same] at z
  have e : Yuta.Metatheory.run Ren.same.sub = id := Yuta.Metatheory.idRun
  rw [e] at z
  exact z

/-- A beta binder is a hole whose implementation is the argument. -/
theorem argument {b : Binder} {x : Expr} (formed : Yuta.Typing.Formed D.sig S.ctx)
    (typed : Yuta.Typing.Types D.sig S.ctx x b.ty) (give : Gives D.sig S.ctx b.mode x)
    (shown : Shown D S.ctx x) :
    Follows D (S.bind b) (S.put b.mode x) := by
  have e := Follows.mk (S := S.bind b) (plugMoved formed typed give shown)
  exact S.plugBind b x ▸ e

theorem applyBody {b : Binder} {x : Expr} (ready : Yuta.Typing.Ready D.sig)
    (formed : Yuta.Typing.Formed D.sig S.ctx) (typed : Yuta.Typing.Types D.sig S.ctx x b.ty)
    (give : Gives D.sig S.ctx b.mode x) (shown : Shown D S.ctx x)
    (j : TermOK D (S.bind b) t A u) (w : Fits (S.bind b) env loc u h m a f) :
    TermOK D (S.put b.mode x) t A u ∧ Fits (S.put b.mode x) env loc u h m a f ∧
    (S.put b.mode x).at_ t = subst [x] ((S.bind b).at_ t) := by
  let p := ofFollows (argument (S := S) formed typed give shown)
  obtain ⟨j',w'⟩ := sameName p rfl ready j w
  exact ⟨j',w',(Surface.Machine.betaPlace S.sub x t).symm⟩

variable {xs ys zs : List Item}
theorem modular (T : Table D) (built : Built D xs) (fill : Filling D xs ys) :
    Built D ys ∧ ∃ p : Map D (scope xs) (scope ys), p.ren = .same := by
  refine fill.transport T built (fun U => ∃ p : Map D (scope xs) U, p.ren = .same)
    ?_ ⟨identity (built.stands T).formed,rfl⟩
  rintro S U e ⟨p,eq⟩
  refine ⟨p.then (ofFollows e) T.ready,?_⟩
  change p.ren.then .same = _
  rw [eq]
  rfl

theorem exchange (T : Table D) (built : Built D xs)
    (left : Filling D xs ys) (right : Filling D xs zs)
    (j : TermOK D (scope xs) t A u) (w : Fits (scope xs) env loc u h m a f) :
    (TermOK D (scope ys) t A u ∧ Fits (scope ys) env loc u h m a f) ∧
    (TermOK D (scope zs) t A u ∧ Fits (scope zs) env loc u h m a f) := by
  obtain ⟨_,p,hp⟩ := modular T built left
  obtain ⟨_,z,hz⟩ := modular T built right
  exact ⟨sameName p hp T.ready j w,sameName z hz T.ready j w⟩


open Surface.Machine (Value Asked)
open HeapRelation (World Environment Represents executeOpen Observes)
variable {vs : List Value} {τ : Yuta.Metatheory.Sub}

/-- The executable part of reuse only gathers pointers. The ghost values
use exactly the same gather, with absent for a missing unused slot. -/
def gather (S : Scope) (r : Ren) (xs : List α) (d : α) :=
  (List.range S.names.length).map fun i => xs[r.to i]?.getD d

def restrictWorld (S : Scope) (r : Ren) (w : World vs) :
    World (gather S r vs .absent) where
  logical := w.logical
  actual := w.actual
  ps := gather S r w.ps none
  mem := w.mem
  rights := w.rights
  frame := w.frame
  closed := w.closed
  backed := w.backed
  valid := w.valid
  matchHeap := w.matchHeap
  values := by
    unfold gather
    generalize List.range S.names.length = is
    induction is with
    | nil => exact .nil
    | cons i _ ih => exact .cons (w.values.slot (r.to i)) ih

theorem pullEnvironment {σ : Yuta.Metatheory.Sub} (p : Map D S U)
    (src : Issued D S t) (dst : Issued D U (Yuta.Metatheory.run p.ren.sub t))
    (cost : dst.cost.den = p.ren.pull src.cost.den)
    (maps : Yuta.Typing.Maps D.sig σ S.ctx U.ctx)
    (eq : ∀ x, U.at_ (Yuta.Metatheory.run p.ren.sub x) = Yuta.Metatheory.run σ (S.at_ x))
    (ready : Yuta.Typing.Ready D.sig) (fr : Environment dst τ vs) :
    Environment src (Yuta.Metatheory.run τ ∘ σ) (gather S p.ren vs .absent) := by
  have atName (i : Nat) :
      Yuta.Metatheory.run (Yuta.Metatheory.run τ ∘ σ) (S.sub i) = Yuta.Metatheory.run τ (U.sub (p.ren.to i)) := by
    have step := eq (.var i)
    rw [Yuta.Metatheory.runVar] at step
    change U.sub (p.ren.to i) = Yuta.Metatheory.run σ (S.sub i) at step
    rw [← Yuta.Metatheory.runRun,step]
  have slot (i v) (hit : (gather S p.ren vs .absent)[i]? = some v) :
      vs[p.ren.to i]?.getD .absent = v := by
    simp only [gather,List.getElem?_map] at hit
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hit
    have e : j = i := by
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hj
      rw [← e,List.getElem_range]
    subst j; rfl
  refine HeapRelation.environment src (HeapRelation.composeMaps ready maps fr.typed)
    (by simp [gather]) ?_ ?_
  · intro i v hit
    rw [atName,← slot i v hit]
    cases e : vs[p.ren.to i]? with
    | none => exact .absent
    | some x => exact fr.loose _ _ e
  · intro i v ask hit
    have ask' : Asked U (Yuta.Metatheory.run p.ren.sub t) dst.cost.den (p.ren.to i) := by
      refine ⟨?_,(Surface.Machine.readsRename t p.ren i).mpr ask.2.1,?_⟩
      · unfold used
        rw [cost,p.ren.pullAt (p.ren.hit i)]
        exact ask.1
      · have e := (mode p.change i).trans (List.getElem?_eq_getElem ask.2.2)
        exact (List.getElem?_eq_some_iff.mp e).choose
    have lt := (fr.slot _ rfl ask').2
    rw [atName,← slot i v hit,List.getElem?_eq_getElem lt]
    exact fr.full _ _ rfl ask' (List.getElem?_eq_getElem lt)


/-- The target realization alone supplies the source realization. Both
executions use the same initial arrays, ticket split and generation map. -/
theorem reuse (p : Map D S U) (ready : Yuta.Typing.Ready D.sig) (known : Known D U)
    (src : Issued D S t) (dst : Issued D U (Yuta.Metatheory.run p.ren.sub t))
    (fr : Environment dst τ vs) (w : Fits S env loc src.cost.den h m a f) :
    Issued.Transports p.ren src dst ∧ Fits U (route p.ren env) loc dst.cost.den h m a f ∧
    ∃ σ, Yuta.Typing.Maps D.sig σ S.ctx U.ctx ∧
      ∃ fr₀ : Environment src (Yuta.Metatheory.run τ ∘ σ) (gather S p.ren vs .absent),
      ∃ v z, Observes D v z ∧ ∀ W : World vs,
        Represents (restrictWorld S p.ren W) v (executeOpen ready src fr₀ (restrictWorld S p.ren W)) ∧
        Represents W z (executeOpen ready dst fr W) := by
  obtain ⟨tr,own⟩ := p.issued ready known src dst w
  obtain ⟨σ,maps,eq⟩ := p.meaning
  let srcFr := pullEnvironment p src dst tr.2.1 maps eq ready fr
  have same : Yuta.Metatheory.Join (Yuta.Metatheory.run (Yuta.Metatheory.run τ ∘ σ) (S.at_ t))
      (Yuta.Metatheory.run τ (U.at_ (Yuta.Metatheory.run p.ren.sub t))) := by
    rw [eq,Yuta.Metatheory.runRun]; exact Yuta.Metatheory.Join.refl _
  obtain ⟨v,z,obs,l,k⟩ := HeapRelation.compareOpen ready src srcFr dst fr same
  exact ⟨tr,own,σ,maps,srcFr,v,z,obs,fun W => ⟨l _,k _⟩⟩

/-- Application pays for the argument with its actual weight. This also
handles the direct redex where the left component is the argument. -/
theorem Map.split (p : Map D S U) {l b : Uses}
    (cap : Yuta.Typing.Budget U.frame (p.ren.pull u)) (part : u = Yuta.Metatheory.plus l b)
    (w : Fits S env loc u h m a f) :
    ∃ left right fl fr,
      Research.Ownership.Join left right a ∧ Research.Ownership.Join right f fl ∧
      Research.Ownership.Join left f fr ∧
      Fits U (route p.ren env) loc (p.ren.pull l) h m left fl ∧
      Fits U (route p.ren env) loc (p.ren.pull b) h m right fr := by
  exact (forward p.change w).separate (by rw [part,p.ren.pullPlus])
    (fun _ => linearLast cap)

theorem Map.binder (p : Map D S U) (ready : Yuta.Typing.Ready D.sig)
    {k b B body i} (j : TermOK D S (.app (.lam k b B body) (.var i)) A u)
    (w : Fits S env loc u h m a f) :
    let W := U.put b (U.at_ (.var (p.ren.to i)))
    ∃ v, Admit D W true (Yuta.Metatheory.run (Yuta.Metatheory.up p.ren.sub) body) v ∧
      (∀ j, W.names[j]? = some (.pass .linear) → Last v j) ∧
      Permits (view U b (p.ren.to i)) W ∧
      Fits (view U b (p.ren.to i)) (route p.ren env ∘ alias (p.ren.to i)) loc v h m a f := by
  obtain ⟨j',w'⟩ := p.send ready j w
  rw [Yuta.Metatheory.runApp,Yuta.Metatheory.runLam,Yuta.Metatheory.runVar] at j'
  exact beta j'.admit (fun _ => linearLast j'.budget) (fun _ => id) w'

theorem Map.closure (p : Map D S U) (ready : Yuta.Typing.Ready D.sig)
    {k b B body} (j : TermOK D S (.lam k b B body) A u)
    (w : Fits S env loc u h m a f) :
    Fits U (route p.ren env) loc (p.ren.pull u) h m a f ∧
    (k = .many → a = noneHeld) := by
  obtain ⟨j',w'⟩ := p.send ready j w
  refine ⟨w',fun many => w'.assigned.emptyOf ?_⟩
  have cap : Yuta.Metatheory.Capture U.frame (p.ren.pull u) := by
    have ad := j'.admit
    rw [Yuta.Metatheory.runLam] at ad
    generalize p.ren.pull u = z at ad ⊢
    cases ad with
    | useLam _ _ _ fit => exact (fit rfl).2 many
  intro i l d
  exact d (LinearMemory.noCapture cap
    (b := ⟨.pass .linear,.univ 0⟩) (i := i) (by simp [Scope.frame,l]) rfl)




/-- The destination checker is needed only in this specification. -/
theorem checked (p : Map D S U) (ready : Yuta.Typing.Ready D.sig)
    (ks : Known D S) (kt : Known D U) {src : Issued D S t}
    (hit : Surface.Machine.Direct.checked ready ks t A = some src)
    (w : Fits S env loc src.cost.den h m a f) :
    ∃ dst, Surface.Machine.Direct.checked ready kt (Yuta.Metatheory.run p.ren.sub t) (Yuta.Metatheory.run p.ren.sub A) = some dst ∧
      Issued.Transports p.ren src dst ∧
      Fits U (route p.ren env) loc dst.cost.den h m a f ∧
      (src.cost.reindex p.ren 0).den = dst.cost.den := by
  obtain ⟨dst,next,tr⟩ := (Surface.Machine.Direct.checked_transport_iff ready ks kt p.change hit).mpr p.fresh
  exact ⟨dst,next,tr,by rw [tr.2.1]; exact forward p.change w,
    (Sparse.denReindex _ _).trans tr.2.1.symm⟩

/-- Decidable part of the map constructor once context compatibility
has been proved. Inspect only new names, with no traversal of the body. -/
def allowed (r : Ren) (U : Scope) : Bool :=
  (List.finRange U.names.length).all fun i =>
    (r.back i.val).isSome || decide (YutaUsage.Fits U.names[i] 0)

theorem allowed_iff : allowed r U = true ↔
    ∀ i b, r.back i = none → U.names[i]? = some b → YutaUsage.Fits b 0 := by
  rw [allowed,List.all_eq_true]
  constructor
  · intro good i b noneAt hit
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    simpa [noneAt] using good ⟨i,lt⟩ (by simp)
  · intro ok i _
    cases e : r.back i.val with
    | some _ => simp
    | none => simpa using ok i.val _ e (List.getElem?_eq_getElem i.isLt)

def build? (r : Ren) (e : Extends D r S U) : Option (Map D S U) :=
  if h : allowed r U then some ⟨r,e,allowed_iff.mp h⟩ else none

theorem build_iff (ready : Yuta.Typing.Ready D.sig) (e : Extends D r S U)
    (j : TermOK D S t A u) (w : Fits S env loc u h m a f) :
    (build? r e).isSome = true ↔
    (TermOK D U (Yuta.Metatheory.run r.sub t) (Yuta.Metatheory.run r.sub A) (r.pull u) ∧
      Fits U (route r env) loc (r.pull u) h m a f) := by
  rw [exactCriterion ready e j w,← allowed_iff]
  unfold build?
  split <;> simp_all


open Joint.Closure (old)
theorem cached (p : Map D S U) (ready : Yuta.Typing.Ready D.sig) (known : Known D U)
    (src : Issued D S t) (dst : Issued D U (Yuta.Metatheory.run p.ren.sub t))
    (fr : Environment dst τ vs) (w : Fits S env loc src.cost.den h m a f)
    (W : World vs) :
    let ps := gather S p.ren W.ps none
    let fn := CompactCapture.compileDirect src
    Fits U (route p.ren env) loc dst.cost.den h m a f ∧
    ∃ total : ∃ i, Yuta.Decision.Direct.Succeeds (old i (.term ps fn W.actual)),
    ∃ v z, Observes D v z ∧
      Represents (restrictWorld S p.ren W) v (Joint.Closure.executeIn ps fn W.actual total) ∧
      Represents W z (executeOpen ready dst fr W) := by
  obtain ⟨_,own,_,_,srcFr,v,z,eq,go⟩ := reuse p ready known src dst fr w
  exact ⟨own,HeapRelation.terminatesOpen ready src srcFr (restrictWorld S p.ren W),
    v,z,eq,go W⟩


/-- Ordinary calls split the function and weighted argument. In a direct
redex the checker charges the argument and the outer uses of the body. -/
theorem application (p : Map D S U) (ready : Yuta.Typing.Ready D.sig)
    {fn x : Expr} (j : TermOK D S (.app fn x) A u) (w : Fits S env loc u h m a f) :
    ∃ (b : YutaUsage.Mode) (v z : Uses) (left right fl fr : Rights),
      Admit D S b.consumes x v ∧
      (u = Yuta.Metatheory.plus (Yuta.Metatheory.times b.weight v) z) ∧
      Research.Ownership.Join left right a ∧ Research.Ownership.Join right f fl ∧
      Research.Ownership.Join left f fr ∧
      Fits U (route p.ren env) loc (p.ren.pull (Yuta.Metatheory.times b.weight v)) h m left fl ∧
      Fits U (route p.ren env) loc (p.ren.pull z) h m right fr := by
  have cap := (p.send ready j w).1.budget
  have parts : ∃ (b : YutaUsage.Mode) (v z : Uses), Admit D S b.consumes x v ∧
      u = Yuta.Metatheory.plus (Yuta.Metatheory.times b.weight v) z := by
    have ad := j.admit
    clear j w cap
    cases ad with
    | useApp _ _ _ arg _ => exact ⟨_,_,_,arg,Yuta.Metatheory.plusComm _ _⟩
    | useRedex _ _ _ _ _ arg _ _ => exact ⟨_,_,_,arg,rfl⟩
  obtain ⟨b,v,z,ad,eq⟩ := parts
  obtain ⟨l,r,fl,fr,split⟩ := p.split cap eq w
  exact ⟨b,v,z,l,r,fl,fr,ad,eq,split⟩



/-- Two realizations of the same source need agree only on names read
by this term. This is sufficient; an unused branch may make it stronger
than necessary. The two heaps and value representations are independent. -/
theorem exchangeObserved {υ : Yuta.Metatheory.Sub} {us : List Value}
    (ready : Yuta.Typing.Ready D.sig) (oldQ : Issued D U t) (newQ : Issued D V t)
    (oldFr : Environment oldQ τ vs) (newFr : Environment newQ υ us)
    (agree : ∀ i, Surface.Machine.Reads t i →
      Yuta.Metatheory.Join (Yuta.Metatheory.run τ (U.sub i)) (Yuta.Metatheory.run υ (V.sub i))) :
    ∃ v z, Observes D v z ∧
      (∀ W : World vs, Represents W v (executeOpen ready oldQ oldFr W)) ∧
      (∀ W : World us, Represents W z (executeOpen ready newQ newFr W)) := by
  apply HeapRelation.compareOpen ready oldQ oldFr newQ newFr
  unfold Scope.at_
  rw [runPlace,runPlace]
  have l := Surface.Machine.joinPlace (Yuta.Metatheory.run τ ∘ U.sub) t
    (Yuta.Metatheory.run τ ∘ U.sub) (fun _ _ => Yuta.Metatheory.Join.refl _)
  exact l.symm.trans (Surface.Machine.joinPlace _ t _ agree)

/-- The use budget at a name boundary is preserved exactly. The account
after unfolding definitions belongs to the destination and can change. -/
theorem realized {out : Expr} (T : Table D) (built : Built D xs)
    (fill : Filling D xs ys) (j : TermOK D (scope xs) t A u)
    (steps : Yuta.Metatheory.Star ((scope ys).at_ t) out)
    (registered : Fits (layout (Yuta.Typing.frame D.sig (scope ys).ctx)) env loc (fun _ => 1) h m a f) :
    Yuta.Typing.Types D.sig (scope ys).ctx out ((scope ys).at_ A) ∧
    ∃ v, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) (scope ys).ctx out v ∧
      Yuta.Typing.Budget (Yuta.Typing.frame D.sig (scope ys).ctx) v ∧
      Fits (layout (Yuta.Typing.frame D.sig (scope ys).ctx)) env loc v h m a f := by
  obtain ⟨built',p,e⟩ := modular T built fill
  have moved := p.change.term T.ready j p.fresh
  rw [e,show Yuta.Metatheory.run Ren.same.sub = id from Yuta.Metatheory.idRun] at moved
  obtain ⟨ty,_,v,sp,cap⟩ := built'.safe T (t := t) (a := A) (u := u) moved steps
  refine ⟨ty,v,sp,cap,registered.register ?_⟩
  intro i lin
  simp only [IssuedMemory.layout,List.getElem?_map] at lin
  obtain ⟨b,hit,modeEq⟩ := Option.map_eq_some_iff.mp lin
  have one := (cap i b hit).exact (by rw [modeEq]; rfl)
  unfold used
  rw [one,modeEq]
  decide

namespace Tests
private def linear : YutaUsage.Mode := .pass .linear
private def many : YutaUsage.Mode := .pass .reuse
#guard allowed .same {names := [linear]}
#guard !allowed .fresh {names := [linear,many]}
#guard allowed .fresh {names := [many,linear]}
#guard !allowed (Ren.fresh.then .fresh) {names := [many,linear,many]}
#guard gather {names := [many,linear]} .fresh [77,8,9] 0 == [8,9]
#guard gather {names := [many,linear]} (Ren.fresh.then .fresh) [91,77,8,9] 0 == [8,9]

theorem freshLinear {i} (free : r.back i = none) (lin : U.names[i]? = some linear)
    (e : Extends D r S U) : build? r e = none := by
  unfold build?
  split
  · rename_i ok
    exact False.elim ((by decide : ¬ YutaUsage.Fits linear 0) (allowed_iff.mp ok i _ free lin))
  · rfl

theorem aliasImpossible {i j p b} (diff : i ≠ j)
    (lin : S.names[i]? = some linear) (l : used u i) (d : used u j)
    (first : env i = some p) (second : env j = some b) (eq : loc b = loc p) :
    ¬ Fits S env loc u h m a f := fun w =>
  diff (w.privateRoot i p lin l first j b d second eq).symm

private def applyBit (tag : Nat) : Option Nat := do
  let d ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let t := Expr.app (.lam .once linear (.fam "B" []) (.var 0)) (.intro "B" tag [])
  let (some i,out) ← (HeapRelation.runCompact d (d.entry t)).toOption | none
  let .node _ j _ ← out[i]? | none
  return j
#guard applyBit 0 == some 0
#guard applyBit 1 == some 1
#guard (applyBit 2).isNone
end Tests



/-- Moving the frame in two stages gives exactly the same runtime
pointers as one composed relocation, including absent slots. -/
theorem gather_then (p : Map D S U) (z : Map D U V) (ready : Yuta.Typing.Ready D.sig)
    (xs : List α) (d : α) :
    gather S (p.then z ready).ren xs d =
      gather S p.ren (gather U z.ren xs d) d := by
  unfold gather
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have next : p.ren.to i < U.names.length :=
    (List.getElem?_eq_some_iff.mp
      ((mode p.change i).trans (List.getElem?_eq_getElem lt))).choose
  simp [next,Map.then,Ren.then]

private theorem ext {p z : Map D S U} (toEq : p.ren.to = z.ren.to)
    (backEq : p.ren.back = z.ren.back) : p = z := by
  cases p with
  | mk r _ _ =>
    cases z with
    | mk q _ _ =>
      cases r; cases q
      simp only at toEq backEq
      cases toEq; cases backEq; rfl

theorem assoc {W : Scope} (p : Map D S U) (z : Map D U V) (l : Map D V W)
    (ready : Yuta.Typing.Ready D.sig) :
    (p.then z ready).then l ready = p.then (z.then l ready) ready := by
  apply ext
  · rfl
  funext i
  simp only [Map.then,Ren.then]
  cases l.ren.back i <;> rfl

theorem units (p : Map D S U) (ready : Yuta.Typing.Ready D.sig)
    (s : Yuta.Typing.Formed D.sig S.ctx) (u : Yuta.Typing.Formed D.sig U.ctx) :
    (identity s).then p ready = p ∧ p.then (identity u) ready = p := by
  constructor
  · apply ext
    · rfl
    funext i
    simp only [Map.then,identity,ofFollows,Ren.then,Ren.same]
    cases p.ren.back i <;> rfl
  · apply ext <;> rfl

#print axioms assoc
#print axioms units
#print axioms gather_then
#print axioms laws
#print axioms composedMeaning
#print axioms build_iff
#print axioms ownership_iff
#print axioms applyBody
#print axioms application
#print axioms Map.closure
#print axioms Map.binder
#print axioms modular
#print axioms exchange
#print axioms exchangeObserved
#print axioms realized
#print axioms checked
#print axioms Tests.aliasImpossible
end AutoRegion.ResourceMap
