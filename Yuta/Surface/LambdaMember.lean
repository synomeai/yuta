import Yuta.Surface.HintReads
import Yuta.Surface.Reads

/-! A typed substitution is given by a scope and a good interpretation.
No syntactic typing of a subterm erased by computation is required. -/
namespace Yuta.Admission.Moves
open Yuta.Term Yuta.Metatheory Many
attribute [-instance] Many.byComputing
attribute [local instance] byClosing

theorem El.byApplication {T f k b A B} (ty : Ty T (.pi k b A B))
    (test : ∀ x, Shut x → El T x A → El T (.app f x) (Yuta.Term.subst [x] B)) :
    El T f (.pi k b A B) := by
  obtain ⟨P,p⟩ := ty
  obtain ⟨P',R,a,_,q,rfl⟩ := p.ofPi nothingGood (k := k) (b := b) (a := fun _ => A) (e := fun _ => B) (.refl _)
  refine ⟨_,p,fun x m Q r => ?_⟩
  have m' : El T (x ()) A := ⟨P',a,m⟩
  have h := (test _ (shutClose (x ())) m'.close).move (openClose _ _).symm
  exact (h.swap ((Same.refl (fun _ => f)).app (closeSame (x ())).symm)).at_ (q _ _ r)

end Yuta.Admission.Moves

namespace Surface.Reread
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Sig Declared)
open Yuta.Admission.Moves (Ty El Shut Ev)

variable {s : Sig} {L : String → Prop} {θ : SigMap} {v base : View} {c d : Case}
  {a t r : Expr} {readBody : Expr → R Expr}

theorem Meets.member {b} (h : Meets s a t b) (j : El s.fams b a) : El s.fams t a := by
  induction h with
  | same e => exact j.even e.symm
  | each e _ ih =>
    have f := j.conv e
    exact (El.byApplication f.ty fun x sh u => ih x sh u (f.app u)).conv e.symm

structure TypedSub (s : Sig) (L : String → Prop) (θ : SigMap) (v : View) (c : Case) : Prop where
  made : Made L v c
  good : Good L θ s v c

/-- Both inputs and results use the interpretation of the same context. -/
def ChecksBody (s : Sig) (x : Expr → R Expr) :=
  ∀ {P L v c a}, Made L v c → IsTy s (Now s P L v c) L a → ValueIs s P L v c a (x a)

theorem ChecksBody.live (h : ChecksBody s readBody) : LiveBody readBody := by
  intro a v c r d L m k q
  obtain ⟨_,gr,_,kr,_⟩ := (h (P := fun _ => False) m ⟨k,fun _ p => p.1.elim⟩).ok r d q
  exact kr.mono gr.back

theorem ChecksBody.atValue (h : ChecksBody s readBody) (i : TypedSub s L θ v c)
    (k : In L 0 a) (ty : Ty s.fams (θ.act a)) (q : readBody a v c = .ok (r,d)) :
    El s.fams (θ.act r) (θ.act a) := by
  obtain ⟨_,gr,_,kr,w⟩ := (h (P := One θ) i.made ⟨k,by rintro _ ⟨rfl,_⟩; exact ty⟩).ok _ _ q
  obtain ⟨_,ext,_,j⟩ := w θ i.good rfl
  rwa [ext.act (kr.mono gr.back),ext.act k] at j

theorem Says.request {α} {P A B} {x : R α} (h : Says s P L v c x A B)
    (g : Good L θ s v c) (p : P θ) (q : x v c = .error (.open_ t a)) :
    In L 0 t ∧ In L 0 a ∧ El s.fams (θ.act t) (θ.act a) := by
  obtain ⟨_,_,gr,_,u,b,w⟩ := h.opened _ _ q
  obtain ⟨_,ext,_,j⟩ := w θ g p
  refine ⟨u.mono gr.back,b.mono gr.back,?_⟩
  rwa [ext.act (u.mono gr.back),ext.act (b.mono gr.back)] at j

theorem leafStop {args z} {x : R Expr} (h : Hints.atLeaf base x t args a v c = .error z) :
    (∃ m, z = .wrong m) ∨ x v c = .error z := by
  unfold Hints.atLeaf at h
  split at h
  · split at h
    · cases h
    · cases h; exact .inl ⟨_,rfl⟩
  · rename_i e q; cases h; exact .inr q

theorem ChecksBody.leaves (D : Declared s) (full : s.holes = [])
    (h : ChecksBody s readBody) (i : TypedSub s L θ v c)
    (world : v.w = base.w) (bodies : v.bodies = base.bodies)
    {args} (k : In L 0 a) (ty : Ty s.fams (θ.act a)) (live : In L 0 (apps t args))
    (cov : Covered (Hints.atLeaf base (readBody a) t args a) v c) :
    El s.fams (θ.act (apps t args)) (θ.act a) := by
  induction cov generalizing θ L with
  | holds ok =>
    obtain ⟨r,run,cmp⟩ := Hints.atLeaf_ok ok
    obtain ⟨J,gr,m,kr,w⟩ := (h (P := One θ) i.made ⟨k,by rintro _ ⟨rfl,_⟩; exact ty⟩).ok _ _ run
    obtain ⟨η,e,g,j⟩ := w θ i.good rfl
    unfold Hints.Compared at cmp
    rw [← world,← bodies] at cmp
    have l := (cmp.sound rfl rfl m g (live.mono gr.sub) kr (k.mono gr.sub)
      (by rw [e.act k]; exact ty)).member j
    rwa [e.act k,e.act live] at l
  | never q =>
    rcases leafStop q with ⟨_,eq⟩ | run
    · cases eq
    exact ((h (P := One θ) i.made ⟨k,by rintro _ ⟨rfl,_⟩; exact ty⟩).never run θ i.good rfl).elim
  | opened q plan fine _ ih =>
    rcases leafStop q with ⟨_,eq⟩ | run
    · cases eq
    obtain ⟨ku,kb,j⟩ := (h (P := One θ) i.made ⟨k,by rintro _ ⟨rfl,_⟩; exact ty⟩).request i.good rfl run
    obtain ⟨y,mem,z,J,η,ok,inc,e,m,g,same⟩ := shapesCover D full i.made i.good ku kb j plan fine
    have child := ih y mem z ok (θ := η) (L := J) (by rw [← same]; exact ⟨m,g⟩)
      (k.mono inc) (by rw [e.act k]; exact ty) (live.mono inc)
    rwa [e.act live,e.act k] at child

theorem TypedSub.bind (i : TypedSub s L θ v c) (x : String) {u b}
    (ku : In L 0 u) (kb : In L 0 b) (j : El s.fams (θ.act u) (θ.act b)) :
    TypedSub s L θ {v with vars := (x,u,b)::v.vars} c := by
  refine ⟨i.made.view rfl rfl ?_,i.good.view rfl rfl ?_⟩
  · intro y h; cases h with
    | head => exact ⟨ku,kb⟩
    | tail _ h => exact i.made.vars _ h
  · intro y h; cases h with
    | head => exact j
    | tail _ h => exact i.good.vars _ h

theorem TypedSub.domain (i : TypedSub s L θ v c) (ka : In L 0 a)
    {k m b e}
    (q : settleIn v.w.defs c.facts a = .ok (.pi k m b e)) :
    Ev (θ.act a) (.pi k m (θ.act b) (θ.act e)) ∧
    ∀ x u, Shut u → El s.fams u (θ.act b) →
      let z := Expr.global (freshName c.next)
      let η := SigMap.set θ (freshName c.next) u
      TypedSub s (More L c) η {v with vars := (x,z,b)::v.vars} (c.more b) ∧
      In (More L c) 0 (subst [z] e) ∧ η.act (subst [z] e) = subst [u] (θ.act e) := by
  have eq := settleSame i.good.fits.names.closed i.good.fits.defs i.good.facts q
  have kp := settleIn' (fun k t j => (i.made.known.defs k t j).2.mono i.made.plain)
    i.made.prepared.scoped q ka
  refine ⟨by unfold Agree at eq; rwa [SigMap.act] at eq,?_⟩
  intro x u sh j z η
  have ext : Ext L θ η := extSet i.made θ u
  have inc : ∀ x, L x → More L c x := fun _ => .inl
  have at_ : η.act z = u := by rw [SigMap.act]; exact setHere ..
  have more : TypedSub s (More L c) η v (c.more b) :=
    ⟨i.made.more kp.1,i.good.more i.made kp.1 j sh⟩
  refine ⟨more.bind x (.inr rfl) (kp.1.mono inc) (by rw [at_,ext.act kp.1]; exact j),
    In.subst (xs := [z]) (kp.2.mono inc) ⟨.inr rfl,trivial⟩,?_⟩
  rw [SigMap.actSub more.good.right.names.closed,List.map_cons,List.map_nil,at_,ext.act kp.2]

theorem ChecksBody.under (D : Declared s) (full : s.holes = [])
    (h : ChecksBody s readBody) (i : TypedSub s L θ v c)
    (world : v.w = base.w) (bodies : v.bodies = base.bodies)
    {ps args} (ka : In L 0 a) (ty : Ty s.fams (θ.act a)) (live : In L 0 (apps t args.reverse))
    (tree : Hints.Below base readBody t v c ps a args) :
    El s.fams (θ.act (apps t args.reverse)) (θ.act a) := by
  induction tree generalizing L θ with
  | body cov => exact h.leaves D full i world bodies ka ty live cov
  | @param a k m b e v xs args c x q _ ih =>
    obtain ⟨eq,step⟩ := i.domain ka q
    have tp := ty.conv eq
    refine (El.byApplication tp ?_).conv eq.symm
    intro u sh j
    obtain ⟨child,kb,inst⟩ := step x.name u sh j
    let η := SigMap.set θ (freshName c.next) u
    have ext : Ext L θ η := extSet i.made θ u
    have at_ : η.act (.global (freshName c.next)) = u := by rw [SigMap.act]; exact setHere ..
    have fold : apps t (Expr.global (freshName c.next)::args).reverse =
        .app (apps t args.reverse) (.global (freshName c.next)) := by simp [apps,List.foldl_append]
    have out := ih child world bodies kb (by rw [inst]; exact tp.ofPi.2 _ j)
      (by rw [fold]; exact ⟨live.mono fun _ => .inl,.inr rfl⟩)
    rwa [inst,fold,SigMap.act,ext.act live,at_] at out

theorem ChecksBody.direct (h : ChecksBody s readBody) (i : TypedSub s L θ v c)
    {p ps} (ka : In L 0 a) (ty : Ty s.fams (θ.act a))
    (q : Hints.direct readBody p ps a v c = .ok (r,d)) :
    El s.fams (θ.act r) (θ.act a) := by
  induction ps generalizing v c a r L θ with
  | nil => rw [Hints.direct] at q; exact h.atValue i ka ty q
  | cons x xs ih =>
    obtain ⟨k,m,b,e,y,run,inner,rfl⟩ := directStep q
    obtain ⟨eq,step⟩ := i.domain ka run
    have tp := ty.conv eq
    rw [SigMap.act]
    refine (El.lam tp ?_).conv eq.symm
    intro u sh j
    obtain ⟨child,kb,inst⟩ := step x.name u sh j
    have ky := directLive h.live child.made kb inner
    have out := ih child kb (by rw [inst]; exact tp.ofPi.2 _ j) inner
    rw [inst] at out
    rw [unlift ky,← runPlug,show Yuta.Metatheory.run (plug [u]) (θ.act (replace (.global (freshName c.next)) (.var 0) 0 y)) =
      (SigMap.set θ (freshName c.next) u).act y from boundAct i.good.right.names.closed sh ky]
    rwa [runPlug]

theorem ChecksBody.lambda (D : Declared s) (full : s.holes = [])
    (h : ChecksBody s readBody) (i : TypedSub s L θ v c) (H : Hints)
    {p ps body b} (ka : In L 0 a) (ty : Ty s.fams (θ.act a))
    (q : Hints.lambda H p ps body a readBody v c = .ok ((r,b),d)) :
    d = c ∧ b = a ∧ In L 0 r ∧ El s.fams (θ.act r) (θ.act a) := by
  obtain ⟨st,eq,q⟩ := Hints.lambda_sound H q
  refine ⟨st,eq,?_⟩
  rcases q with ⟨_,q⟩ | ⟨j,ls,_,run,tests⟩
  · exact ⟨directLive h.live i.made ka q,h.direct i ka ty q⟩
  · have k := j.1 L i.made
    exact ⟨k,h.under D full i rfl rfl ka ty k (Hints.under_cover run tests)⟩

#print axioms Meets.member
#print axioms ChecksBody.lambda
end Surface.Reread
