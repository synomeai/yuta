import Yuta.Kernel_Runs

/-! Erased slots cannot be addressed by generated code. This is a property
of all subprograms, including delayed bodies and unselected branches.
Source changes preserving the live structure preserve all generated programs. -/
namespace Surface.Machine
open Yuta.Term Yuta.Metatheory Yuta.Admission

/-- Two placements may disagree arbitrarily outside the live mask. -/
def AgreeLive (l : List Bool) (r q : Ren) : Prop :=
  ∀ i, l[i]? = some true → r.to i = q.to i

theorem AgreeLive.bind {l r q} (a : AgreeLive l r q) (b : Bool) :
    AgreeLive (b :: l) r.up q.up := by
  intro i h
  cases i with
  | zero => rfl
  | succ i => exact congrArg Nat.succ (a i h)

private theorem masked {r q : Ren} {c : Code} (b : Bool)
    (h : c.rename r = c.rename q) :
    Code.rename r (if b then c else .absent) =
      Code.rename q (if b then c else .absent) := by
  cases b
  · simp [Code.rename]
  · exact h

theorem Emits.noninterference {d s l t c} (h : Emits d s l t c) :
    ∀ {r q}, AgreeLive l r q → c.rename r = c.rename q := by
  induction h using Generates.rec
    (motive_2 := fun _ l _ _ _ cs _ => ∀ {r q}, AgreeLive l r q →
      cs.map (Code.rename r) = cs.map (Code.rename q)) <;>
    (first | intro r q a | rename_i r q a)
  all_goals try dsimp only [Emission.instructions]
  case slot =>
    split
    · rename_i hit
      rw [Code.rename,Code.rename,a _ (eq_of_beq hit)]
    · simp [Code.rename]
  case lam ih => rw [Code.rename,Code.rename,ih (a.bind _)]
  case redex b x =>
    simp only [Code.rename,b (a.bind _),masked _ (x a)]
  case app f x => simp only [Code.rename,f a,masked _ (x a)]
  case pack x y => simp only [Code.rename,masked _ (x a),masked _ (y a)]
  case unpack x b => rw [Code.rename,Code.rename,x a,b ((a.bind _).bind _)]
  case node ih => rw [Code.rename,Code.rename,ih a]
  case elim len _ _ bs x =>
    rw [Code.rename,Code.rename,x a]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map]
    simp only [List.length_map] at hi
    exact bs i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi) a
  case cons x xs => simp only [List.map_cons,masked _ (x a),xs a]
  all_goals simp [Code.rename]

open Yuta.Observation
section Frames
variable {Body : Type} {R : Execution Body} {D : Fams} {S : Scope}
  {g : List (WithBody Body)} {live : List Bool} {r : Sub} {t : Expr} {u : Uses}

/-- Keep every slot with runtime demand. All other entries may be
independently replaced by absence, even when logically required. -/
theorem FrameFor.eraseUnused (f : FrameFor R D true live g S r (Asked S t u))
    (keep : Nat → Bool) (safe : ∀ i, used u i → keep i = true) :
    FrameFor R D true live
      (g.mapIdx fun i v => if keep i then v else .absent) S r (Asked S t u) := by
  refine ⟨?_,f.typed,fun i on h => by simpa using f.slot i on h,?_⟩
  · intro i v hit
    rw [List.getElem?_mapIdx,Option.map_eq_some_iff] at hit
    obtain ⟨w,hw,rfl⟩ := hit
    split
    · exact f.loose i w hw
    · exact .absent
  · intro i v on h hit
    exact f.full i v on h (by simpa [List.getElem?_mapIdx,safe i h.1] using hit)

/-- Erasing logical-only inputs preserves every eventual observation.
The two runs may require different depths and capture different frames. -/
theorem FrameFor.noninterference (f : FrameFor R D true live g S r (Asked S t u))
    (keep : Nat → Bool) (safe : ∀ i, used u i → keep i = true)
    (sig : Yuta.Typing.Tidy D.sig) {a c}
    (ty : Yuta.Typing.Types D.sig [] (place (run r ∘ S.sub) t) a)
    (sn : SN (place (run r ∘ S.sub) t))
    (ad : Admit D S true t u) (gen : Generates R.ops D.sig S live t c) :
    ∃ v w n, (∀ m ≥ n, R.eval m g c = .ok v ∧
      R.eval m (g.mapIdx fun i x => if keep i then x else .absent) c = .ok w) ∧
      ∀ l b, viewAt (families D.sig) l v = .ok b ↔ viewAt (families D.sig) l w = .ok b := by
  have ev := (allFor (R := R) sig sn.below.transGen).1
  obtain ⟨v,hv,n,h⟩ := ev true live g S r u t c a rfl gen ty ad f
  obtain ⟨w,hw,k,j⟩ := ev true live _ S r u t c a rfl gen ty ad (f.eraseUnused keep safe)
  exact ⟨v,w,max n k,fun m le => ⟨h m (by omega),j m (by omega)⟩,
    hv.sameView hw sn (.refl _)⟩

end Frames

/-! Source-level agreement. The two scopes can differ, in particular
under a visible substitution. No generated code or evaluation result
occurs in these premises. Only live children require a comparison. -/
mutual
inductive SameRuntime (d : Yuta.Typing.Sig) : Scope → Expr → Scope → Expr → Prop where
  | refl : SameRuntime d s t s t
  | erased : Direct.erased t → Direct.erased t' → SameRuntime d s t r t'
  | slot : SameRuntime d s (.var i) r (.var i)
  | lam : b.live = b'.live →
      SameRuntime d (s.bind ⟨b,s.at_ a⟩) e (r.bind ⟨b',r.at_ a'⟩) e' →
      SameRuntime d s (.lam k b a e) r (.lam k' b' a' e')
  | beta : b.live = b'.live → betaDemand b e = betaDemand b' e' →
      SameRuntime d (s.put b (s.at_ x)) e (r.put b' (r.at_ y)) e' →
      (betaDemand b e = true → SameRuntime d s x r y) →
      SameRuntime d s (.app (.lam k b a e) x) r (.app (.lam k' b' a' e') y)
  | app : IsLambda f = false → IsLambda g = false →
      Yuta.Typing.Types d s.ctx (s.at_ f) (.pi k b A B) →
      Yuta.Typing.Types d r.ctx (r.at_ g) (.pi k' b' A' B') →
      b.live = b'.live → SameRuntime d s f r g →
      (b.live = true → SameRuntime d s x r y) →
      SameRuntime d s (.app f x) r (.app g y)
  | pack : Join (s.at_ a) (.sigma b c A B) → Join (r.at_ a') (.sigma b' c' A' B') →
      b.live = b'.live → c.live = c'.live →
      (b.live = true → SameRuntime d s x r x') → (c.live = true → SameRuntime d s y r y') →
      SameRuntime d s (.pack a x y) r (.pack a' x' y')
  | split : SameRuntime d s x r y →
      (∀ {b c A B b' c' A' B'}, Yuta.Typing.Types d s.ctx (s.at_ x) (.sigma b c A B) →
        Yuta.Typing.Types d r.ctx (r.at_ y) (.sigma b' c' A' B') →
        SameRuntime d ((s.bind ⟨b,A⟩).bind ⟨c,B⟩) e ((r.bind ⟨b',A'⟩).bind ⟨c',B'⟩) e') →
      SameRuntime d s (.split x m e) r (.split y m' e')
  | node : d.find k = some f → f.shape.rows[i]? = some row →
      SameFields d s r k row.fields xs ys →
      SameRuntime d s (.intro k i xs) r (.intro k i ys)
  | elim : List.length bs = List.length bs' →
      (∀ (i : Nat) a b, bs[i]? = some a → bs'[i]? = some b → SameRuntime d s a r b) →
      SameRuntime d s x r y → SameRuntime d s (.elim k p m bs x) r (.elim k' p m' bs' y)
inductive SameFields (d : Yuta.Typing.Sig) : Scope → Scope → String → List Field → List Expr → List Expr → Prop where
  | nil : SameFields d s r k fs [] []
  | empty : SameFields d s r k [] xs ys
  | cons : ((f.binding k).mode.live = true → SameRuntime d s x r y) →
      SameFields d s r k fs xs ys → SameFields d s r k (f::fs) (x::xs) (y::ys)
end

private theorem visible_eq {α : Type} {b b' : Bool} {x y z : α}
    (e : b = b') (h : b = true → x = y) :
    (if b then x else z) = (if b' then y else z) := by
  subst b'; split <;> first | rfl | apply h; assumption

private theorem Generates.blank {α} {o : Emission.Ops α} {d s l t c}
    (h : Generates o d s l t c) (er : Direct.erased t) : c = o.empty := by
  cases h <;> first | rfl | contradiction

variable {d : Yuta.Typing.Sig} {s s' : Scope} {t t' : Expr}

/-- All targets agree at once, including direct closures. -/
theorem SameRuntime.generated {α : Type} (h : SameRuntime d s t s' t') (o : Emission.Ops α) :
    ∀ {l c c'}, Generates o d s l t c → Generates o d s' l t' c' → c = c' := by
  induction h using SameRuntime.rec
    (motive_2 := fun s r k fs xs ys _ => ∀ {l cs ds},
      GeneratesFields o d s l k fs xs cs → GeneratesFields o d r l k fs ys ds → cs = ds) <;>
    (first | intro l c c' left right | rename_i l c c' left right)
  case refl => exact left.unique right
  case erased a b => exact (left.blank a).trans (right.blank b).symm
  case slot => cases left; cases right; rfl
  case lam eq _ ih =>
    cases left with | lam a =>
    cases right with | lam b =>
    rw [eq] at a
    rw [ih a b]
  case beta eq pick _ _ body arg =>
    cases left with
    | app => contradiction
    | redex a x =>
      cases right with
      | app => contradiction
      | redex b y =>
        rw [eq] at a
        rw [body a b,visible_eq pick (fun h => arg h x y)]
  case app no no' j k eq _ _ fn arg =>
    cases left with
    | redex => contradiction
    | app _ p a x =>
      cases right with
      | redex => contradiction
      | app _ q b y =>
        cases (Yuta.Typing.typeUnique p j).pi.2.1
        cases (Yuta.Typing.typeUnique q k).pi.2.1
        rw [fn a b,visible_eq eq (fun h => arg h x y)]
  case pack j k l r _ _ x y =>
    cases left with | pack p a b =>
    cases right with | pack q c e =>
    obtain ⟨rfl,rfl,_⟩ := (p.symm.trans j).sigma
    obtain ⟨rfl,rfl,_⟩ := (q.symm.trans k).sigma
    rw [visible_eq l (fun h => x h a c),visible_eq r (fun h => y h b e),l,r]
  case split x e =>
    cases left with | unpack p a b =>
    cases right with | unpack q c z =>
    rw [x a c,e p q b z]
  case node p q _ ih =>
    cases left with | node f a x =>
    cases right with | node g b y =>
    cases Option.some.inj (p.symm.trans f)
    cases Option.some.inj (p.symm.trans g)
    cases Option.some.inj (q.symm.trans a)
    cases Option.some.inj (q.symm.trans b)
    rw [ih x y]
  case elim len _ _ arms x =>
    cases left with | elim n bs a =>
    cases right with | elim m cs b =>
    rw [x a b]
    congr 1
    apply List.ext_getElem (by omega)
    intro i hi hj
    exact arms i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
      (bs i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi))
      (cs i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hj))
  case nil | empty => cases left <;> cases right <;> rfl
  case cons x xs =>
    cases left with | cons a b =>
    cases right with | cons c e =>
    rw [xs b e,visible_eq rfl (fun h => x h a c)]

/-- An erased direct argument has no obligations of its own. The body
must still agree in the two substituted scopes. -/
theorem SameRuntime.erasedBeta {b b' : YutaUsage.Grant} {k k' a a' e e' x y}
    (bx : b.live = false) (by' : b'.live = false)
    (body : SameRuntime d (s.put b (s.at_ x)) e (s'.put b' (s'.at_ y)) e') :
    SameRuntime d s (.app (.lam k b a e) x) s' (.app (.lam k' b' a' e') y) :=
  .beta (bx.trans by'.symm) (by simp [betaDemand,bx,by']) body (by simp [betaDemand,bx])

theorem SameRuntime.build {l r q} (h : SameRuntime d s t s' t')
    (x : Direct.Output d s t) (y : Direct.Output d s' t')
    (a : AgreeLive l r q) {z : Emission.Target} (o : Emission.Ops z.Out) :
    x.build l r o = y.build l q o := by
  rw [x.correct,y.correct,(x.emits l).noninterference a,
    h.generated Emission.instructions (x.emits l) (y.emits l)]

/-- The same guarantee holds for direct closures without reifying code
at runtime. The two builders may come from independent checks. -/
theorem Direct.Output.noninterference {d s t l r q} (x y : Output d s t)
    (a : AgreeLive l r q) {z : Emission.Target} (o : Emission.Ops z.Out) :
    x.build l r o = y.build l q o :=
  SameRuntime.build .refl x y a o

/-- Cost models on emitted programs include deterministic traces and
the complete depth-indexed evaluation, including exhaustion. -/
theorem SameRuntime.cost {α β : Type} {o : Emission.Ops α} {l c c'}
    (h : SameRuntime d s t s' t') (left : Generates o d s l t c)
    (right : Generates o d s' l t' c') (observe : α → β) :
    observe c = observe c' := congrArg observe (h.generated o left right)

variable {Body : Type} {R : Execution Body}

theorem SameRuntime.eval {l c c'} (h : SameRuntime d s t s' t')
    (left : Generates R.ops d s l t c) (right : Generates R.ops d s' l t' c')
    (fuel : Nat) (env : List (WithBody Body)) :
    R.eval fuel env c = R.eval fuel env c' :=
  h.cost left right (R.eval fuel env)

/-- A typed ordinary call is determined by its callee alone when the
parameter is erased. This equality holds before choosing an evaluator. -/
theorem Generates.erasedCall {α : Type} {o : Emission.Ops α} {d : Yuta.Typing.Sig} {s : Scope} {l f x k b A B u c}
    (no : IsLambda f = false) (fn : Yuta.Typing.Types d s.ctx (s.at_ f) (.pi k b A B))
    (dead : b.live = false) (callee : Generates o d s l f u)
    (call : Generates o d s l (.app f x) c) : c = o.call u o.empty := by
  cases call with
  | redex => contradiction
  | app _ j h _ =>
    cases (Yuta.Typing.typeUnique j fn).pi.2.1
    simp only [callee.unique h,dead,Bool.false_eq_true,ite_false]

/-- Equality includes depth exhaustion. Any deterministic cost observation
on the emitted program also agrees, independently of the argument's size. -/
theorem Generates.cost_noninterference {α β : Type} {o : Emission.Ops α}
    {d : Yuta.Typing.Sig} {s : Scope} {l f x y k b A B c c'}
    (no : IsLambda f = false) (fn : Yuta.Typing.Types d s.ctx (s.at_ f) (.pi k b A B))
    (dead : b.live = false) (left : Generates o d s l (.app f x) c)
    (right : Generates o d s l (.app f y) c') (observe : α → β) :
    observe c = observe c' := by
  exact (SameRuntime.app no no fn fn rfl .refl (by simp [dead])).cost left right observe

theorem Execution.erasedCall {d : Yuta.Typing.Sig} {s : Scope} {l f x y k b A B c c'}
    (no : IsLambda f = false) (fn : Yuta.Typing.Types d s.ctx (s.at_ f) (.pi k b A B))
    (dead : b.live = false) (left : Generates R.ops d s l (.app f x) c)
    (right : Generates R.ops d s l (.app f y) c') (fuel : Nat) (env : List (WithBody Body)) :
    R.eval fuel env c = R.eval fuel env c' :=
  left.cost_noninterference no fn dead right (R.eval fuel env)


/-! Sufficient conditions on the sites where the checker reads types
to select instructions. Motives, indices and type formers are erased.
There is no restriction on the values of variables as such. -/
/-- Pair construction needs only the two runtime flags. Field
types and the logical channels of the modes may change. -/
def SameLayout (a a' : Expr) : Prop :=
  ∀ b c A B, Join a (.sigma b c A B) →
    ∃ b' c' A' B', Join a' (.sigma b' c' A' B') ∧ b.live = b'.live ∧ c.live = c'.live

theorem SameLayout.ofJoin {a a'} (j : Join a a') : SameLayout a a' :=
  fun _ _ _ _ u => ⟨_,_,_,_,j.symm.trans u,rfl,rfl⟩

theorem SameLayout.iff_of_join {a a' b c b' c' A B A' B'}
    (left : Join a (.sigma b c A B)) (right : Join a' (.sigma b' c' A' B')) :
    SameLayout a a' ↔ b.live = b'.live ∧ c.live = c'.live := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,j,hb,hc⟩ := h _ _ _ _ left
    obtain ⟨rfl,rfl,_,_⟩ := (right.symm.trans j).sigma
    exact ⟨hb,hc⟩
  · intro h _ _ _ _ j
    obtain ⟨rfl,rfl,_,_⟩ := (left.symm.trans j).sigma
    exact ⟨_,_,_,_,right,h⟩

/-- This condition is exact for pairs when the fields agree. -/
theorem Emits.layout_iff {l a a' x y x' y' c c'}
    (left : Emits d s l (.pack a x y) c) (right : Emits d s' l (.pack a' x' y') c')
    (hx : SameRuntime d s x s' x') (hy : SameRuntime d s y s' y') :
    SameLayout (s.at_ a) (s'.at_ a') ↔ c = c' := by
  cases left with | pack j u v =>
  cases right with | pack k w z =>
  rw [SameLayout.iff_of_join j k,hx.generated _ u w,hy.generated _ v z]
  simp only [Emission.instructions,Code.pair.injEq]
  exact ⟨fun ⟨p,q⟩ => by rw [p,q]; simp,fun h => ⟨h.1,h.2.1⟩⟩

mutual
def Stable (p q : Sub) : Expr → Prop
  | .lam _ _ a e => Join (place p a) (place q a) ∧ Stable (up p) (up q) e
  | .app (.lam _ b _ e) x =>
    Stable (Sub.put p (place p x)) (Sub.put q (place q x)) e ∧
      (betaDemand b e = true → Stable p q x)
  | .app f x => place p f = place q f ∧ Stable p q f ∧ Stable p q x
  | .pack a x y => SameLayout (place p a) (place q a) ∧ Stable p q x ∧ Stable p q y
  | .split x _ e => place p x = place q x ∧ Stable p q x ∧ Stable (up (up p)) (up (up q)) e
  | .intro _ _ xs => StableAll p q xs
  | .elim _ _ _ bs x => StableAll p q bs ∧ Stable p q x
  | _ => True
def StableAll (p q : Sub) : List Expr → Prop
  | [] => True
  | x::xs => Stable p q x ∧ StableAll p q xs
end

private theorem StableAll.atIndex {p q xs} (a : StableAll p q xs) {i : Nat} {x}
    (e : xs[i]? = some x) : Stable p q x := by
  induction xs generalizing i with
  | nil => simp at e
  | cons y ys ih =>
    rw [StableAll] at a
    cases i with
    | zero => cases e; exact a.1
    | succ i => exact ih a.2 (i := i) e

private theorem Generates.stable {α} {o : Emission.Ops α} {l c}
    (ok : Yuta.Typing.Tidy d) (g : Generates o d s l t c) :
    ∀ {g} {r : Scope}, Yuta.Typing.Retypes s.ctx g → Yuta.Typing.Retypes s.ctx r.ctx →
      Stable s.sub r.sub t → SameRuntime d {s with ctx := g} t r t := by
  induction g using Generates.rec
    (motive_2 := fun s _ k fs xs _ _ => ∀ {g} {r : Scope}, Yuta.Typing.Retypes s.ctx g → Yuta.Typing.Retypes s.ctx r.ctx →
      StableAll s.sub r.sub xs → SameFields d {s with ctx := g} r k fs xs xs) <;>
    (first | intro g r z w h | rename_i g r z w h)
  case slot => exact .slot
  case univ | pi | sigma | fam => exact .erased trivial trivial
  case lam ih =>
    rw [Stable] at h
    exact .lam rfl (ih (z.cons (.refl _)) (w.cons h.1) h.2)
  case redex body arg =>
    rw [Stable] at h
    exact .beta rfl rfl (body z w h.1) (fun live => arg z w (h.2 live))
  case app no j _ _ f x =>
    rw [Stable.eq_3 _ _ _ _ (by rintro _ _ _ _ rfl; contradiction)] at h
    exact .app no no (z.typed ok j) (by unfold Scope.at_; rw [← h.1]; exact w.typed ok j)
      rfl (f z w h.2.1) (fun _ => x z w h.2.2)
  case pack j _ _ x y =>
    rw [Stable] at h
    obtain ⟨_,_,_,_,q,hb,hc⟩ := h.1 _ _ _ _ j
    exact .pack j q hb hc (fun _ => x z w h.2.1) (fun _ => y z w h.2.2)
  case unpack j _ _ x body =>
    rw [Stable] at h
    refine .split (x z w h.2.1) ?_
    intro b c A B b' c' A' B' u v
    obtain ⟨rfl,rfl,a,z0⟩ := (Yuta.Typing.typeUnique (z.typed ok j) u).sigma
    unfold Scope.at_ at v
    rw [← h.1] at v
    obtain ⟨rfl,rfl,a',z'⟩ := (Yuta.Typing.typeUnique (w.typed ok j) v).sigma
    exact body ((z.cons a).cons z0) ((w.cons a').cons z') h.2.2
  case node p q _ ih =>
    rw [Stable] at h
    exact .node p q (ih z w h)
  case elim len _ _ arms x =>
    rw [Stable] at h
    refine .elim rfl ?_ (x z w h.2)
    intro i a b e f
    cases Option.some.inj (e.symm.trans f)
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp e
    exact arms i a _ e (List.getElem?_eq_getElem (by omega)) z w (h.1.atIndex e)
  case nil => exact .nil
  case empty => exact .empty
  case cons x xs =>
    rw [StableAll] at h
    exact .cons (fun _ => x z w h.1) (xs z w h.2)

/-- One usage derivation suffices. No typing or generation assumption on
the second term is needed to construct the comparison. -/
theorem Stable.same {D : Fams} {on u} (h : Stable s.sub s'.sub t)
    (ok : Yuta.Typing.Tidy D.sig) (ad : Admit D s on t u) (w : Yuta.Typing.Retypes s.ctx s'.ctx) :
    SameRuntime D.sig s t s' t := by
  obtain ⟨a⟩ := ad.output
  exact (a.emits []).stable ok Yuta.Typing.Retypes.refl w h

/-- Erased beta substitution is transparent whenever the body's
type-directed choices are stable. Only the left call needs a derivation. -/
theorem Stable.beta {D : Fams} {b : YutaUsage.Grant} {k a e x y on u}
    (h : Stable (Sub.put s.sub (s.at_ x)) (Sub.put s.sub (s.at_ y)) e)
    (ok : Yuta.Typing.Tidy D.sig) (dead : b.live = false)
    (ad : Admit D s on (.app (.lam k b a e) x) u) :
    SameRuntime D.sig s (.app (.lam k b a e) x) s (.app (.lam k b a e) y) := by
  apply SameRuntime.erasedBeta dead dead
  cases ad with
  | useApp no => contradiction
  | useRedex _ _ _ _ _ _ body _ =>
    exact Stable.same (s' := s.put b (s.at_ y)) h ok body Yuta.Typing.Retypes.refl

/-- A direct theorem on the two actual checker outputs, including
closure targets and arbitrary legal placements. -/
theorem Stable.checked {D : Fams} {b : YutaUsage.Grant} {k a e x y l r q}
    (h : Stable (Sub.put s.sub (s.at_ x)) (Sub.put s.sub (s.at_ y)) e)
    (ok : Yuta.Typing.Tidy D.sig) (dead : b.live = false)
    (left : Issued D s (.app (.lam k b a e) x))
    (right : Issued D s (.app (.lam k b a e) y))
    (rename : AgreeLive l r q) {z : Emission.Target} (o : Emission.Ops z.Out) :
    left.output.build l r o = right.output.build l q o :=
  (h.beta ok dead left.admit).build left.output right.output rename o

section Demand
variable {D : Fams} {b : YutaUsage.Grant} {x e : Expr}

/-- Read only the first sparse entry. A zero runtime component wins
even when the binder occurs in a logical position. The raw occurrence
test remains necessary for the converse (unused reusable arguments). -/
@[inline] def needsOperand (bill : Sparse) (e : Expr) : Bool :=
  (bill.den 0).get 1 != 0 && (free e).headD false

theorem needsOperand_iff {bill : Sparse} :
    needsOperand bill e = true ↔ used bill.den 0 ∧ Reads e 0 := by
  unfold needsOperand; rw [headAt]; simp [used,Reads]

/-- The candidate decision is a refinement of the current emitter:
it cannot introduce a new evaluation. -/
theorem needsOperand_refines {bill : Sparse} (fits : YutaUsage.Fits b (bill.den 0))
    (h : needsOperand bill e = true) : betaDemand b e = true := by
  obtain ⟨paid,read⟩ := needsOperand_iff.mp h
  rw [betaDemand,fitsLive fits paid,Bool.true_and,headAt]; exact read

/-- Reuse the body theorem, with an absent slot for a zero-demand
argument. No generation or normalization of the operand is required. -/
theorem Execution.skipOperand {live g r a c} {bill : Sparse}
    (sig : Yuta.Typing.Tidy D.sig)
    (off : needsOperand bill e = false)
    (ad : Admit D (s.put b (s.at_ x)) true e bill.den)
    (gen : Generates R.ops D.sig (s.put b (s.at_ x)) (b.live::live) e c)
    (ty : Yuta.Typing.Types D.sig [] (place (run r ∘ (s.put b (s.at_ x)).sub) e) a)
    (sn : SN (place (run r ∘ (s.put b (s.at_ x)).sub) e))
    (fr : FrameFor R D true live g s r
      (fun i => Asked (s.put b (s.at_ x)) e bill.den (i+1))) :
    Runs (fun m => R.eval m g (R.ops.beta c R.ops.empty))
      (fun w => HoldsFor R D true w (place (run r ∘ (s.put b (s.at_ x)).sub) e)) := by
  refine Runs.succ ?_
  simp only [R.beta,R.call]
  refine Runs.bind (P := fun w => w = .fn g c) ?_ fun _ hf => ?_
  · exact Runs.succ (by simp only [R.close]; exact .of rfl)
  subst hf
  refine Runs.bind (P := fun w => w = .absent) ?_ fun _ hv => ?_
  · exact Runs.succ (by simp only [R.empty]; exact .of rfl)
  subst hv
  simp only [enter]
  apply (allFor (R := R) sig sn.below.transGen).1 true _ _ _ _ _ _ _ _ rfl gen ty ad
  exact fr.given .absent (fun _ h => h) (fun _ h =>
    False.elim (Bool.false_ne_true (off.symm.trans (needsOperand_iff.mpr ⟨h.1,h.2.1⟩))))

/-- Specialize when the checked body's bill is available. No mask, code
traversal or target-side demand check is required. -/
@[inline] def betaWithBill {α : Type} (o : Emission.Ops α) (bill : Sparse)
    (e : Expr) (body : α) (arg : Thunk α) : α :=
  o.beta body (if needsOperand bill e then arg.get else o.empty)

/-- Even raw occurrence tests may differ when neither body demands
the operand. Equality is before evaluation and holds for every target. -/
theorem SameRuntime.betaWithBill_eq {α : Type} {o : Emission.Ops α} {u v : Sparse}
    {l c c'} (h : SameRuntime d s t s' t')
    (left : Generates o d s l t c) (right : Generates o d s' l t' c')
    (hu : ¬ used u.den 0) (hv : ¬ used v.den 0) (x y : Thunk α) :
    betaWithBill o u t c x = betaWithBill o v t' c' y := by
  simp [betaWithBill,needsOperand_iff,hu,hv,h.generated o left right]

theorem Execution.betaWithBill_sound {live g r a c} {k A u}
    (sig : Yuta.Typing.Tidy D.sig) (arg : Thunk Body)
    (q : Issued D (s.put b (s.at_ x)) e)
    (ad : Admit D s true (.app (.lam k b A e) x) (plus (times b.weight u) (tail q.cost.den)))
    (gen : Generates R.ops D.sig (s.put b (s.at_ x)) (b.live::live) e c)
    (operand : needsOperand q.cost e = true → Generates R.ops D.sig s live x arg.get)
    (ty : Yuta.Typing.Types D.sig [] (place (run r ∘ s.sub) (.app (.lam k b A e) x)) a)
    (sn : SN (place (run r ∘ s.sub) (.app (.lam k b A e) x)))
    (fr : FrameFor R D true live g s r
      (Asked s (.app (.lam k b A e) x) (plus (times b.weight u) (tail q.cost.den)))) :
    Runs (fun m => R.eval m g (betaWithBill R.ops q.cost e c arg))
      (fun w => HoldsFor R D true w (place (run r ∘ s.sub) (.app (.lam k b A e) x))) := by
  have fit : YutaUsage.Fits b (q.cost.den 0) := q.budget 0 ⟨b,.univ 0⟩ rfl
  unfold betaWithBill
  by_cases h : needsOperand q.cost e = true
  · rw [ite_eq_left h]
    have eq : (if betaDemand b e then arg.get else R.ops.empty) = arg.get :=
      ite_eq_left (needsOperand_refines fit h)
    rw [← eq]
    exact (allFor sig sn.below.transGen).1 _ _ _ _ _ _ _ _ _ rfl (.redex gen (operand h)) ty ad fr
  · rw [ite_eq_right h]
    have sub : run r ∘ (s.put b (s.at_ x)).sub =
        Sub.put (run r ∘ s.sub) (place (run r ∘ s.sub) x) := by
      rw [← runPlace]; exact runPut ..
    rw [place,← sub] at ty sn ⊢
    apply Execution.skipOperand sig (by simpa using h) q.admit gen ty sn
    exact fr.use id (fun _ i p =>
      ⟨used.right p.1, readsRedex.mpr (.inl p.2.1),by simpa [Scope.put] using p.2.2⟩)
end Demand
end Surface.Machine
