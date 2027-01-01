import Yuta.Kernel_Names
import Yuta.Kernel_Walk

/-! Code and result origins under a change of slots. The expanded terms
move by substitution, the visible slots only by renaming. -/
namespace Surface.Machine
open Yuta.Term Yuta.Metatheory Yuta.Admission

/-! ### The names in a term -/

/-- `t` asks for the name `i`. -/
def Reads (t : Expr) (i : Nat) : Prop := (free t).getD i false = true

theorem eitherAt (a b : List Bool) (i : Nat) : (either a b).getD i false = (a.getD i false || b.getD i false) := by
  induction a generalizing b i with
  | nil => rw [either]; simp
  | cons x a ih =>
    cases b with
    | nil => rw [either]; simp; simp
    | cons y b => rw [either]; cases i <;> simp_all
theorem tailAt (a : List Bool) (i : Nat) : a.tail.getD i false = a.getD (i+1) false := by cases a <;> simp
theorem headAt (a : List Bool) : a.headD false = a.getD 0 false := by cases a <;> simp

theorem freeAllAt (xs : List Expr) (i : Nat) : (freeAll xs).getD i false = true ↔ ∃ x ∈ xs, Reads x i := by
  induction xs with
  | nil => simp [freeAll]
  | cons x xs ih => rw [freeAll,eitherAt,Bool.or_eq_true,ih]; simp [Reads]

theorem readsVar {i j} : Reads (.var j) i ↔ i = j := by
  unfold Reads; rw [free]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append,List.length_replicate,List.getElem?_replicate]
  split
  · rename_i h; simp; omega
  · rename_i h
    by_cases e : i = j
    · subst e; simp
    · have : ([true] : List Bool)[i-j]? = none := List.getElem?_eq_none (by simp; omega)
      simp [this,e]
theorem readsLam {k b a t i} : Reads (.lam k b a t) i ↔ Reads a i ∨ Reads t (i+1) := by unfold Reads; rw [free,eitherAt,tailAt,Bool.or_eq_true]
theorem readsPi {k b a t i} : Reads (.pi k b a t) i ↔ Reads a i ∨ Reads t (i+1) := by unfold Reads; rw [free,eitherAt,tailAt,Bool.or_eq_true]
theorem readsSigma {b c a t i} : Reads (.sigma b c a t) i ↔ Reads a i ∨ Reads t (i+1) := by unfold Reads; rw [free,eitherAt,tailAt,Bool.or_eq_true]
theorem readsRedex {k b a t x i} : Reads (.app (.lam k b a t) x) i ↔ Reads t (i+1) ∨ Reads t 0 ∧ Reads x i := by
  unfold Reads; rw [free]; simp only [headAt]
  split
  · rename_i h; rw [eitherAt,tailAt,Bool.or_eq_true]; exact ⟨fun q => q.symm.imp_right fun q => ⟨h,q⟩,fun q => (q.imp_right And.right).symm⟩
  · rename_i h; rw [tailAt]; exact ⟨.inl,fun q => q.resolve_right fun q => h q.1⟩
theorem readsApp {f x i} (no : Yuta.Admission.IsLambda f = false) : Reads (.app f x) i ↔ Reads f i ∨ Reads x i := by
  unfold Reads; rw [free.eq_8 _ _ (by rintro k b a e rfl; contradiction),eitherAt,Bool.or_eq_true]
theorem readsPack {a x y i} : Reads (.pack a x y) i ↔ Reads a i ∨ Reads x i ∨ Reads y i := by
  unfold Reads; rw [free,eitherAt,eitherAt,Bool.or_eq_true,Bool.or_eq_true]
theorem readsSplit {x m t i} : Reads (.split x m t) i ↔ Reads x i ∨ Reads m (i+1) ∨ Reads t (i+2) := by
  unfold Reads; rw [free,eitherAt,eitherAt,tailAt,tailAt,tailAt,Bool.or_eq_true,Bool.or_eq_true]
theorem readsFam {k xs i} : Reads (.fam k xs) i ↔ ∃ x ∈ xs, Reads x i := by rw [← freeAllAt]; unfold Reads; rw [free]
theorem readsIntro {k j xs i} : Reads (.intro k j xs) i ↔ ∃ x ∈ xs, Reads x i := by rw [← freeAllAt]; unfold Reads; rw [free]
theorem readsElim {k p m bs x i} : Reads (.elim k p m bs x) i ↔ Reads x i ∨ Reads m i ∨ ∃ b ∈ bs, Reads b i := by
  rw [← freeAllAt]; unfold Reads; rw [free,eitherAt,eitherAt,Bool.or_eq_true,Bool.or_eq_true]

-- For live redexes the emitter also checks whether the slot occurs.
theorem readsRename (t : Expr) : ∀ (r : Ren) i, Reads (run r.sub t) (r.to i) ↔ Reads t i := by
  induction t using free.induct
    (motive_2 := fun xs => ∀ (r : Ren) i,
      (∃ x ∈ xs.map (run r.sub), Reads x (r.to i)) ↔ ∃ x ∈ xs, Reads x i) with
  | case1 j =>
    intro r i
    rw [runVar,Ren.sub,readsVar,readsVar]
    exact (Function.LeftInverse.injective (f := r.to) (g := fun j => (r.back j).getD 0)
      (by intro k; simp [r.hit])).eq_iff
  | case2 | case3 => intros; simp [Reads,free]
  | case4 _ _ _ _ a b | case5 _ _ _ _ a b | case6 _ _ _ _ a b =>
    intro r i
    simp only [runPi,runLam,runSigma,Ren.upSub,readsPi,readsLam,readsSigma,a r i,
      show r.to i+1 = r.up.to (i+1) from rfl,b r.up (i+1)]
  | case7 _ _ _ _ _ _ _ b x =>
    intro r i
    rw [runApp,runLam,Ren.upSub,readsRedex,readsRedex,
      ← b r.up (i+1),← b r.up 0,← x r i]; rfl
  | case8 _ _ _ t _ _ h b =>
    intro r i
    have off : ¬ Reads t 0 := by unfold Reads; rw [← headAt]; exact h
    rw [runApp,runLam,Ren.upSub,readsRedex,readsRedex,
      show Reads (run r.up.sub t) 0 ↔ Reads t 0 from b r.up 0]
    simp only [off,false_and,or_false]; exact b r.up (i+1)
  | case9 f x h u v =>
    intro r i
    have no : IsLambda f = false := by cases f <;> first | rfl | exact (h _ _ _ _ rfl).elim
    rw [runApp,readsApp (by rw [lambdaRen,no]),readsApp no,u,v]
  | case11 _ _ _ f m b =>
    intro r i
    rw [runSplit,Ren.upSub,Ren.upSub,readsSplit,readsSplit,← f r i,← m r.up (i+1),
      ← b r.up.up (i+2)]; rfl
  | case15 => simp
  | _ => intros; simp_all only [runPack,runIntro,runFam,runElim,readsPack,readsFam,
      readsIntro,readsElim,List.map_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem freeHeadRename (r : Ren) (e : Expr) :
    (free (run r.up.sub e)).headD false = (free e).headD false := by
  rw [headAt,headAt,Bool.eq_iff_iff]
  exact readsRename e r.up 0

def Root.rename (r : Ren) : Root → Root
  | .slot i => .slot (r.to i)
  | x => x

theorem Root.ofRename (r : Ren) (t : Expr) : Root.of (run r.sub t) = (Root.of t).rename r := by
  have p : place .var (run r.sub t) = run r.sub (place .var t) := by
    rw [runPlace,show run r.sub ∘ Expr.var = r.sub by funext i; exact runVar ..]
    exact placeRen _ _ r _ rfl
  unfold Root.of
  rw [p]
  cases place .var t <;> simp [Root.head,Root.rename,runVar,Ren.sub]

theorem Root.afterRename (n : Nat) (t : Expr) (r : Ren) :
    after n (run r.sub t) = (after n t).rename r := by
  induction n generalizing t r with
  | zero => exact ofRename r t
  | succ n ih =>
    cases t <;> simp [after,runVar,Ren.sub,Ren.upSub,Root.rename]
    rename_i k b a t
    rw [ih]
    cases after n t with
    | slot i => cases i <;> rfl
    | _ => rfl

private theorem afterRename (xs : List Bool) (t : Expr) (r : Ren) :
    afterArgs xs (Yuta.Metatheory.run r.sub t) = (afterArgs xs t).rename r := by
  induction xs generalizing t r with
  | nil => exact Root.ofRename r t
  | cons b xs ih =>
    cases t <;> simp [afterArgs,runVar,Ren.sub,Ren.upSub,Root.rename]
    rename_i k l a t
    rw [ih]
    cases afterArgs xs t with
    | slot i => cases i <;> cases b <;> rfl
    | _ => rfl

theorem freshRename (t : Expr) (r : Ren) :
    FreshElim (Yuta.Metatheory.run r.sub t) ↔ FreshElim t := by
  cases t <;> simp [FreshElim,runVar,Ren.sub]
  rename_i key rs m bs x
  have eq (bits : List Bool) (b : Expr) :
      afterArgs (parameters true bits) (Yuta.Metatheory.run r.sub b) = .fresh ↔
      afterArgs (parameters true bits) b = .fresh := by
    rw [afterRename]
    cases afterArgs (parameters true bits) b <;> simp [Root.rename]
  constructor
  · intro h i bits b row hit
    exact (eq bits b).mp (h i bits _ row (by rw [List.getElem?_map,hit]; rfl))
  · intro h i bits b row hit
    rw [List.getElem?_map] at hit
    obtain ⟨y,ys,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (eq bits y).mpr (h i bits y row ys)

-- The binders preceding the elimination are still in scope at each exit.
def Root.inside (r : Ren) : Expr → Ren
  | .lam _ _ _ e => inside r.up e
  | _ => r

theorem Root.exitsRename (t : Expr) (r : Ren) :
    exits (run r.sub t) = (exits t).map (rename (inside r t)) := by
  induction t using Root.exits.induct generalizing r with
  | case1 _ _ _ _ ih => rw [runLam,Ren.upSub,exits,exits,inside,ih]
  | case2 => simp [exits,inside,List.map_zipWith,List.zipWith_map_right,afterRename]
  | case3 t h k => cases t <;> first | exact (h _ _ _ _ rfl).elim | exact (k _ _ _ _ _ rfl).elim | simp [exits,runVar,Ren.sub]

-- Field numbers belong to the constructor. Only captured exits move.
def Relay.rename (r : Ren) : Relay → Relay
  | .exit x => .exit (x.rename r)
  | .child i => .child i

private def liftSlots : Nat → Ren → Ren
  | 0,r => r
  | n+1,r => liftSlots n r.up

private theorem underRename (n : Nat) (t : Expr) (r : Ren) :
    Root.under n (run r.sub t) = (Root.under n t).rename (liftSlots n r) := by
  induction n generalizing t r with
  | zero => exact Root.ofRename r t
  | succ n ih =>
    cases t <;> simp [Root.under,runVar,Ren.sub,Ren.upSub,Root.rename]
    exact ih _ _

private theorem relayRename (bits : List Bool) (x : Root) (r : Ren) :
    bits.foldr Relay.add (.exit (x.rename (liftSlots (Root.arity bits) r))) =
      (bits.foldr Relay.add (.exit x)).rename r := by
  induction bits generalizing r with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change Relay.add false (bs.foldr Relay.add (.exit (x.rename (liftSlots (Root.arity bs) r.up)))) = _
      rw [ih,List.foldr_cons]
      cases bs.foldr Relay.add (.exit x) with
      | child => rfl
      | exit a => cases a with
        | slot i => cases i <;> rfl
        | _ => rfl
    · change Relay.add true (bs.foldr Relay.add (.exit (x.rename (liftSlots (Root.arity bs) r.up.up)))) = _
      rw [ih,List.foldr_cons]
      cases bs.foldr Relay.add (.exit x) with
      | child => rfl
      | exit a => cases a with
        | slot i => cases i with
          | zero => rfl
          | succ j => cases j <;> rfl
        | _ => rfl

theorem Relay.tableRename (t : Expr) (r : Ren) :
    table (run r.sub t) = (table t).map (rename r) := by
  cases t <;> simp [table,runVar,Ren.sub,List.map_zipWith,List.zipWith_map_right,
    Relay.of,underRename,relayRename]

private theorem renameIf (r : Ren) (b : Bool) (c : Code) :
    Code.rename r (if b then c else .absent) = if b then Code.rename r c else .absent := by
  cases b <;> simp [Code.rename]

private structure Along (d : Yuta.Typing.Sig) (r : Ren) (σ : Sub)
    (s : Scope) (l : List Bool) (s' : Scope) (l' : List Bool) : Prop where
  slots : ∀ i, l'[r.to i]? = l[i]?
  typed : Yuta.Typing.Maps d σ s.ctx s'.ctx
  move : ∀ t, s'.at_ (run r.sub t) = run σ (s.at_ t)

namespace Along
variable {d : Yuta.Typing.Sig} {r : Ren} {σ : Sub} {s s' : Scope} {l l' : List Bool}

private theorem bind (h : Along d r σ s l s' l') (ok : Yuta.Typing.Tidy d) (b : Binder) (live : Bool) :
    Along d r.up (up σ) (s.bind b) (live::l) (s'.bind (onBinder σ b)) (live::l') := by
  refine ⟨?_,Yuta.Typing.mapsNext ok h.typed b,?_⟩
  · intro i; cases i with | zero => rfl | succ i => exact h.slots i
  intro t
  unfold Scope.at_
  rw [runPlace]
  apply placeRen
  change up s'.sub ∘ r.up.to = run (up σ) ∘ up s.sub
  rw [Yuta.Metatheory.Compute.upFun]
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    have e := h.move (.var i)
    simp only [runVar,Ren.sub,Scope.at_,place] at e
    exact congrArg (Yuta.Term.lift 1) e

private theorem put (h : Along d r σ s l s' l') (b : YutaUsage.Grant) (x : Expr) :
    Along d r.up σ (s.put b (s.at_ x)) (b.live::l)
      (s'.put b (s'.at_ (run r.sub x))) (b.live::l') := by
  refine ⟨?_,h.typed,?_⟩
  · intro i; cases i with | zero => rfl | succ i => exact h.slots i
  intro t
  unfold Scope.at_
  rw [runPlace]
  apply placeRen
  funext i
  cases i with
  | zero => exact h.move x
  | succ i =>
    have e := h.move (.var i)
    simp only [runVar,Ren.sub,Scope.at_,place] at e
    exact e
end Along

variable {d : Yuta.Typing.Sig} {s : Scope} {l : List Bool} {t : Expr} {c : Code}

private theorem Emits.along (ok : Yuta.Typing.Tidy d) (h : Emits d s l t c) :
    ∀ {r σ s' l'}, Along d r σ s l s' l' → Emits d s' l' (run r.sub t) (c.rename r) := by
  induction h using Generates.rec
    (motive_2 := fun s l k fs xs cs _ => ∀ {r σ s' l'}, Along d r σ s l s' l' →
      EmitFields d s' l' k fs (xs.map (run r.sub)) (cs.map (Code.rename r))) <;>
    (first | intro r σ s' l' a | rename_i r σ s' l' a)
  all_goals try dsimp only [Emission.instructions]
  case slot =>
    rw [runVar,Ren.sub,renameIf,Code.rename,← a.slots]
    exact .slot
  case univ => rw [runUniv,Code.rename]; exact .univ
  case pi => rw [runPi,Code.rename]; exact .pi
  case sigma => rw [runSigma,Code.rename]; exact .sigma
  case fam => rw [runFam,Code.rename]; exact .fam
  case lam _ ih =>
    rw [runLam,Ren.upSub,Code.rename]
    apply Generates.lam; rw [a.move]; exact ih (a.bind ok _ _)
  case redex _ _ b x =>
    rw [runApp,runLam,Ren.upSub,Code.rename,Code.rename,renameIf,betaDemand,← freeHeadRename r]
    exact .redex (b (a.put _ _)) (x a)
  case app no j _ _ f x =>
    have k := Yuta.Typing.substitution ok j a.typed
    rw [runPi,← a.move] at k
    rw [runApp,Code.rename,renameIf]
    exact .app (by rw [lambdaRen,no]) k (f a) (x a)
  case pack j _ _ x y =>
    have k := j.runBoth σ
    rw [runSigma,← a.move] at k
    rw [runPack,Code.rename,renameIf,renameIf]
    exact .pack k (x a) (y a)
  case unpack j _ _ x b =>
    have k := Yuta.Typing.substitution ok j a.typed
    rw [runSigma,← a.move] at k
    rw [runSplit,Ren.upSub,Ren.upSub,Code.rename]
    exact .unpack k (x a) (b ((a.bind ok _ _).bind ok _ _))
  case node f row _ ih =>
    rw [runIntro,Code.rename]
    exact .node f row (ih a)
  case elim len _ _ bs x =>
    rw [runElim,Code.rename]
    refine .elim (by simpa using len) ?_ (x a)
    intro i b c eb ec
    simp only [List.getElem?_map,Option.map_eq_some_iff] at eb ec
    obtain ⟨b,eb,rfl⟩ := eb
    obtain ⟨c,ec,rfl⟩ := ec
    exact bs i b c eb ec a
  case nil => exact .nil
  case empty => exact .empty
  case cons _ _ x xs =>
    rw [List.map_cons,List.map_cons,renameIf]
    exact .cons (x a) (xs a)

theorem Emits.rename {D : Fams} {r S S'} (h : Emits D.sig S (S.names.map (·.live)) t c)
    (ok : Yuta.Typing.Tidy D.sig) (ext : Extends D r S S') :
    Emits D.sig S' (S'.names.map (·.live)) (run r.sub t) (c.rename r) := by
  obtain ⟨σ,maps,eq,_⟩ := ext.substitution
  obtain ⟨_,⟨_⟩,w⟩ := ext
  exact h.along ok (σ := σ) ⟨fun i => by simp only [List.getElem?_map,w.names,Scope.map],maps,eq⟩

theorem Direct.Output.commutes {D : Fams} {r : Ren} {S S' : Scope}
    (ok : Yuta.Typing.Tidy D.sig) (ext : Extends D r S S') (a : Direct.Output D.sig S t)
    (b : Direct.Output D.sig S' (run r.sub t)) :
    b.code (S'.names.map (·.live)) = (a.code (S.names.map (·.live))).rename r ∧
    (∀ n, Direct.result b.head n = (Direct.result a.head n).rename r) ∧
    b.exits = a.exits.map (Root.rename (Root.inside r t)) :=
  ⟨(b.emits _).unique ((a.emits _).rename ok ext),
   fun n => by rw [a.applied_eq,b.applied_eq,Root.afterRename],
   by rw [a.exits_eq,b.exits_eq,Root.exitsRename]⟩

end Surface.Machine

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Surface.Machine
variable {D : Fams} {S S' : Scope} {r : Ren} {t : Expr}

/-- Compare the two actual emitting derivations. Use denotation for sparse
costs, since distinct gaps may encode the same zero. -/
def Issued.Transports (r : Ren) (a : Issued D S t) (b : Issued D S' (run r.sub t)) : Prop :=
    (∃ σ, (∀ x, S'.at_ (run r.sub x) = run σ (S.at_ x)) ∧ Join b.ty (run σ a.ty)) ∧
    b.cost.den = r.pull a.cost.den ∧
    b.output.code (S'.names.map (·.live)) = (a.output.code (S.names.map (·.live))).rename r ∧
    (∀ n, Direct.result b.output.head n = (Direct.result a.output.head n).rename r) ∧
    b.output.exits = a.output.exits.map (Root.rename (Root.inside r t))

/-- The target walk fixes the usage independently of the typing derivation. -/
theorem Walk.usage_unique {live u v} (w : Walk D S t) (ty : Yuta.Typing.Has D.sig S.ctx (S.at_ t))
    (a : Admit D S live t u) (b : Admit D S live t v) : u = v :=
  Option.some.inj ((w.bill_iff.mpr ⟨ty,a⟩).symm.trans (w.bill_iff.mpr ⟨ty,b⟩))

/-- One typed substitution works for every emitting judgment, including
clients checked before an implementation was selected. -/
theorem Extends.issuedSubstitution (ext : Extends D r S S') (ok : Yuta.Typing.Ready D.sig)
    (k : Known D S') :
    ∃ σ, Yuta.Typing.Maps D.sig σ S.ctx S'.ctx ∧
      (∀ x, S'.at_ (run r.sub x) = run σ (S.at_ x)) ∧
      ∀ {t} (a : Issued D S t) (b : Issued D S' (run r.sub t)),
        Join b.ty (run σ a.ty) ∧ Issued.Transports r a b := by
  obtain ⟨σ,maps,eq,send⟩ := ext.substitution
  refine ⟨σ,maps,eq,?_⟩
  intro t a b
  obtain ⟨ty,ad,_⟩ := send ok a.typed a.admit
  have j := Yuta.Typing.typeUnique b.typed ty
  refine ⟨j,⟨σ,eq,j⟩,?_,Direct.Output.commutes ok.tidy ext a.output b.output⟩
  exact (walk ok k _).usage_unique ⟨_,b.typed⟩ b.admit ad

theorem Extends.commutes (ext : Extends D r S S') (ok : Yuta.Typing.Ready D.sig)
    (k : Known D S') (a : Issued D S t) (b : Issued D S' (run r.sub t)) :
    Issued.Transports r a b := by
  obtain ⟨_,_,_,send⟩ := ext.issuedSubstitution ok k
  exact (send a b).2

/-- Renaming the emitted code also determines the executable plan.
No equality of independently compiled closures is assumed. -/
theorem Issued.Transports.fragment {a : Issued D S t} {b : Issued D S' (run r.sub t)}
    (h : Issued.Transports r a b) :
    b.output.emit (S'.names.map (·.live)) =
      (a.output.emit (S.names.map (·.live))).rename r :=
  Emission.Fragment.ext (by rw [Emission.Fragment.code_rename]; exact h.2.2.1)

#print axioms Issued.Transports.fragment

/-- All source names, including erased ones, retain their positions. -/
def Ren.Fixes (r : Ren) (n : Nat) := ∀ i, i < n → r.to i = i

theorem Ren.Fixes.up {n} (h : r.Fixes n) : r.up.Fixes (n+1) := by
  rintro (_|i) lt
  · rfl
  · exact congrArg Nat.succ (h i (Nat.lt_of_succ_lt_succ lt))

/-- The usage derivation certifies both the syntactic support (including
type annotations) and the support of the bill. -/
theorem Admit.fixed {live u} (a : Admit D S live t u) :
    ∀ {r : Ren}, r.Fixes S.names.length → run r.sub t = t ∧ r.pull u = u := by
  induction a using Admit.induct
    (motive_2 := fun S _ _ xs v _ => ∀ {r : Ren}, r.Fixes S.names.length →
      xs.map (run r.sub) = xs ∧ r.pull v = v)
    (motive_3 := fun S _ _ _ cs ps _ => ∀ {r : Ren}, r.Fixes S.names.length →
      (∀ z ∈ cs, run r.sub z.2.2 = z.2.2) ∧ through r.pull ps = ps) <;>
    (first | intro r fixed | rename_i r fixed)
  case var lt => rw [runVar,Ren.sub,fixed _ lt,Ren.pullDelta,fixed _ lt]; trivial
  case univ => exact ⟨runUniv ..,r.pullZero⟩
  case pi _ _ _ x y | sigma _ _ _ _ x y =>
    simp only [runPi,runSigma,Ren.upSub,(x fixed).1,(y fixed.up).1,r.pullZero,and_self]
  case lam _ _ _ _ x y =>
    rw [runLam,Ren.upSub,(x fixed).1,(y fixed.up).1,← r.pullTail,(y fixed.up).2]; trivial
  case redex _ _ _ _ _ _ _ _ a x y =>
    rw [runApp,runLam,Ren.upSub,(a fixed).1,(x fixed).1,(y fixed.up).1,r.pullPlus,
      r.pullTimes,(x fixed).2,← r.pullTail,(y fixed.up).2]; trivial
  case app _ _ _ _ _ f x =>
    rw [runApp,(f fixed).1,(x fixed).1,r.pullPlus,r.pullTimes,(f fixed).2,(x fixed).2]; trivial
  case pack _ _ _ _ _ _ a x y =>
    rw [runPack,(a fixed).1,(x fixed).1,(y fixed).1,r.pullPlus,r.pullTimes,
      r.pullTimes,(x fixed).2,(y fixed).2]; trivial
  case split _ _ _ _ _ _ x m y =>
    rw [runSplit,Ren.upSub,Ren.upSub,(x fixed).1,(m fixed.up).1,(y fixed.up.up).1,
      r.pullPlus,(x fixed).2,← r.pullTail,← r.up.pullTail,(y fixed.up.up).2]; trivial
  case fam _ _ _ xs => rw [runFam,(xs fixed).1,r.pullZero]; trivial
  case intro _ _ _ _ xs => rw [runIntro,(xs fixed).1,(xs fixed).2]; trivial
  case elim _ decl _ _ _ _ _ _ _ p arms f lp lb _ _ _ m x bs =>
    rw [runElim,(m fixed).1,(x fixed).1,r.pullPlus,(x fixed).2,r.pullSpent,(bs fixed).2]
    refine ⟨?_,rfl⟩
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map]
    have hi' : i < decl.shape.rows.zipIdx.length := by simp; omega
    exact (bs fixed).1 (decl.shape.rows.zipIdx[i],p[i],arms[i])
      (List.mem_iff_getElem.mpr ⟨i,by simp; omega,by simp⟩)
  case nil => exact ⟨rfl,r.pullZero⟩
  case cons _ _ _ x xs =>
    rw [List.map_cons,(x fixed).1,(xs fixed).1,r.pullPlus,r.pullTimes,(x fixed).2,(xs fixed).2]; trivial
  case empty => exact ⟨by simp,rfl⟩
  case branch _ _ _ x xs =>
    refine ⟨?_,by rw [through,List.map_cons,(x fixed).2]; exact congrArg (List.cons _) (xs fixed).2⟩
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (x fixed).1
    · exact (xs fixed).1 z mem

theorem ItemOK.fixed {i : Item} (ok : ItemOK D S i) (h : r.Fixes S.names.length) :
    i.rename r = i := by
  obtain ⟨_,ad⟩ := ok.shown
  have body : i.body.map (run r.sub) = i.body := by
    cases e : i.body with
    | none => rfl
    | some t =>
      obtain ⟨_,_,_,a,_⟩ := ok.body t e
      exact congrArg some (a.fixed h).1
  simp only [Item.rename,body,(ad.fixed h).1]

end Yuta.Admission

namespace Surface.Machine
open Yuta.Term Yuta.Metatheory Yuta.Admission

theorem Emits.fixed {d s l t c} (h : Emits d s l t c) :
    ∀ {r : Ren}, r.Fixes l.length → c.rename r = c := by
  induction h using Generates.rec
    (motive_2 := fun _ l _ _ _ cs _ => ∀ {r : Ren}, r.Fixes l.length →
      cs.map (Code.rename r) = cs) <;>
    (first | intro r fix | rename_i r fix)
  all_goals try dsimp only [Emission.instructions]
  case slot =>
    split
    · rename_i live
      rw [Code.rename,fix _ (List.getElem?_eq_some_iff.mp (eq_of_beq live)).choose]
    · rw [Code.rename]
  case univ | pi | sigma | fam => rw [Code.rename]
  case lam _ b => rw [Code.rename,b fix.up]
  case redex _ _ b x => rw [Code.rename,Code.rename,b fix.up,renameIf,x fix]
  case app _ _ _ _ f x => rw [Code.rename,renameIf,f fix,x fix]
  case pack _ _ _ x y => rw [Code.rename,renameIf,renameIf,x fix,y fix]
  case unpack _ _ x b => rw [Code.rename,x fix,b fix.up.up]
  case node _ _ _ xs => rw [Code.rename,xs fix]
  case elim len _ _ bs x =>
    rw [Code.rename,x fix]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map]
    exact bs i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hj) fix
  case nil | empty => rfl
  case cons _ _ x xs => rw [List.map_cons,renameIf,x fix,xs fix]
end Surface.Machine

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory
variable {D : Fams} {S S' : Scope} {r : Ren} {i : Item} {c : EntryCode}

/-- The old certificate is valid in the new scope, with literally the same
sparse bill and thunk. No code, root table or expression is traversed. -/
theorem EntryCode.Valid.fixed (saved : EntryCode.Valid D S i c)
    (ready : Yuta.Typing.Ready D.sig) (ext : Extends D r S S') (item : ItemOK D S i)
    (stable : r.Fixes S.names.length) : EntryCode.Valid D S' i c := by
  intro t e
  obtain ⟨ad,gen,roots⟩ := saved t e
  obtain ⟨term,bill⟩ := ad.fixed stable
  obtain ⟨_,_,send⟩ := ext.reuse ready
  have paid := (send (item.body t e).1 ad).2.1
  have code := gen.rename ready.tidy ext
  rw [term,bill] at paid
  rw [term,gen.fixed (by simpa using stable)] at code
  exact ⟨paid,code,roots⟩

/-- In particular the transported entry agrees with one obtained by a
fresh module check, including for a body checked in erased mode. -/
theorem EntryCode.Valid.agrees {other : EntryCode} (ok : Yuta.Typing.Ready D.sig) (k : Known D S)
    (item : ItemOK D S i) (a : EntryCode.Valid D S i c) (b : EntryCode.Valid D S i other)
    {t} (body : i.body = some t) :
    c.cost.den = other.cost.den ∧ c.fragment = other.fragment ∧
    (∀ n, Surface.Machine.Direct.result c.head n = Surface.Machine.Direct.result other.head n) ∧
    c.exits = other.exits ∧ c.relays = other.relays ∧ c.freshElim = other.freshElim := by
  obtain ⟨u,g,p,x,rx,fx⟩ := a t body
  obtain ⟨v,h,q,y,ry,fy⟩ := b t body
  have ty := (item.body t body).1
  exact ⟨(walk ok k t).usage_unique ⟨_,ty⟩ u v,
    Surface.Machine.Emission.Fragment.ext (g.unique h),fun n => (p n).trans (q n).symm,x.trans y.symm,
    rx.trans ry.symm,Bool.eq_iff_iff.mpr (fx.trans fy.symm)⟩

#print axioms EntryCode.Valid.agrees
#print axioms Extends.issuedSubstitution
#print axioms Extends.commutes
#print axioms EntryCode.Valid.fixed

open Surface.Machine

-- Rename only the nonempty entries. The destination order is arbitrary.
def Sparse.reindex (r : Ren) (k : Nat) : Sparse → Sparse
  | .none => .none
  | .some gap d rest =>
    (.some (r.to (k+gap)) d .none : Sparse).add (rest.reindex r (k+gap+1))

private theorem Sparse.reindexAt (r : Ren) (x : Sparse) (k j : Nat) :
    (x.reindex r k).den j = match r.back j with
      | .none => 0
      | .some i => if i < k then 0 else x.den (i-k) := by
  induction x generalizing k with
  | none => cases r.back j <;> simp [reindex,den]
  | some g d rest ih =>
    rw [reindex,denAdd,plus,ih]
    have single : ∀ p, (Sparse.some p d .none).den j = if p = j then d else 0 := by
      intro p; simp only [den]; grind
    rw [single]
    cases e : r.back j with
    | none =>
      have ne : r.to (k+g) ≠ j := by intro q; rw [← q,r.hit] at e; contradiction
      simp [ne,plusNone]
    | some i =>
      have eq : r.to (k+g) = j ↔ k+g = i := by
        constructor
        · intro q; rw [← q,r.hit] at e; exact Option.some.inj e
        · intro q; rw [q,r.only _ _ e]
      simp only [eq,den]
      simp only [Nat.sub_sub,Nat.add_assoc]
      grind [YutaUsage.Rig.za,plusNone]

theorem Sparse.denReindex (r : Ren) (x : Sparse) :
    (x.reindex r 0).den = r.pull x.den := by
  funext j
  rw [reindexAt,Ren.pull]
  cases r.back j <;> simp

/-- Relocate a cached body. Only the leading lambdas affect the exit table. -/
def Saved.rename (ok : Yuta.Typing.Ready D.sig) (ext : Extends D r S S') (item : ItemOK D S i)
    (b : Saved D S i) : Saved D S' (i.rename r) :=
  match e : i.body with
  | none => noBody _ (by simp [Item.rename,e])
  | some t =>
    let c := b.val
    let new : EntryCode := ⟨c.cost.reindex r 0,.mk fun _ =>
      (c.fragment.rename r,(c.head.1,c.head.2.rename r),c.exits.map (Root.rename (Root.inside r t)),
       c.relays.map (Relay.rename r),c.freshElim)⟩
    ⟨new,by
      intro x h
      simp only [Item.rename,e,Option.map_some,Option.some.injEq] at h
      subst x
      obtain ⟨ad,gen,applied,exits,relays,fresh⟩ := b.property t e
      obtain ⟨_,_,send⟩ := ext.reuse ok
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · rw [show new.cost.den = r.pull c.cost.den from Sparse.denReindex ..]
        exact (send (item.body _ e).1 ad).2.1
      · rw [show new.code = c.code.rename r from c.fragment.code_rename r]
        exact gen.rename ok.tidy ext
      · intro n
        rw [Root.afterRename,← applied]
        change Direct.result (c.head.1,c.head.2.rename r) n = (Direct.result c.head n).rename r
        unfold Direct.result; dsimp only; split <;> first | rfl | split <;> rfl
      · rw [Root.exitsRename,← exits]; rfl
      · rw [Relay.tableRename,← relays]; rfl
      · exact fresh.trans (freshRename t r).symm⟩

#print axioms Saved.rename

variable {is : List Item}

/-- Computational input to a link. A Built proof by itself is erased:
there is then no way to retrieve the checked bills or instructions. -/
structure Prepared (D : Fams) (is : List Item) where
  built : Built D is
  entries : List EntryCode
  stored : Stored D is entries

def Module.prepared (m : Module D) : Prepared D m.items :=
  ⟨m.built,m.entries,m.stored⟩

def Prepared.nil : Prepared D [] := ⟨.nil,[],.nil⟩

def Prepared.cons (p : Prepared D is) (ok : ItemOK D (scope is) i)
    (c : Saved D (scope is) i) : Prepared D (i::is) :=
  ⟨.cons p.built ok,c.val::p.entries,.cons p.stored c.property⟩

def Prepared.tail (p : Prepared D (i::is)) : Prepared D is :=
  ⟨by cases p.built; assumption,p.entries.tail,by
    obtain ⟨_,_,s⟩ := p; cases s; assumption⟩

theorem Prepared.item (p : Prepared D (i::is)) : ItemOK D (scope is) i := by
  cases p.built; assumption

def Prepared.head (p : Prepared D (i::is)) : Saved D (scope is) i :=
  ⟨p.entries.head (by obtain ⟨_,_,s⟩ := p; cases s; simp),by
    obtain ⟨_,_,s⟩ := p; cases s; assumption⟩
end Yuta.Admission
