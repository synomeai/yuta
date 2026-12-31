import Yuta.Ownership.IssuedMemory

/-! Building and transporting the physical interpretation of a context.
All operations here are proofs about existing usage rules and memory primitives. -/
namespace AutoRegion.IssuedMemory
open Yuta.Term Yuta.Metatheory Yuta.Admission Regions
open Research.Ownership (Rights Valid Join noneHeld active alloc allocValid)
open Surface.Machine (used fitsLive Root)
open YutaUsage (Grant)
private abbrev lin : Grant := .linear

variable {D : Fams} {S T : Scope} {env : Env} {loc : Place}
  {h : Regions.Heap} {m : Mem} {a f : Rights} {u v : Uses}

/-- Transport depends only on names actually used. A fresh, unused position
needs neither an old name nor a pointer. Shared positions may alias. -/
theorem Fits.pullOn {dst : Env} (w : Fits S env loc u h m a f)
    (ρ : ∀ j, used v j → Nat)
    (read : ∀ j d, used u (ρ j d))
    (agree : ∀ j d, dst j = env (ρ j d))
    (mode : ∀ j d, T.names[j]? = some lin ↔ S.names[ρ j d]? = some lin)
    (once : ∀ j d, T.names[j]? = some lin → ∀ k b, ρ k b = ρ j d → k = j)
    (cover : ∀ i, used u i → S.names[i]? = some lin → ∃ j d, ρ j d = i) :
    Fits T dst loc v h m a f := by
  have eq (x) : Holds S env loc u x ↔ Holds T dst loc v x := by
    constructor
    · rintro ⟨i,p,l,d,g,e⟩
      obtain ⟨j,b,rfl⟩ := cover i d l
      exact ⟨j,p,(mode j b).mpr l,b,(agree j b).trans g,e⟩
    · rintro ⟨j,p,l,d,g,e⟩
      exact ⟨ρ j d,p,(mode j d).mp l,read j d,(agree j d).symm.trans g,e⟩
  exact ⟨w.valid,fun x => (w.assigned x).trans (eq x),w.ok,w.stored,
    fun j p d g => w.live _ p (read j d) ((agree j d).symm.trans g),
    fun j p l d g k q b c e => once j d l k b
      (w.privateRoot _ p ((mode j d).mp l) (read j d) ((agree j d).symm.trans g)
        _ q (read k b) ((agree k b).symm.trans c) e),
    fun p n load q mem hit => w.fields p n load q mem ((eq _).mpr hit)⟩

/-- A total substitution supplies agreement by composition. -/
theorem Fits.pull (w : Fits S env loc u h m a f) (ρ : Nat → Nat)
    (read : ∀ j, used v j → used u (ρ j))
    (mode : ∀ j, used v j → (T.names[j]? = some lin ↔ S.names[ρ j]? = some lin))
    (once : ∀ j, used v j → T.names[j]? = some lin →
      ∀ k, used v k → ρ k = ρ j → k = j)
    (cover : ∀ i, used u i → S.names[i]? = some lin → ∃ j, used v j ∧ ρ j = i) :
    Fits T (env ∘ ρ) loc v h m a f := by
  apply w.pullOn (fun j _ => ρ j) read (fun _ _ => rfl) mode once
  intro i d l
  obtain ⟨j,b,eq⟩ := cover i d l
  exact ⟨j,b,eq⟩

-- Register each supplied root once. This is a support mask, not a
-- demand estimate. The layout may be reused by every term in this scope.
theorem Fits.register (w : Fits S env loc (fun _ => 1) h m a f)
    (paid : ∀ j, S.names[j]? = some lin → used u j) : Fits S env loc u h m a f := by
  apply w.pull id (fun _ _ => by change YutaUsage.Q.once ≠ .none; decide) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ _ eq => eq)
  exact fun j _ l => ⟨j,paid j l,rfl⟩

theorem Fits.budget (w : Fits S env loc (fun _ => 1) h m a f)
    (cap : Yuta.Typing.Budget S.frame u) : Fits S env loc u h m a f := by
  apply w.register
  intro j l
  have one := (cap j ⟨lin,.univ 0⟩ (by simp [Scope.frame,l])).exact rfl
  unfold used; rw [one]; decide

-- The variable specialization of Yuta.Metatheory.Sub.put. Keeping it as an
-- index function also describes the runtime environment without an Expr walk.
abbrev alias (i : Nat) : Nat → Nat
  | 0 => i
  | j+1 => j

theorem alias_sub (S : Scope) (b : Grant) (i j : Nat) :
    (S.put b (S.at_ (.var i))).sub j = S.sub (alias i j) := by
  cases j <;> rfl

-- The same permission restriction for variable substitution and
-- returning from a function. The logical binder is unchanged.
def allows (P : Scope) : Root → Bool
  | .fresh => true
  | .slot i => decide (P.names[i]? = some lin)
  | .unknown => false

def inheritMode (P : Scope) (b : Grant) (r : Root) :=
  if b = lin ∧ allows P r = false then Grant.reuse else b

theorem inherit_linear {P : Scope} {b : Grant} {r : Root} :
    inheritMode P b r = lin ↔ b = lin ∧ allows P r := by
  unfold inheritMode
  split <;> simp_all <;> decide

def view (P : Scope) (b : Grant) (i : Nat) : Scope :=
  P.put (inheritMode P b (.slot i)) (P.at_ (.var i))

theorem view_sub (P : Scope) (b : Grant) (i : Nat) :
    (view P b i).sub = (P.put b (P.at_ (.var i))).sub := rfl

-- Typed and physical views feed exactly the same erasure mask to Emits.
theorem view_live (P : Scope) (b : Grant) (i : Nat) :
    (view P b i).names.map Grant.live = b.live :: P.names.map Grant.live := by
  unfold view inheritMode
  split
  · next h => rw [h.1]; rfl
  · rfl

theorem view_head {P : Scope} {b : Grant} {i : Nat} :
    (view P b i).names[0]? = some lin ↔ b = lin ∧ P.names[i]? = some lin := by
  simp [view,Scope.put,inherit_linear,allows]

theorem Permits.next {P : Scope} (h : Permits P S) (b : Grant) (i : Nat) :
    Permits (view P b i) (S.put b (S.at_ (.var i))) := by
  rintro (_|j) l
  · exact congrArg some (view_head.mp l).1
  · exact h j l

-- In a visible beta redex the checker pays for the argument once at
-- binder weight, then pays for the body in the extended scope.
theorem Fits.beta {b : Grant} {i : Nat}
    (w : Fits S env loc (plus (times b.weight (delta i)) (tail v)) h m a f)
    (last : ∀ j, S.names[j]? = some lin → Last (plus (times b.weight (delta i)) (tail v)) j)
    (separate : S.names[i]? = some lin → b ≠ .mixed)
    (head : YutaUsage.Fits b (v 0)) :
    Fits (view S b i) (env ∘ alias i) loc v h m a f := by
  have first (live : b.live = true) : used (times b.weight (delta i)) i :=
    used.scale live (by simp [used,delta])
  have only (l : S.names[i]? = some lin) (live : b.live = true) :
      b = lin ∧ ¬ used (tail v) i := by
    obtain ⟨one,dead⟩ := last i l _ _ rfl (first live)
    refine ⟨?_,fun d => d dead⟩
    simp only [times,delta,beq_self_eq_true,ite_true] at one
    have n := separate l
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction | exact (n rfl).elim
  apply w.pull (alias i)
  · rintro (_|j) d
    · exact (first (fitsLive head d)).left
    · exact used.right (u := times b.weight (delta i)) (v := tail v) d
  · rintro (_|j) d
    · rw [view_head]
      exact ⟨And.right,fun l => ⟨(only l (fitsLive head d)).1,l⟩⟩
    · rfl
  · rintro (_|j) d l (_|k) e same
    · rfl
    · change k = i at same
      subst k
      exact ((only (view_head.mp l).2 (fitsLive head d)).2 e).elim
    · change i = j at same
      subst j
      exact ((only l (fitsLive head e)).2 d).elim
    · exact congrArg Nat.succ same
  · intro j d l
    by_cases paid : used (tail v) j
    · exact ⟨j+1,paid,rfl⟩
    have need : used (times b.weight (delta i)) j := by
      intro notPaid
      apply d
      change (times b.weight (delta i) j).get 1 + (tail v j).get 1 = 0
      rw [notPaid,Classical.byContradiction paid]; rfl
    have eq : i = j := by
      apply Classical.byContradiction; intro diff
      exact need (by simp [times,delta,diff,timesNone]; rfl)
    subst j
    have live : b.live = true := by
      apply Surface.Machine.liveWeight.mpr
      intro z
      apply need
      simp only [times,delta,beq_self_eq_true,ite_true]
      change b.weight.get 1 * _ = 0
      rw [z,YutaUsage.Rig.zm]
    obtain ⟨rfl,_⟩ := only l live
    exact ⟨0,by unfold used; rw [head.exact rfl]; decide,rfl⟩

-- Empty context over an arbitrary immutable shared graph. The external
-- frame owns its active cells, so the caller provides no local tickets.
theorem start (ok : OK h) (stored : ∀ p n, h p = some n → (m (loc p)).value = some n.value) :
    Fits {} (fun _ => none) loc u h m noneHeld (active m) := by
  refine ⟨fun _ => .inl ⟨rfl,rfl⟩,?_,ok,stored,?_,?_,?_⟩
  · simp [Assigned,noneHeld,Holds]
  · intro _ _ _ e; contradiction
  · intro _ _ _ _ e; contradiction
  · rintro _ _ _ _ _ ⟨_,_,_,_,e,_⟩; contradiction

abbrev push (p : Option Ref) (env : Env) : Env
  | 0 => p
  | j+1 => env j

-- Shared roots can also be fields. Their tickets stay in the frame.
theorem Fits.share {b : Grant} {p : Option Ref}
    (w : Fits S env loc (tail v) h m a f) (names : T.names = b :: S.names)
    (safe : ∀ q, p = some q → used v 0 → b ≠ lin ∧ Present h q ∧ a (loc q) = none) :
    Fits T (push p env) loc v h m a f := by
  have eq (x) : Holds T (push p env) loc v x ↔ Holds S env loc (tail v) x := by
    constructor
    · rintro ⟨(_|i),q,l,d,g,e⟩
      · exact ((safe q g d).1 (by simpa [names] using l)).elim
      · exact ⟨i,q,by simpa [names] using l,d,g,e⟩
    · rintro ⟨i,q,l,d,g,e⟩
      exact ⟨i+1,q,by simp [names,l],d,g,e⟩
  refine ⟨w.valid,fun x => (w.assigned x).trans (eq x).symm,w.ok,w.stored,?_,?_,
    fun _ _ load _ mem hit => w.fields _ _ load _ mem ((eq _).mp hit)⟩
  · rintro (_|j) q d g
    · exact (safe q g d).2.1
    · exact w.live j q d g
  · rintro (_|i) q l d g
    · exact ((safe q g d).1 (by simpa [names] using l)).elim
    have old : S.names[i]? = some lin := by simpa [names] using l
    rintro (_|j) r e k z
    · obtain ⟨_,ticket⟩ := (w.assigned (loc r)).mpr ⟨i,q,old,d,g,z.symm⟩
      rw [(safe r k e).2.2] at ticket; contradiction
    · exact congrArg Nat.succ (w.privateRoot i q old d g j r e k z)

-- Allocation supplies a linear root without any freshness assumption
-- about *logical* names. Physical freshness follows from alloc itself.
theorem Fits.fresh {p : Ref} {n : Node} {m' : Mem} {a' : Rights}
    (w : Fits S env loc (tail v) h m a f) (names : T.names = lin :: S.names)
    (d : used v 0)
    (step : alloc m a (loc p) n.value = some (m',a'))
    (children : ∀ q ∈ n.edges, q.depth ≤ p.depth ∧ Present h q ∧ a (loc q) = none) :
    Fits T (push (some p) env) loc v (add h p n) m' a' f := by
  obtain ⟨valid,ticket,val,rest⟩ := allocValid w.valid step
  have diff {q} (load : Present h q) : loc q ≠ loc p := by
    obtain ⟨k,g⟩ := load
    intro eq
    have old := w.stored q k g
    rw [eq,(Research.Ownership.alloc_iff.mp step).1] at old
    contradiction
  have edges : ∀ q ∈ n.edges, q.depth ≤ p.depth ∧ Present h q :=
    fun q mem => ⟨(children q mem).1,(children q mem).2.1⟩
  have assigned : Assigned T (push (some p) env) loc v a' := by
    intro x
    constructor
    · rintro ⟨k,g⟩
      by_cases e : x = loc p
      · exact ⟨0,p,by simp [names],d,rfl,e.symm⟩
      · obtain ⟨j,q,l,b,u,z⟩ := (w.assigned x).mp ⟨k,(rest x e).2.symm.trans g⟩
        exact ⟨j+1,q,by simp [names,l],b,u,z⟩
    · rintro ⟨(_|i),q,l,b,g,rfl⟩
      · cases g; exact ⟨_,ticket⟩
      · obtain ⟨k,o⟩ := (w.assigned _).mpr ⟨i,q,by simpa [names] using l,b,g,rfl⟩
        exact ⟨k,(rest _ (diff (w.live i q b g))).2.trans o⟩
  refine ⟨valid,assigned,addOK w.ok edges,?_,?_,?_,?_⟩
  · intro q k load
    unfold add at load
    split at load
    · subst q; cases load; exact val
    · rw [(rest _ (diff ⟨k,load⟩)).1]; exact w.stored q k load
  · rintro (_|i) q b g
    · cases g; exact ⟨n,by simp [add]⟩
    · obtain ⟨k,load⟩ := w.live i q b g
      exact ⟨k,by simp [add,show q ≠ p from fun e => diff ⟨k,load⟩ (congrArg loc e),load]⟩
  · rintro (_|i) q l b g (_|j) r c u eq
    · rfl
    · cases g; exact (diff (w.live j r c u) eq).elim
    · cases u; exact (diff (w.live i q b g) eq.symm).elim
    · exact congrArg Nat.succ (w.privateRoot i q (by simpa [names] using l) b g j r c u eq)
  · intro r k load q mem hit
    have old : Present h q ∧ a (loc q) = none := by
      unfold add at load
      split at load
      · cases load; exact (children q mem).2
      · refine ⟨(w.ok r k load q mem).2,?_⟩
        cases g : a (loc q) with
        | none => rfl
        | some y => exact (w.fields r k load q mem ((w.assigned _).mp ⟨y,g⟩)).elim
    obtain ⟨_,bad⟩ := (assigned _).mpr hit
    rw [(rest _ (diff old.1)).2,old.2] at bad; contradiction

-- A reusable input cannot accidentally designate a local ticket. This
-- uses alias exclusion only for roots actually demanded by the caller.
theorem Fits.external {i p} (w : Fits S env loc u h m a f)
    (d : used u i) (g : env i = some p) (shared : S.names[i]? ≠ some lin) :
    a (loc p) = none ∧ f (loc p) = some (m (loc p)).gen := by
  have outside : a (loc p) = none := by
    cases e : a (loc p) with
    | none => rfl
    | some k =>
      obtain ⟨j,q,l,b,atQ,eq⟩ := (w.assigned _).mp ⟨k,e⟩
      exact (shared ((w.privateRoot _ q l b atQ i p d g eq.symm).symm ▸ l)).elim
  obtain ⟨n,load⟩ := w.live i p d g
  have now : active m (loc p) = some (m (loc p)).gen := by
    simp [active,w.stored p n load]
  exact ⟨outside,(w.valid.remaining outside).trans now⟩

-- A moved argument leaves an unused linear name in the original
-- environment. Last, unlike an exact top-level budget, is hereditary.
private theorem bodyLast {b : Grant} {i : Nat}
    (last : ∀ j, S.names[j]? = some lin → Last (plus (times b.weight (delta i)) (tail v)) j)
    (head : YutaUsage.Fits b (v 0)) :
    ∀ j, (S.put b (S.at_ (.var i))).names[j]? = some lin → Last v j := by
  rintro (_|j) l
  · change some b = some lin at l
    cases Option.some.inj l
    apply lastOfOnce
    rw [head.exact rfl]; rfl
  · rintro before after eq d
    have later : used (tail v) j := by
      rw [eq]; exact used.left d
    have one := (last j l (tail v) _ (plusComm _ _) later).1
    exact lastOfOnce (u := v) (i := j+1) one before after eq d

-- One and the same environment substitution for owned and borrowed
-- arguments. No allocation premise, no new ticket and no change to m.
theorem beta {P : Scope} {k b A body i}
    (ad : Admit D S true (.app (.lam k b A body) (.var i)) u)
    (last : ∀ j, S.names[j]? = some lin → Last u j)
    (separate : S.names[i]? = some lin → b ≠ .mixed)
    (perm : Permits P S) (w : Fits P env loc u h m a f) :
    let T := S.put b (S.at_ (.var i))
    ∃ v, Admit D T true body v ∧
      (∀ j, T.names[j]? = some lin → Last v j) ∧
      Permits (view P b i) T ∧
      Fits (view P b i) (env ∘ alias i) loc v h m a f := by
  cases ad with
  | useApp no => cases no
  | useRedex _ _ _ _ _ var body fit =>
    cases var
    exact ⟨_,body,bodyLast last (fit rfl),perm.next b i,
      w.beta (fun j l => last j (perm j l)) (fun l => separate (perm i l)) (fit rfl)⟩

/-- A single visible transfer alone does not imply linearity. The logical
budget rules out feeding an exclusive name to a mixed parameter. -/
theorem mixedNotLinear {k b A body i}
    (ad : Admit D S true (.app (.lam k b A body) (.var i)) u)
    (budget : Yuta.Typing.Budget S.frame u) (l : S.names[i]? = some lin) : b ≠ .mixed := by
  rintro rfl
  cases ad with
  | useApp no => cases no
  | useRedex _ _ _ _ _ var _ _ =>
    cases var
    have cap := budget.upper.left i ⟨lin,.univ 0⟩ (by simp [Scope.frame,l])
    simp only [times,delta,beq_self_eq_true,ite_true] at cap
    exact (by decide : ¬ YutaUsage.rank (YutaUsage.Grant.mixed.weight * (1 : YutaUsage.D) |>.get 0)
      ≤ YutaUsage.rank (lin.weight.get 0)) cap

theorem issuedBeta {k b A body i}
    (r : Issued D S (.app (.lam k b A body) (.var i)))
    (w : Fits S env loc r.cost.den h m a f) :
    let T := S.put b (S.at_ (.var i))
    ∃ v, Admit D T true body v ∧
      (∀ j, T.names[j]? = some lin → Last v j) ∧
      Permits (view S b i) T ∧
      Fits (view S b i) (env ∘ alias i) loc v h m a f :=
  beta r.admit (fun _ l => linearLast r.budget l) (mixedNotLinear r.admit r.budget) (fun _ => id) w

-- At a direct elimination the logical demand ends, but a borrowed
-- operand has no physical target. Even the original graph is unchanged.
theorem Fits.endBorrow {t : Expr} {i : Nat}
    (w : Fits S env loc u h m a f) (ad : Admit D T true t u)
    (last : ∀ j, T.names[j]? = some lin → Last u j) (perm : Permits S T)
    (pick : T.consume t = some i) (borrowed : S.names[i]? ≠ some lin) :
    S.consume t = none ∧ ∃ rest, u = plus (delta i) rest ∧ ¬ used rest i ∧
      Fits S env loc rest h m a f := by
  obtain ⟨sub,l⟩ := Scope.consume_iff.mp pick
  have skip : S.consume t = none := by simp [Scope.consume,sub,borrowed]
  obtain ⟨rest,part⟩ := ad.useSplit sub
  have done := w.discharge (t := t) (v := rest) perm (by simpa [pick] using part) last
  refine ⟨skip,rest,part,fun d => d ((last i l).residual part),?_⟩
  rw [skip] at done
  exact done.1

-- Reuse the logical emission witness. The body still reads the slot,
-- regardless of whether the physical projection selects a release.
theorem Permits.emitted {P : Scope} {t c i}
    (perm : Permits P S)
    (e : Surface.Machine.Emits D.sig S (S.names.map (·.live)) t c) :
    P.consume t = some i ↔ c.takes i ∧ P.names[i]? = some lin := by
  rw [Scope.consume_iff]
  exact ⟨fun ⟨sub,l⟩ => ⟨e.takes sub (by simp [perm i l,YutaUsage.Grant.live,Grant.linear]),l⟩,
    fun ⟨op,l⟩ => ⟨e.subject_of_takes op,l⟩⟩

#print axioms Fits.endBorrow
#print axioms Permits.emitted
#print axioms Fits.pull
#print axioms Fits.budget
#print axioms start
#print axioms Fits.share
#print axioms Fits.fresh
#print axioms issuedBeta
end AutoRegion.IssuedMemory
