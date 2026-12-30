import ContextMemory
import Routing

/-! Physical authority follows the account of an open term. The environment
indexes the context *after* substitution. No runtime representation of
the account or the reduction path is needed. -/
namespace AutoRegion.IssuedMemory
open UK2 UK3 OneContext Regions Authority
open Research.Ownership (Rights Join noneHeld)
open YutaUsage (Mode)
private abbrev lin : Mode := .pass .linear

variable {D : Fams} {P : Scope} {env : Env} {loc : Place}
  {h : Regions.Heap} {m : Mem} {a f : Rights} {u v : Uses}
  {d : Param.Column} {g : Ctx} {t out : Expr}

-- A physical grant may omit any logical linear slot (a borrowed name).
def layout (g : Ctx) : Scope := {ctx := g, names := g.map Binder.mode}

private theorem slot (perm : Permits P (layout g)) {i : Nat}
    (l : P.names[i]? = some lin) : ∃ b, g[i]? = some b ∧ b.mode = lin := by
  simpa [layout] using perm i l

theorem Fits.within (w : Fits P env loc u h m a f)
    (last : ∀ i, P.names[i]? = some lin → Last u i) (le : Within v u) :
    Fits P env loc v h m a f := by
  apply w.pull id _ (fun _ _ => Iff.rfl) (fun _ _ _ _ _ eq => eq)
  · intro i d l
    have one := (last i l u zero (plusZero u).symm d).1
    exact ⟨i,fun z => d (((le i 1).2 (by rw [one]; decide)).symm.trans z),rfl⟩
  · intro i d z
    exact d (((le i 1).2 (by change (u i).get 1 = 0 at z; rw [z]; decide)).trans z)

private theorem onceBudget (cap : Param.Budget g u) (perm : Permits P (layout g)) :
    ∀ i, P.names[i]? = some lin → (u i).get 1 = .once := by
  intro i l
  obtain ⟨b,e,r⟩ := slot perm l
  rw [(cap i b e).exact (by rw [r]; rfl),r]
  rfl

private theorem lastBudget (cap : Param.Budget g u) (perm : Permits P (layout g)) :
    ∀ i, P.names[i]? = some lin → Last u i :=
  fun i l => lastOfOnce (onceBudget cap perm i l)

-- The common logical step for both heap interpretations. Bounds is
-- supplied by Built.bounds and pays for the dependent substitution.
theorem substituted {S : Scope} {F : Uses → Uses} (T : Table D)
    {A : Expr} (r : TermOK D S t A u) (bounds : Bounds D S F) (steps : Star (S.at_ t) out) :
    Param.Types D.sig S.ctx out (S.at_ A) ∧
    ∃ v, Param.Spends (Param.flat D.sig) S.ctx out v ∧
      Within v (F u) ∧ Param.Budget (Param.frame D.sig S.ctx) v := by
  have cap := bounds.budget _ r.budget
  have hi := Usage.upperBudget (Param.budget_iff.mpr cap)
  obtain ⟨u,sp,k⟩ := r.admit.pays T.ready rfl ⟨_,r.typed⟩ bounds.toPays
    (Usage.upperBudget (Param.budget_iff.mpr r.budget)) hi
  obtain ⟨v,s,q⟩ := Param.multiUse T.ready.tidy r.typed steps sp (hi.lower k)
  have le := Usage.trans q k
  have next := Param.budget_iff.mp (le.budget (Param.budget_iff.mpr cap))
  exact ⟨Param.multiType T.ready.tidy r.typed steps,v,s,le,next⟩

-- One path covers intermediate applications as well as final values.
theorem transport {is : List Item} (T : Table D) (built : Built D is)
    {A : Expr} (r : TermOK D (scope is) t A u) (steps : Star ((scope is).at_ t) out)
    (perm : Permits P (layout (Param.frame D.sig (scope is).ctx)))
    (registered : Fits P env loc (fun _ => 1) h m a f) :
    Param.Types D.sig (scope is).ctx out ((scope is).at_ A) ∧
    ∃ F v, Bounds D (scope is) F ∧ Param.Spends (Param.flat D.sig) (scope is).ctx out v ∧
      Within v (F u) ∧ Param.Budget (Param.frame D.sig (scope is).ctx) v ∧
      Fits P env loc v h m a f ∧ (∀ i, P.names[i]? = some lin → Last v i) := by
  obtain ⟨F,bounds⟩ := built.bounds T
  have cap := bounds.budget _ r.budget
  have w := registered.register (u := F u) fun i l => by
    unfold used; rw [onceBudget cap perm i l]; decide
  obtain ⟨ty,v,s,le,next⟩ := substituted T r bounds steps
  exact ⟨ty,F,v,bounds,s,le,next,
    w.within (lastBudget cap perm) le,lastBudget next perm⟩

-- Projections of the very same Spends witness, with no traversal of Expr.
theorem Fits.returned {i p} (w : Fits P env loc u h m a f)
    (s : Param.Spends d g (.var i) u) (boxed : env i = some p) :
    Present h p ∧ ((∃ n, a (loc p) = some n) ↔ P.names[i]? = some lin) ∧
      (P.names[i]? ≠ some lin → f (loc p) = some (m (loc p)).gen) := by
  cases s
  have read : used (delta i) i := by simp [used,delta]
  refine ⟨w.live _ _ read boxed,⟨?_,fun l => (w.assigned _).mpr ⟨i,p,l,read,boxed,rfl⟩⟩,
    fun n => (w.external read boxed n).2⟩
  rintro ⟨n,e⟩
  exact Classical.byContradiction fun l => by rw [(w.external read boxed l).1] at e; contradiction

private theorem emptyOf (w : Fits P env loc u h m a f)
    (no : ∀ i, P.names[i]? = some lin → ¬ used u i) : a = noneHeld := by
  funext x
  change a x = none
  cases e : a x with
  | none => rfl
  | some n =>
    obtain ⟨i,_,l,r,_⟩ := (w.assigned x).mp ⟨n,e⟩
    exact (no i l r).elim

theorem Fits.captures {k b ty body} (w : Fits P env loc u h m a f)
    (perm : Permits P (layout (Param.resources d g)))
    (s : Param.Spends d g (.lam k b ty body) u) :
    ∃ v, Param.Spends d (⟨b,d.view.act ty⟩::g) body v ∧
      Fits P env loc (tail v) h m a f ∧ (k = .many → a = noneHeld) := by
  cases s with
  | lam body _ cap =>
    refine ⟨_,body,w,fun many => emptyOf w ?_⟩
    intro i l r
    obtain ⟨b,e,lin⟩ := slot perm l
    exact r (LinearMemory.noCapture (cap many) e lin)

-- Last is hereditary even on the side with no remaining use.
private theorem partLast (last : ∀ i, P.names[i]? = some lin → Last u i)
    {z} (e : u = plus v z) : ∀ i, P.names[i]? = some lin → Last v i := by
  intro i l before after eq read
  have live : used v i := by rw [eq]; exact used.left read
  exact lastOfOnce (last i l v z e live).1 _ _ eq read

theorem Fits.application {fn x} (w : Fits P env loc u h m a f)
    (last : ∀ i, P.names[i]? = some lin → Last u i)
    (s : Param.Spends d g (.app fn x) u) :
    ∃ b v z l r fl fr, Param.Spends d g fn v ∧ Param.Actuals d g [b] [x] z ∧
      (∀ i, P.names[i]? = some lin → Last v i) ∧
      (∀ i, P.names[i]? = some lin → Last z i) ∧
      Join l r a ∧ Join r f fl ∧ Join l f fr ∧
      Fits P env loc v h m l fl ∧ Fits P env loc z h m r fr := by
  cases s with
  | app _ _ fn arg =>
    obtain ⟨l,r,fl,fr,j⟩ := w.separate rfl last
    exact ⟨_,_,_,l,r,fl,fr,fn,arg,partLast last rfl,partLast last (plusComm _ _),j⟩

-- Any cut in a constructor, pair or argument list. The suffix can be
-- split again even if all linear tickets went to the prefix.
theorem Fits.fieldsAt {ms ns xs} (w : Fits P env loc u h m a f)
    (last : ∀ i, P.names[i]? = some lin → Last u i)
    (s : Param.Actuals d g (ms ++ ns) xs u) :
    ∃ v z l r fl fr, Param.Actuals d g ms (xs.take ms.length) v ∧
      Param.Actuals d g ns (xs.drop ms.length) z ∧
      (∀ i, P.names[i]? = some lin → Last v i) ∧
      (∀ i, P.names[i]? = some lin → Last z i) ∧
      Join l r a ∧ Join r f fl ∧ Join l f fr ∧
      Fits P env loc v h m l fl ∧ Fits P env loc z h m r fr := by
  obtain ⟨v,z,x,y,e⟩ := Param.splitActual s
  obtain ⟨l,r,fl,fr,j⟩ := w.separate e last
  exact ⟨v,z,l,r,fl,fr,x,y,partLast last e,partLast last (e.trans (plusComm _ _)),j⟩

theorem Fits.argument {b x} (w : Fits P env loc u h m a f)
    (last : ∀ i, P.names[i]? = some lin → Last u i)
    (s : Param.Actuals d g [b] [x] u) (live : b.live = true) :
    ∃ v, Param.Spends d g x v ∧ Fits P env loc v h m a f ∧
      (b ≠ lin → a = noneHeld) := by
  cases s with
  | cons arg rest =>
    cases rest
    rw [plusZero] at w last
    have c : b.consumes = true := by
      cases b with
      | pass p => cases p <;> first | rfl | contradiction
      | _ => contradiction
    refine ⟨_,arg c,?_,?_⟩
    · apply w.pull id (fun _ r => used.scale live r) (fun _ _ => Iff.rfl)
        (fun _ _ _ _ _ eq => eq)
      intro i r l
      have one := (last i l _ zero (plusZero _).symm r).1
      exact ⟨i,fun z => by have := (LinearMemory.cross one).2; rw [z] at this; contradiction,rfl⟩
    · exact fun n => emptyOf w fun i l r =>
        n (LinearMemory.cross (last i l _ zero (plusZero _).symm r).1).1

-- Apply the existing physical operation at any direct elimination exposed
-- by reduction. A logical hit need not be a physical hit.
theorem Fits.consumeAt {i} (w : Fits P env loc u h m a f)
    (s : Param.Spends d g t u) (cap : Param.Budget (Param.resources d g) u)
    (perm : Permits P (layout (Param.resources d g)))
    (hit : (layout (Param.resources d g)).consume t = some i) :
    let x := target (P.consume t) (placed env loc)
    let gone := fun p => x = some (loc p)
    ∃ v, u = plus (delta i) v ∧ ¬ used v i ∧
      Fits P env loc v (erase h gone) (retire m x) (residual a x) f ∧
      Research.Ownership.Trace m a (retire m x) (residual a x) ∧
      Apart h (roots env v h) gone ∧ Same (roots env v h) h (erase h gone) ∧
      (∀ p, gone p → erase h gone p = none) := by
  obtain ⟨atSlot,l⟩ := Scope.consume_iff.mp hit
  have part : ∃ v, u = plus (delta i) v := by
    cases s <;> simp only [subject] at atSlot <;> try contradiction
    all_goals
      split at atSlot <;> try contradiction
      cases atSlot
      cases ‹Param.Spends _ _ (.var _) _›
      exact ⟨_,rfl⟩
  obtain ⟨v,e⟩ := part
  have last := lastBudget cap (P := layout (Param.resources d g)) (fun _ => id)
  exact ⟨v,e,fun read => read ((last i l).residual e),
    w.discharge (t := t) (v := v) perm (by rw [hit]; exact e) last⟩

#print axioms transport
#print axioms Fits.consumeAt
#print axioms Fits.returned
#print axioms Fits.captures
#print axioms Fits.application
#print axioms Fits.fieldsAt
#print axioms Fits.argument
end AutoRegion.IssuedMemory
