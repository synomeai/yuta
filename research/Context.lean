import Candidate.ConvertCheck

/-! R4.6b. Context conversion in the existing R4 judgment. -/
namespace Yuta.Pilot.R4.Context
open Expr Gate
open Conversion (position Hidden)
open Simulation (Gone)

-- Walk from older declarations to newer ones. Types may depend on the tail.
inductive Related : Ctx → Ctx → Prop where
  | nil : Related [] []
  | bind : Related g h → Meet a t → Related ((b,a)::g) ((b,t)::h)

structure Same (g h : Ctx) : Prop where
  left : WF g
  right : WF h
  rel : Related g h

variable {g h k l : Ctx} {a t e : Expr} {b : Binder} {u : Universe}
  {i : Nat} {d : Bag} {σ δ : Sub} {m : Nat → Bag}

theorem Related.refl (g : Ctx) : Related g g := by
  induction g with
  | nil => exact .nil
  | cons p _ ih => exact .bind ih ⟨_,.refl,.refl⟩

theorem Related.symm (p : Related g h) : Related h g := by
  induction p with
  | nil => exact .nil
  | bind _ eq ih => exact .bind ih (R4.sym eq)

theorem Related.trans (p : Related g h) (q : Related h k) : Related g k := by
  induction p generalizing k with
  | nil => exact q
  | bind _ eq ih =>
    cases q with
    | bind r s => exact .bind (ih r) (R4.trans eq s)

theorem Same.refl (wf : WF g) : Same g g := ⟨wf,wf,.refl g⟩
theorem Same.symm (p : Same g h) : Same h g := ⟨p.right,p.left,p.rel.symm⟩
theorem Same.trans (p : Same g h) (q : Same h k) : Same g k :=
  ⟨p.left,q.right,p.rel.trans q.rel⟩

theorem Related.slot (p : Related g h) (s : Slot g i b a) :
    ∃ t, Slot h i b t ∧ Meet a t := by
  induction p generalizing i b a with
  | nil => cases s
  | bind _ eq ih =>
    cases s with
    | here => exact ⟨_,.here,renameMeet eq _⟩
    | there z =>
      obtain ⟨_,w,r⟩ := ih z
      exact ⟨_,.there w,renameMeet r _⟩

def one (i : Nat) : Bag := [i]
@[simp] theorem flatOne (d : Bag) : d.flatMap one = d := by
  induction d <;> simp_all [one]

-- Identity images retype every variable in the destination. Only the
-- innermost variable requires conversion. Older ones use weakening.
theorem Same.images (p : Same g h) : Images g h var one := by
  obtain ⟨l,r,q⟩ := p
  induction q with
  | nil => intro i b a s; cases s
  | @bind g h a t b q eq ih =>
    cases l with
    | bind gl f _ =>
      cases r with
      | bind hr z _ =>
        have tail : Images g h var one := ih gl hr
        intro i c x s
        refine ⟨?_,?_⟩
        · rw [subst_id,flatOne]
          cases s with
          | here =>
            have old : Form h a := ⟨_,by simpa using f.sub tail⟩
            exact Check.convert (.var .here) (Form.weaken ⟨_,z⟩ _) (old.weaken _)
              (renameMeet (R4.sym eq) _)
          | there w =>
            have wk : RenOK h ((b,t)::h) Nat.succ := fun y => .there y
            have dv := (tail w).1.ren wk
            rw [subst_id,flatOne] at dv
            simp only [charge] at dv ⊢
            split at dv <;> simp_all only [ite_true,ite_false,List.map_cons,List.map_nil,rename]
        · obtain ⟨_,v,_⟩ := (Related.bind q eq (b := b)).slot s
          exact fun _ req => .param v req

theorem Same.deriv (p : Same g h) (v : Deriv g e a d) : Deriv h e a d := by
  simpa using v.sub p.images

theorem Same.fact (p : Same g h) (v : Fact g c a) : Fact h c a := by
  simpa using factSub v p.images

theorem Same.allowed (p : Same g h) (v : Allowed g b a u) : Allowed h b a u := by
  simpa using allowedSub v p.images

-- Change the type being queried as well as its surrounding context.
theorem Same.factAcross (p : Same g h) (x : Deriv g a (.sort u) [])
    (y : Deriv h t (.sort u) []) (eq : Meet a t) : Fact g c a ↔ Fact h c t := by
  obtain ⟨_,l,r⟩ := eq
  have f : Fact g c a ↔ Fact h c a := ⟨p.fact,p.symm.fact⟩
  exact f.trans ((factSpine l (p.deriv x)).trans (factSpine r y).symm)

theorem Same.allowedAcross (p : Same g h) (x : Deriv g a (.sort u) [])
    (y : Deriv h t (.sort u) []) (eq : Meet a t) : Allowed g b a u ↔ Allowed h b t u :=
  Iff.trans ⟨p.allowed,p.symm.allowed⟩ (allowedMeet eq (p.deriv x) y)

theorem Same.bind (p : Same g h) (x : Deriv g a (.sort u) [])
    (ok : Allowed g b a u) (y : Deriv h t (.sort u) []) (eq : Meet a t) :
    Same ((b,a)::g) ((b,t)::h) :=
  ⟨.bind p.left x ok,.bind p.right y ((p.allowedAcross x y eq).mp ok),
    .bind p.rel eq⟩

theorem Same.keep (p : Same g h) (x : Deriv g a (.sort u) []) (ok : Allowed g b a u) :
    Same ((b,a)::g) ((b,a)::h) :=
  p.bind x ok (p.deriv x) ⟨_,.refl,.refl⟩

theorem Related.lookup (p : Related g h) (i : Nat) :
    g[i]?.map Prod.fst = h[i]?.map Prod.fst := by
  induction p generalizing i with
  | nil => rfl
  | bind _ _ ih => cases i with
    | zero => rfl
    | succ j => simpa using ih j

theorem Related.budgetEq (p : Related g h) : budget g = budget h := by
  have len : g.length = h.length := by induction p <;> simp_all
  unfold budget
  rw [len]
  congr 1
  funext i
  have eq := p.lookup i
  cases x : g[i]? <;> cases y : h[i]? <;> simp [x,y] at eq ⊢
  rw [eq]

theorem Related.pos (p : Related g h) (i : Nat) : position g i = position h i := by
  induction p generalizing i with
  | nil => rfl
  | bind _ _ ih => cases i <;> simp [position,ih]

theorem Related.gone (p : Related g h) (v : Gone g i) : Gone h i := by
  obtain ⟨b,a,r,z⟩ := v
  have eq := p.lookup i
  cases s : h[i]? with
  | none => simp [r,s] at eq
  | some w =>
    simp [r,s] at eq
    exact ⟨_,_,s,eq ▸ z⟩

theorem Same.inst (p : Same g h) : Inst g h var var one := by
  refine ⟨p.images,fun i _ z => .var (by rwa [← p.rel.pos i]),?_⟩
  intro i v j k
  have : j = i := by simpa [one] using k
  subst j
  exact p.rel.gone v

theorem Same.project (p : Same g h) (v : Projected g e a) : Projected h e a := by
  simpa using substitute v p.inst

theorem Same.valid (p : Same g h) (v : Valid g e a) : Valid h e a := by
  obtain ⟨_,_,q,w⟩ := v
  exact ⟨p.right,_,p.deriv q,by rwa [Complete,← p.rel.budgetEq]⟩

-- Retype both ends of an arbitrary substitution. The target can give
-- images the converted source types using stability of head conversion.
theorem Same.substitution (p : Same g h) (q : Same k l) (s : Images g k σ m) :
    Images h l σ m := by
  intro i b a w
  obtain ⟨t,slot,eq⟩ := p.rel.symm.slot w
  obtain ⟨v,sup⟩ := s slot
  obtain ⟨_,x⟩ := slotForm slot p.left
  obtain ⟨_,y⟩ := slotForm w p.right
  have f : Form k (subst σ t) := ⟨_,x.sub s⟩
  have j : Form k (subst σ a) := ⟨_,(p.symm.deriv y).sub s⟩
  exact ⟨q.deriv (Check.convert v f j (stable (R4.sym eq) σ)),fun c z => q.fact (sup c z)⟩

theorem Same.instantiation (p : Same g h) (q : Same k l) (s : Inst g k σ δ m) :
    Inst h l σ δ m := by
  refine ⟨p.substitution q s.ok,fun i j w => q.project (s.live i j (by rwa [p.rel.pos i])),?_⟩
  exact fun _ w _ v => q.rel.gone (s.gone _ (p.rel.symm.gone w) _ v)

theorem Same.complete (p : Same g h) (q : Same k l)
    (all : Complete k ((budget g).flatMap m)) : Complete l ((budget h).flatMap m) := by
  rwa [Complete,← p.rel.budgetEq,← q.rel.budgetEq]

-- Comparing just the new variable already determines whether every
-- body can keep its type. Cancel the shift by a capture-avoiding substitution.
theorem unshift (p : Meet (rename Nat.succ a) (rename Nat.succ t)) : Meet a t := by
  have back : Meet (instantiate (rename Nat.succ a) (.const "Nat"))
      (instantiate (rename Nat.succ t) (.const "Nat")) := stable p _
  simpa using back

theorem necessary (v : Deriv ((b,t)::h) (.var 0) (rename Nat.succ a) d) :
    Meet a t := by
  obtain ⟨_,_,s,eq,_⟩ := variableView v
  cases s
  exact unshift (R4.sym eq)

theorem transport_iff (p : Same g h) (l : Deriv g a (.sort u) [])
    (ok : Allowed g b a u) (r : Deriv h t (.sort u) []) :
    (∀ e z d, Deriv ((b,a)::g) e z d → Deriv ((b,t)::h) e z d) ↔ Meet a t := by
  constructor
  · intro all
    exact necessary (all _ _ _ (.var .here))
  · intro eq e z d v
    exact (p.bind l ok r eq).deriv v

-- With identical binder contracts, checking variables in just one
-- direction suffices to characterize conversion of the entire telescope.
theorem ofSlots (bs : g.map Prod.fst = h.map Prod.fst)
    (p : ∀ {i b a}, Slot g i b a → ∃ t, Slot h i b t ∧ Meet a t) : Related g h := by
  induction g generalizing h with
  | nil => cases h <;> simp_all <;> exact .nil
  | cons x xs ih =>
    obtain ⟨b,a⟩ := x
    cases h with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨c,t⟩ := y
      simp at bs
      obtain ⟨rfl,bs⟩ := bs
      obtain ⟨_,s,w⟩ := p .here
      cases s
      refine .bind (ih bs ?_) (unshift w)
      intro i b a v
      obtain ⟨_,s,w⟩ := p (.there v)
      cases s with
      | there z => exact ⟨_,z,unshift w⟩

theorem characterize (l : WF g) (r : WF h) (bs : g.map Prod.fst = h.map Prod.fst) :
    Same g h ↔ ∀ {i b a}, Slot g i b a → Deriv h (.var i) a (charge b i) := by
  constructor
  · exact fun p _ _ _ s => p.deriv (.var s)
  · intro test
    refine ⟨l,r,ofSlots bs ?_⟩
    intro i b a s
    obtain ⟨c,t,v,w,_⟩ := variableView (test s)
    have get {g : Ctx} {b : Binder} {i : Nat} {a : Expr} (q : Slot g i b a) :
        (g.map Prod.fst)[i]? = some b := by
      induction q with
      | here => rfl
      | there _ ih => simpa using ih
    have eq := get s
    rw [bs,get v] at eq
    cases eq
    exact ⟨_,v,R4.sym w⟩

-- Rebuild dependent Pi and Sigma formation, and the two-binder
-- environment of unpack. No equality of the compound types is assumed.
theorem piChange {j : Usage} {w : Universe} (p : Same g h)
    (l : Deriv g a (.sort u) []) (ok : Allowed g b a u)
    (r : Deriv h t (.sort u) []) (eq : Meet a t)
    (body : Deriv ((b,a)::g) e (.sort w) []) :
    Deriv h (.pi j b t e) (.sort (product u w)) [] :=
  .pi r ((p.allowedAcross l r eq).mp ok) ((p.bind l ok r eq).deriv body)

theorem sigmaChange {s : Binder} {w : Universe} (p : Same g h)
    (l : Deriv g a (.sort u) []) (ok : Allowed g b a u)
    (r : Deriv h t (.sort u) []) (eq : Meet a t)
    (body : Deriv ((b,a)::g) e (.sort w) []) (field : Allowed ((b,a)::g) s e w) :
    Deriv h (.sigma b s t e) (.sort (sumSort u w)) [] ∧
    Same ((s,e)::(b,a)::g) ((s,e)::(b,t)::h) := by
  have q := p.bind l ok r eq
  exact ⟨.sigma r ((p.allowedAcross l r eq).mp ok) (q.deriv body)
    (q.allowed field),q.keep body field⟩

-- Experiment only: make the expected shape visible to the existing
-- lambda rule. A proof about the exposed target is converted back to
-- the original target, with exactly the same resource demands.
def fitExposed (fuel : Nat) (term inferred target : Expr) :
    Except Checker.Error (Checker.Cert (Check.Fits term inferred target)) := do
  let view ← Check.expose fuel target
  let p ← Check.fit fuel term inferred view.term
  return ⟨by
    intro g d wf v formed
    obtain ⟨_,t⟩ := formed
    have r := Check.follow view.steps t
    exact .conv (p.down wf v ⟨_,r⟩) r t ⟨_,.refl,view.steps⟩⟩

end Yuta.Pilot.R4.Context
