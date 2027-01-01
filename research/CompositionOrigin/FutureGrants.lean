import research.CompositionOrigin.Future
import research.ResourceOrigin.GrantObservation
import Yuta.Kernel.Renaming
import Yuta.Kernel.Terms
import research.CompositionOrigin.Capture

/-! Demand summaries, binder contracts and observations of actual terms
are different carriers. The sixth/seventh boundary is on contracts.
No new runtime modes are introduced. -/
namespace CompositionOrigin.Future
open YutaUsage

namespace Demo
open Yuta.ResourceClients Yuta.ResourceClients.Erasure Yuta.ResourceClients.Dependent

theorem scale (n : Nat) : rank (clip n) = (cap 1 n).val := by
  match n with
  | 0 | 1 | _+2 => simp [clip,cap,rank]

/-- Calibrate the vector experiment against the actual kernel grades. -/
def grade (u : Term) : D := pair (clip (cost u)) (clip (cost (compile u))) (by
  rw [scale,scale]
  have := fewer u; simp only [cap]; omega)

theorem grade_iff (u v : Term) :
    eqv passes AB u v ↔ grade u = grade v := by
  rw [together]
  have e (m n : Nat) : clip m = clip n ↔ cap 1 m = cap 1 n := by
    rw [← rank_injective.eq_iff,scale,scale,Fin.ext_iff]
  change (cap 1 (cost u),cap 1 (cost (compile u))) =
    (cap 1 (cost v),cap 1 (cost (compile v))) ↔ _
  rw [Prod.mk.injEq,← e,← e]
  constructor
  · rintro ⟨p,q⟩
    apply Grade.ext
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact p
    · exact q
  · intro h
    exact ⟨congrArg (fun d : D => d.get 0) h,congrArg (fun d : D => d.get 1) h⟩

theorem allBudgets (u v : Term) :
    (∀ m, Fits m (grade u) ↔ Fits m (grade v)) ↔ eqv passes AB u v := by
  rw [Yuta.Origin.preciseAll,grade_iff]
end Demo

namespace Contract
open Yuta.Origin
open Yuta.Term Yuta.Typing Yuta.Metatheory Yuta.Admission
def same (a b : Grant) := a.weight = b.weight

/-- The only nontrivial fibre. -/
theorem fibre (a b : Grant) :
    same a b ↔ a = b ∨ (a = .index ∧ b = .copied) ∨ (a = .copied ∧ b = .index) := by
  constructor
  · intro h
    have z (m : Grant) (e : m.weight = Grant.copied.weight) :
        m = .index ∨ m = .copied := by
      have t := congrArg (fun d : D => d.get 0) e
      rw [Grant.logical_eq,Grant.logical_eq] at t
      rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
    by_cases ac : a = .copied
    · subst a
      rcases z b (Eq.symm h) with rfl|rfl <;> decide
    by_cases bc : b = .copied
    · subst b
      rcases z a h with rfl|rfl <;> decide
    exact .inl (Reference.weight_mark.mpr ⟨h,iff_of_false ac bc⟩)
  · rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl

theorem test (p : Grant → Prop) :
    allow same p ↔ (p .index ↔ p .copied) := by
  refine ⟨fun h => h _ _ rfl,fun h a b e => ?_⟩
  rcases (fibre a b).mp e with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact h
  · exact h.symm

theorem operation (f : Grant → Grant) :
    respects same f ↔ (f .index).weight = (f .copied).weight := by
  refine ⟨fun h => h _ _ rfl,fun h a b e => ?_⟩
  rcases (fibre a b).mp e with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact h
  · exact h.symm

open scoped Classical in
/-- Any extra observation over contracts either adds nothing or recovers
the whole grant. There is no intermediate partition. -/
theorem refineBy (p : Grant → Prop) (a b : Grant) :
    ((∀ w, Fits a (measure w) ↔ Fits b (measure w)) ∧ (p a ↔ p b)) ↔
      if (p .index ↔ p .copied) then same a b else a = b := by
  classical
  rw [countOnly]
  split
  · rename_i h
    exact ⟨And.left,fun e => ⟨e,(test p).mpr h a b e⟩⟩
  · rename_i h
    constructor
    · rintro ⟨e,k⟩
      rcases (fibre a b).mp e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact e
      · exact (h k).elim
      · exact (h k.symm).elim
    · rintro rfl; exact ⟨rfl,Iff.rfl⟩


theorem keepSafe : respects same keep := (operation _).mpr rfl

theorem accounting {a b : Grant} (h : same a b) (d : Sig) (g : Ctx) (t : Expr)
    (live : Bool) (capture : Uses → Prop) (k : Calls) (u : Uses) :
    (Asks d g ⟨a,t⟩ ↔ Asks d g ⟨b,t⟩) ∧
    Demand.input live a = Demand.input live b ∧
    (Demand.closure live capture k a u ↔ Demand.closure live capture k b u) ∧
    (Demand.substitution live a u ↔ Demand.substitution live b u) ∧
    (∀ v, Demand.logical.argument a u v = Demand.logical.argument b u v) := by
  have l := congrArg (fun x : D => x.get 0) (show a.weight = b.weight from h)
  rw [Grant.logical_eq,Grant.logical_eq] at l
  unfold same at h
  simp only [Asks,Demand.input,Grant.consumes,Demand.closure,Demand.substitution,
    Usage.fits_iff,Demand.argument,l,h]
  simp

/-- Exact boundary for any domain of future arguments. -/
theorem givesSafe (d : Sig) (g : Ctx) (x : Expr) :
    allow same (fun b => Gives d g b x) ↔ Copyable d (marks g) x := by
  rw [test]
  simp [Gives,show Grant.index ≠ Grant.copied by decide]

theorem domain (d : Sig) (g : Ctx) (P : Expr → Prop) :
    (∀ x, P x → allow same (fun b => Gives d g b x)) ↔
    ∀ x, P x → Copyable d (marks g) x := by
  simp only [givesSafe]

/-- In the opposite direction, a reusable value binder can demand the
mark from the context without any actual argument being supplied yet. -/
def require (d : Sig) (b : Grant) :=
  Asks d [⟨b,.univ 2⟩] ⟨.reuse,.var 0⟩

theorem require_iff (d : Sig) (b : Grant) : require d b ↔ b = .copied := by
  change (true = true → Copyable d (marks [⟨b,.univ 2⟩]) (.var 0)) ↔ _
  constructor
  · intro h
    obtain ⟨t,p,e⟩ := h rfl
    rw [starVar p] at e
    simpa [copies,marks] using e
  · rintro rfl _
    exact ⟨_,.refl,by simp [copies,marks]⟩

def arg (k : Calls) : Expr := .pi k .linear (.univ 1) (.univ 1)
def applyType (b : Grant) (k : Calls) : Expr :=
  .app (.lam .once b (.univ 2) (.univ 0)) (arg k)

theorem typed (d : Sig) (b : Grant) (k : Calls) :
    Types d [] (applyType b k) (.univ 1) := by
  have fn : Types d [] (.lam .once b (.univ 2) (.univ 0))
      (.pi .once b (.univ 2) (.univ 1)) := .lam .univ .univ
  have t : Types d [] (arg k) (.univ 2) := .pi (l := 2) (r := 2) .univ .univ
  have args : Insts d [] [] [⟨b,.univ 2⟩] [arg k] :=
    .cons (by simpa [Yuta.Term.subst,mapVars] using t) .nil
  have res : Types d [] (applyType b k) (Yuta.Term.subst [arg k] (.univ 1)) :=
    .app fn (Join.refl _) args
  simpa [Yuta.Term.subst,mapVars] using res

theorem accepted (D : Fams) (b : Grant) (k : Calls) (z : b.weight = 0) :
    (∃ u, Admit D {} true (applyType b k) u) ↔ (b = .copied → k = .many) := by
  have gives : Gives D.sig [] b (arg k) ↔ (b = .copied → k = .many) := by
    simp only [Gives,arg,Copyable.pi_iff]
  rw [← gives]
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | useApp bad => contradiction
    | useRedex _ _ _ g => exact g
  · intro g
    have p : Admit D {} (Demand.input true b) (arg k) zero :=
      .usePi (u := zero) (v := zero) (by intro h; contradiction) .useUniv .useUniv
    have ty : Types D.sig [] (arg k) (.univ 2) := .pi (l := 2) (r := 2) .univ .univ
    have ok : Fits b 0 := by rw [Usage.fits_iff,z]; exact Yuta.GrantObservation.self _
    have l := congrArg (fun x : YutaUsage.D => x.get 0) z
    rw [Grant.logical_eq] at l
    refine ⟨_,.useRedex (l := 3) (w := zero) (v := zero) (u := zero)
      ?_ .univ ty g .useUniv p .useUniv (fun _ => ok)⟩
    intro h
    change (b.logical == Q.many) = true at h
    rw [l] at h
    contradiction


/-- A consumer actually uses the permission to duplicate inhabitants of
the bound type. This is the opposite polarity to supplying an argument. -/
def repeated : Expr := .pi .once .reuse (.var 0) (.univ 0)
def client (b : Grant) : Expr := .pi .once b (.univ 2) repeated

theorem clientTyped (d : Sig) (b : Grant) : Types d [] (client b) (.univ 3) := by
  have v : Types d [⟨b,.univ 2⟩] (.var 0) (.univ 2) := by
    have h : Types d [⟨b,.univ 2⟩] (.var 0) (lift 1 (.univ 2)) :=
      .var (b := ⟨b,.univ 2⟩) rfl
    simpa [lift,mapVars] using h
  exact .pi (l := 3) (r := 2) .univ (.pi (l := 2) (r := 1) v .univ)

theorem clientAccepted (D : Fams) (b : Grant) :
    (∃ u, Admit D {} true (client b) u) ↔ b = .copied := by
  rw [← require_iff D.sig]
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | usePi _ _ body =>
      cases body with
      | usePi ask => exact ask
  · intro h
    refine ⟨zero,.usePi (u := zero) (v := zero) ?_ .useUniv
      (.usePi (u := delta 0) (v := zero) h (.useVar (show 0 < 1 by decide)) .useUniv)⟩
    intro _
    exact ⟨_,.refl,by simp [Scope.at_,place,copies]⟩

/-- Quantify over future transformations of a grant and extra tests.
The basic family of tests already includes every budget. -/
def clients (G : Ops Grant) (T : Tests Grant) : Language Unit (fun _ => Grant) where
  Op _ _ := Subtype G
  act f b := f.val b
  Test _ := Sum D (Subtype T)
  read p b := match p with
    | .inl u => Fits b u
    | .inr q => q.val b

def indist (G : Ops Grant) (T : Tests Grant) (a b : Grant) :=
  (clients G T).Same (i := ()) a b

def coarse (G : Ops Grant) (T : Tests Grant) :=
  (∀ p, T p → (p .index ↔ p .copied)) ∧
  (∀ f, G f → (f .index).weight = (f .copied).weight)

theorem base {G T a b} (h : indist G T a b) : same a b :=
  (countOnly a b).mp fun w =>
    ((clients G T).same_iff a b).mp h .done (.inl (measure w))

theorem boundary (G : Ops Grant) (T : Tests Grant) :
    indist G T .index .copied ↔ coarse G T := by
  let L := clients G T
  constructor
  · intro h
    refine ⟨fun p m => (L.same_iff ..).mp h .done (.inr ⟨p,m⟩),fun f m => ?_⟩
    let op : L.Op () () := ⟨f,m⟩
    exact base (G := G) (T := T) (a := f .index) (b := f .copied)
      ⟨L.stable.2 op _ _ h.1,L.stable.2 op _ _ h.2⟩
  · intro h
    have inv : L.Preserves (fun _ => same) := by
      constructor
      · intro i a b e p
        cases p with
        | inl u =>
          change Fits a u → Fits b u
          rw [Usage.fits_iff,Usage.fits_iff,(show a.weight = b.weight from e)]
          exact id
        | inr q => exact ((test q.val).mpr (h.1 _ q.property) a b e).mp
      · exact fun _ _ f => (operation f.val).mpr (h.2 _ f.property)
    exact ⟨L.greatest inv (show same .index .copied from rfl),
      L.greatest inv (show same .copied .index from rfl)⟩

theorem classification (G : Ops Grant) (T : Tests Grant) (a b : Grant) :
    indist G T a b ↔ a = b ∨ same a b ∧ coarse G T := by
  constructor
  · intro h
    have e := base h
    rcases (fibre ..).mp e with k|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl k
    · exact .inr ⟨e,(boundary G T).mp h⟩
    · exact .inr ⟨e,(boundary G T).mp ⟨h.2,h.1⟩⟩
  · rintro (rfl|⟨e,k⟩)
    · exact ((clients G T).same_iff ..).mpr (fun _ _ _ => Iff.rfl)
    have h := (boundary G T).mpr k
    rcases (fibre ..).mp e with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ((clients G T).same_iff ..).mpr (fun _ _ _ => Iff.rfl)
    · exact h
    · exact ⟨h.2,h.1⟩


/-- Both separators reach the full closed judgment, not just a guard. -/
def checks (D : Fams) (b : Grant) (k : Calls) :=
  ∃ u, TermOK D {} (applyType b k) (.univ 1) u
def needs (D : Fams) (b : Grant) := ∃ u, TermOK D {} (client b) (.univ 3) u

theorem checks_iff (D : Fams) {b : Grant} (z : b.weight = 0) (k : Calls) :
    checks D b k ↔ (b = .copied → k = .many) := by
  rw [← accepted D b k z]
  exact ⟨fun ⟨u,h⟩ => ⟨u,h.2.1⟩,fun ⟨u,h⟩ =>
    ⟨u,by simp only [Scope.at_,applyType,place]; exact .univ,h,Budget.nil⟩⟩

theorem needs_iff (D : Fams) (b : Grant) : needs D b ↔ b = .copied := by
  rw [← clientAccepted D b]
  exact ⟨fun ⟨u,h⟩ => ⟨u,h.2.1⟩,fun ⟨u,h⟩ =>
    ⟨u,clientTyped D.sig b,h,Budget.nil⟩⟩

theorem opposite (D : Fams) :
    same .index .copied ∧
    checks D .index .once ∧ ¬ checks D .copied .once ∧
    ¬ needs D .index ∧ needs D .copied ∧
    checks D .index .many ∧ checks D .copied .many := by
  simp only [checks_iff D (b := .index) rfl,checks_iff D (b := .copied) rfl,
    needs_iff,show Grant.index ≠ Grant.copied by decide,show Calls.once ≠ Calls.many by decide]
  exact ⟨rfl,by simp⟩

/-- Neither testing all argument types nor inspecting an internal bit
is required: a single fixed client plus the old budget tests suffices. -/
theorem full (D : Fams) (a b : Grant) :
    ((∀ w, Fits a (measure w) ↔ Fits b (measure w)) ∧
      (needs D a ↔ needs D b)) ↔ a = b := by
  rw [countOnly,needs_iff,needs_iff,← Reference.weight_mark]
end Contract


namespace Demo
open Yuta.ResourceClients Yuta.ResourceClients.Erasure Yuta.ResourceClients.Dependent

/-- What if a future client is allowed a different finite stock?
Both the logical and the executable check have the same sharp boundary. -/
def atMost (live : Bool) (n : Nat) (u : Term) :=
  cost (if live then compile u else u) ≤ n

theorem threshold (live : Bool) (n : Nat) :
    allow (eqv passes AB) (atMost live n) ↔ n ≤ 1 := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro big
    have same : eqv passes AB (many n) (many (n+1)) := by
      rw [together]
      simp only [Same,both,use,(manyCost _).2,(manyCost _).1,Prod.mk.injEq,Fin.ext_iff,cap]
      omega
    have bad := h _ _ same
    simp only [atMost,(manyCost _).2,ite_self,(manyCost _).1] at bad
    omega
  · intro small u v e
    have k := (together u v).mp e
    simp only [Same,both,use,Prod.mk.injEq,Fin.ext_iff,cap] at k
    unfold atMost
    split <;> omega

theorem exactCosts (u v : Term) :
    (∀ live n, atMost live n u ↔ atMost live n v) ↔
      cost u = cost v ∧ cost (compile u) = cost (compile v) := by
  constructor
  · intro h
    have e (b : Bool) : cost (if b then compile u else u) =
        cost (if b then compile v else v) :=
      Nat.le_antisymm ((h b _).mpr (Nat.le_refl _)) ((h b _).mp (Nat.le_refl _))
    exact ⟨e false,e true⟩
  · rintro ⟨a,b⟩ live n
    unfold atMost
    split <;> simp [a,b]

/-- Even exact type, result and compiled code do not expose all
logical requests. These terms differ only inside a ghost. -/
theorem ghostPrice :
    let u := Term.ghost (many 2)
    let v := Term.ghost (many 3)
    eqv passes AB u v ∧ index u = index v ∧ compile u = compile v ∧
      (∀ xs, output xs u = output xs v) ∧ spend u 2 = some 0 ∧ spend v 2 = none := by
  dsimp only
  refine ⟨(together _ _).mpr rfl,rfl,rfl,?_,rfl,rfl⟩
  intro xs
  simp [output]

/-- Aggregate live requests also forget whether any request was hidden. -/
theorem hidden :
    let u := many 2
    let v := Term.cat u (.ghost .x)
    eqv passes AB u v ∧ cost u = cost (compile u) ∧ cost v ≠ cost (compile v) :=
  ⟨(together _ _).mpr rfl,rfl,by decide⟩

/-- Even exact counts cannot identify the resource behind a handle.
The same two requests charge each handle once in both executions. -/
theorem alias :
    let h : OpenCore.H := fun _ => some 1
    let shared : Bool → Nat := fun _ => 0
    let separate := Bool.toNat
    (∀ i, Capture.run shared [i] h ∧ Capture.run separate [i] h) ∧
    ¬ Capture.run shared [false,true] h ∧ Capture.run separate [false,true] h := by
  dsimp only
  constructor
  · intro i
    rw [Capture.cons,Capture.cons]
    exact ⟨⟨by decide,True.intro⟩,⟨show 0 < 1 by decide,True.intro⟩⟩
  · have h := Capture.probe (h := fun _ => some 1) (p := fun _ => 0) false true 1
    have k := Capture.probe (h := fun _ => some 1) (p := Bool.toNat) false true 1
    exact ⟨fun bad => (by decide : ¬ (1 : Nat) < 1) (h.mp bad).2,
      k.mpr (by decide)⟩
end Demo
end CompositionOrigin.Future
