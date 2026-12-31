import research.StructuralOrigin.Transport
import research.StructuralOrigin.Local
import research.ResourceOrigin.Six
import research.StructuralOrigin.Kernel
import Yuta.Kernel.Runs

/-!
# What can context maps recover?

Relative representation, not a claim of an absolute smallest presentation.
The maps already use Yuta.Typing.Maps and structural clients. The one-port test
uses the existing budget algebra; certified retains the written Admit route.
The execution theorem is conditional on the existing operational laws.
No equality of physical heaps or erasure of these assumptions is asserted.

Prior work: archived YutaPrimitives (sections), StructuralOrigin.Transport
and Local (clients and observers), ResourceOrigin.Six (path measurement),
Closure.Cut and Separation (linearity of use and loss under placement),
Yuta.Admission.Tables, SlotCode and Runs (linking, emission, convergence).
-/
namespace Yuta.ContextBasis
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Structural

/-! Maps point from the supplying context h to the requested context g.
Morphisms carry no budgets: aliasing is analysed separately below.
This specializes the section-at-identity argument of the archived
YutaPrimitives (7ce48cd3^), using actual kernel substitutions. -/
variable {d : Yuta.Typing.Sig} {g h k : Ctx} {s r : Yuta.Metatheory.Sub} {b : Binder} {x : Expr}

structure Arrow (d : Yuta.Typing.Sig) (h g : Ctx) (s : Yuta.Metatheory.Sub) : Prop where
  types : Yuta.Typing.Maps d s g h
  structural : Pull d (marks g) (marks h) s

theorem unit : Arrow d g g .var := by
  refine ⟨?_,Structural.identity⟩
  intro i b p
  rw [idRun,id_eq]
  exact .var p

theorem comp (ok : Yuta.Typing.Tidy d) (f : Arrow d h g s) (q : Arrow d k h r) :
    Arrow d k g (run r ∘ s) := by
  refine ⟨?_,Structural.chain f.structural q.structural⟩
  intro i b e
  rw [← runRun]
  exact Yuta.Typing.substitution ok (f.types i b e) q.types

theorem preserves (ok : Yuta.Typing.Tidy d) :
    Arrow d h g s ↔
      (∀ t a, Yuta.Typing.Types d g t a → Yuta.Typing.Types d h (run s t) (run s a)) ∧
      (∀ a, Copyable d (marks g) a → Copyable d (marks h) (run s a)) := by
  constructor
  · intro f
    refine ⟨fun _ _ j => Yuta.Typing.substitution ok j f.types,fun a c => ?_⟩
    exact (exactCopy ..).mp (f.structural (a,2) ((exactCopy ..).mpr c))
  · rintro ⟨j,c⟩
    refine ⟨?_,transfer.mpr ?_⟩
    · intro i b e
      simpa only [runVar] using j _ _ (.var e)
    · intro i e
      have z := c (.var i) ((exactCopy ..).mp ((variableTest i).mpr e))
      rw [runVar] at z
      exact (exactCopy ..).mpr z

theorem extendCopy :
    Pull d (marks (b::g)) (marks h) (Yuta.Metatheory.Sub.put s x) ↔
    Pull d (marks g) (marks h) s ∧ Gives d h b.mode x := by
  rw [transfer,transfer,marksCons]
  constructor
  · intro f
    refine ⟨fun i e => f (i+1) e,fun eq => (exactCopy ..).mp ?_⟩
    exact f 0 (by simp [Yuta.Admission.under,eq])
  · rintro ⟨f,p⟩ (_|i) e
    · exact (exactCopy ..).mpr (p (by simpa [Yuta.Admission.under] using e))
    · exact f i e

theorem extend :
    Arrow d h (b::g) (Yuta.Metatheory.Sub.put s x) ↔
    Arrow d h g s ∧ Yuta.Typing.Types d h x (run s b.ty) ∧ Gives d h b.mode x := by
  constructor
  · rintro ⟨j,p⟩
    obtain ⟨j,t⟩ := Yuta.Typing.Maps.push_iff.mp j
    obtain ⟨p,c⟩ := extendCopy.mp p
    exact ⟨⟨j,p⟩,t,c⟩
  · rintro ⟨f,t,c⟩
    exact ⟨Yuta.Typing.Maps.push_iff.mpr ⟨f.types,t⟩,extendCopy.mpr ⟨f.structural,c⟩⟩

def sectionAt (d : Yuta.Typing.Sig) (g : Ctx) (m : Mode) (a x : Expr) :=
  Arrow d g (⟨m,a⟩::g) (Yuta.Metatheory.Sub.put .var x)

theorem typeSection (a : Expr) :
    sectionAt d g .index a x ↔ Yuta.Typing.Types d g x a := by
  rw [sectionAt,extend,idRun,id_eq]
  exact ⟨fun h => h.2.1,fun j => ⟨unit,j,fun e => by cases e⟩⟩

theorem copySection (a : Expr) :
    sectionAt d g .copied a x ↔ Yuta.Typing.Types d g x a ∧ Copyable d (marks g) x := by
  rw [sectionAt,extend,idRun,id_eq]
  exact ⟨fun h => ⟨h.2.1,h.2.2 rfl⟩,fun ⟨j,c⟩ => ⟨unit,j,fun _ => c⟩⟩

/-- Given the projection (forgetting the newest slot), all lifts have a
unique head. No well-formedness of the binder is inferred here. -/
def forgetHead (s : Yuta.Metatheory.Sub) : Yuta.Metatheory.Sub := fun i => s (i+1)

theorem universal (p : Arrow d h (b::g) r) (base : forgetHead r = s) :
    ∃ x, (r = Yuta.Metatheory.Sub.put s x ∧ Yuta.Typing.Types d h x (run s b.ty) ∧ Gives d h b.mode x) ∧
      ∀ y, r = Yuta.Metatheory.Sub.put s y → y = x := by
  subst s
  have e : r = Yuta.Metatheory.Sub.put (forgetHead r) (r 0) := by funext i; cases i <;> rfl
  refine ⟨r 0,⟨e,?_⟩,fun y a => (congrFun a 0).symm⟩
  exact (extend.mp (show Arrow d h (b::g) (Yuta.Metatheory.Sub.put (forgetHead r) (r 0)) by rw [← e]; exact p)).2

-- In a tidy signature even the category of *all* typed substitutions
-- can be tested using these single-slot sections.
theorem testAll (ok : Yuta.Typing.Tidy d) :
    Arrow d h g s ↔
    (∀ t a, sectionAt d g .index a t → sectionAt d h .index (run s a) (run s t)) ∧
    (∀ i, marks g i = true → Copyable d (marks h) (s i)) := by
  simp only [typeSection,← exactCopy]
  constructor
  · intro f
    exact ⟨((preserves ok).mp f).1,transfer.mp f.structural⟩
  · rintro ⟨j,c⟩
    refine ⟨?_,transfer.mpr c⟩
    intro i b e
    simpa only [runVar] using j _ _ (.var e)

/-- Resource maps pull demands back to suppliers. Preservation is
contravariant. This is the budget part, not a claim that every function
on Uses comes from a syntactic substitution. -/
def Safe (h g : Ctx) (f : Uses → Uses) :=
  ∀ u, Yuta.Typing.Budget g u → Yuta.Typing.Budget h (f u)

theorem safeId : Safe g g id := fun _ j => j

theorem safeComp {f q : Uses → Uses} (a : Safe h g f) (b : Safe k h q) :
    Safe k g (q ∘ f) := fun u p => b _ (a u p)

abbrev one : Binder := ⟨.pass .linear,.univ 0⟩
def wire (u : Uses) (v : Uses) := times (v 0) u

theorem oneBudget (v : Uses) : Yuta.Typing.Budget [one] v ↔ v 0 = 1 := by
  constructor
  · intro h
    exact (h 0 one rfl).exact rfl
  · rintro e (_|i) b j
    · cases j; rw [e]; decide
    · simp at j

theorem budgetSection (u : Uses) : Safe g [one] (wire u) ↔ Yuta.Typing.Budget g u := by
  have aux (v : Uses) (h : v 0 = 1) : wire u v = u := by
    funext i; unfold wire times; rw [h,Rig.om]
  constructor
  · intro p
    have q := p (fun _ => 1) ((oneBudget _).mpr rfl)
    rwa [aux _ rfl] at q
  · intro p v h
    rw [aux v ((oneBudget v).mp h)]
    exact p

/-- Duplicating a variable is type preserving but violates a linear
supplier's budget. Both projections separately admit a single demand. -/
def aliasSub : Yuta.Metatheory.Sub := fun _ => .var 0
def merge (u : Uses) := plus (times (u 0) (delta 0)) (times (u 1) (delta 0))

theorem aliasGap (d : Yuta.Typing.Sig) :
    Arrow d [one] [one,one] aliasSub ∧ ¬ Safe [one] [one,one] merge := by
  constructor
  · refine ⟨?_,transfer.mpr ?_⟩
    · intro i b p
      have t := Yuta.Typing.Derivation.var (conversion := true) (d := d) (g := [one]) (i := 0) (b := one) rfl
      have e : b = one := by
        have := List.mem_of_getElem? p
        simpa using this
      subst b
      simpa [aliasSub,one,lift,mapVars] using t
    · rintro (_|_|i) e <;> simp [marks,one] at e
  · intro p
    have w : Yuta.Typing.Budget [one,one] (fun _ => 1) := by
      intro i b j
      have e : b = one := by simpa using List.mem_of_getElem? j
      subst b; change Fits (.pass .linear) 1; decide
    have e := (oneBudget _).mp (p _ w)
    have f := congrArg (fun x : D => x.get 1) e
    cases f


/-- A coherent choice of filling after every reindexing is represented by
one section. Naturality only at identity is used in the reverse direction. -/
theorem natural (ok : Yuta.Typing.Tidy d) (F : Ctx → Yuta.Metatheory.Sub → Expr) :
    ((∀ h s, Arrow d h g s → Arrow d h (b::g) (Yuta.Metatheory.Sub.put s (F h s))) ∧
     (∀ h k s r, Arrow d h g s → Arrow d k h r →
       F k (run r ∘ s) = run r (F h s))) ↔
    (sectionAt d g b.mode b.ty (F g .var) ∧
     ∀ h s, Arrow d h g s → F h s = run s (F g .var)) := by
  constructor
  · rintro ⟨l,n⟩
    refine ⟨l _ _ unit,fun h s p => ?_⟩
    have eq : run s ∘ Expr.var = s := funext (runVar s)
    simpa only [eq] using n g h .var s unit p
  · rintro ⟨j,e⟩
    constructor
    · intro h s p
      rw [e _ _ p]
      have w : run s ∘ Yuta.Metatheory.Sub.put .var (F g .var) = Yuta.Metatheory.Sub.put s (run s (F g .var)) := by
        funext i; cases i with
        | zero => rfl
        | succ i => exact runVar s i
      rw [← w]
      exact comp ok j p
    · intro h k s r p q
      rw [e _ _ (comp ok p q),e _ _ p,runRun]

/-- The one-port action is forced on supported coordinates by scaling
and locality. Out-of-scope indices of Uses are irrelevant. -/
theorem wireUnique (f : Uses → Uses)
    (locality : ∀ v w : Uses, v 0 = w 0 → f v = f w)
    (scale : ∀ a v, f (times a v) = times a (f v)) :
    f = wire (f (delta 0)) := by
  funext v
  exact (locality v (times (v 0) (delta 0)) (by simp [times,delta]; rw [Rig.mc,Rig.om])).trans (scale _ _)


/-- For a forward-stable observer, the precise extra assumptions selecting
linearity are hiding one edge in a nonsingleton client and rejecting discard. -/
theorem exactLinear (F : Rigidity.Forward) :
    (Hide F ∧ ¬ Structural.Live F []) ↔
      ∀ w, Structural.Live F w ↔ Fits (.pass .linear) (Origin.measure w) := by
  have e (w) : Fits (.pass .linear) (Origin.measure w) ↔ Accept (.pass .linear) w := by
    rw [Origin.fitsPaths, Origin.permission, Structural.path]
  simp only [e]
  constructor
  · rintro ⟨h,no⟩
    rcases (minimal F).mp h with p|p
    · exact p
    · exact (no ((p []).mpr ((Structural.path ..).mpr (by simp [Origin.policy,Origin.allows])))).elim
  · intro p
    exact ⟨(minimal F).mpr (.inl p),fun h => by cases (privateLive _).mp ((p []).mp h)⟩

theorem probesFail :
    ∃ F : Rigidity.Forward, ¬ Structural.Live F [] ∧ ¬ Structural.Live F [true,true] ∧
      Structural.Live F [true,true,true] ∧
      ¬ (∀ w, Structural.Live F w ↔ Fits (.pass .linear) (Origin.measure w)) := by
  obtain ⟨a,b,c,n⟩ := Structural.odd
  exact ⟨_,a,b,c,fun p => n ((exactLinear _).mpr p).1⟩

variable {D : Fams} {S : Scope} {t a : Expr} {u : Uses}

/-- Keep the written route: the placed term alone loses information. -/
def certified (D : Fams) (S : Scope) (t a : Expr) (u : Uses) :=
  sectionAt D.sig S.ctx .index (S.at_ a) (S.at_ t) ∧
  Admit D S true t u ∧ Safe S.frame [one] (wire u)

theorem iffTerm : certified D S t a u ↔ TermOK D S t a u := by
  rw [certified,typeSection,budgetSection]

theorem reconstruct : (∃ u, certified D S t a u) ↔ Structural.Valid D S t a := by
  simp only [iffTerm,Structural.term]

namespace Placement

-- Closed variant of research/Closure/Separation, with no free input.
def drop (b : Mode) : Expr := .app (.lam .many b (.univ 1) (.univ 0)) (.univ 0)

theorem discards (D : Fams) (b : Mode) (ordinary : b ≠ .copied) :
    (∃ u, certified D (scope []) (drop b) (.univ 1) u) ↔ Fits b 0 := by
  simp only [iffTerm]
  constructor
  · rintro ⟨u,p⟩
    have j := p.admit
    unfold drop at j
    cases j with
    | useApp h => cases h
    | useRedex _ _ _ _ _ _ w fit => cases w; exact fit rfl
  · intro h
    refine ⟨_,.univ,.redex ?_ ⟨2,.univ⟩ .univ (fun e => (ordinary e).elim)
      .useUniv .useUniv .useUniv (fun _ => h),?_⟩
    · intro _
      exact ⟨_,.refl,by simp [Scope.at_,place,copies]⟩
    · intro i c e
      change ([] : Ctx)[i]? = some c at e
      simp at e

theorem gap (D : Fams) :
    (∀ σ : Yuta.Metatheory.Sub, run σ ((scope []).at_ (drop .index)) =
      run σ ((scope []).at_ (drop (.pass .linear)))) ∧
    (∃ u, certified D (scope []) (drop .index) (.univ 1) u) ∧
    ¬ (∃ u, certified D (scope []) (drop (.pass .linear)) (.univ 1) u) := by
  rw [discards D .index (by decide),discards D (.pass .linear) (by decide)]
  exact ⟨fun _ => by simp only [drop,Scope.at_,place],by decide,by decide⟩
end Placement


/-- A typed section into a copied slot is exactly a typed section
which can serve every finite number of structural clients. -/
theorem allClients :
    sectionAt d g .copied a x ↔
      sectionAt d g .index a x ∧ ∀ n, Supports d (marks g) x n := by
  rw [copySection,typeSection,← exactCopy,(Structural.structural ..).2]

theorem distinguish (d : Yuta.Typing.Sig) :
    sectionAt d [one] .index (.univ 0) (.var 0) ∧
    ¬ sectionAt d [one] .copied (.univ 0) (.var 0) := by
  rw [typeSection,copySection,← exactCopy,variableTest]
  refine ⟨?_,fun h => by cases h.2⟩
  simpa [one,lift,mapVars] using (Yuta.Typing.Derivation.var (d := d) (g := [one]) (i := 0) (b := one) rfl)

open Surface.Machine

theorem emit (p : certified D S t a u) :
    ∃ out : Direct.Output D.sig S t,
      ∀ l {z : Native.Target} (o : Native.Ops z.Out) f,
        Generates o D.sig S l t f ↔ out.build l .same o = f :=
  p.2.1.generation

/-- No assumed code, loading proof or read set for the empty scope.
A table and an execution interpreting the primitives are still essential
inputs to this proof. Uniqueness is for a fixed execution. -/
theorem execute (z : Native.Target) (R : Execution z.Out) (T : Yuta.Admission.Table D)
    (p : certified D (scope []) t a u) :
    ∃ c v, Generates R.ops D.sig (scope []) [] t c ∧
      HoldsFor R D true v ((scope []).at_ t) ∧
      (∃ n, ∀ m ≥ n, R.eval m [] c = .ok v) ∧
      ∀ c' v', Generates R.ops D.sig (scope []) [] t c' →
        (∃ n, ∀ m ≥ n, R.eval m [] c' = .ok v') → c' = c ∧ v' = v := by
  obtain ⟨out⟩ := p.2.1.output
  have gen := out.generated [] (z := z) R.ops
  have e := evalRunsOn (R := R) T (is := []) (r := []) (g := []) .nil
    (by simp [Whole]) (.inr ⟨rfl,by simp⟩) (iffTerm.mp p).typed p.2.1
    (fun i h => by have z : i < 0 := h.2.2; omega)
    (by simp) gen
  obtain ⟨v,h,n,stable⟩ := e
  refine ⟨_,v,gen,h,⟨n,stable⟩,?_⟩
  rintro c' v' other ⟨k,ok⟩
  cases gen.unique other
  exact ⟨rfl,Except.ok.inj ((ok (max n k) (Nat.le_max_right ..)).symm.trans
    (stable _ (Nat.le_max_left ..)))⟩


/-- Transport of full certificates. An arbitrary Arrow has no such
guarantee (aliasGap). A checked link supplies a concrete instance. -/
def Carries (D : Fams) (S H : Scope) (s : Yuta.Metatheory.Sub) (f : Uses → Uses) :=
  ∀ t a u, certified D S t a u → certified D H (run s t) (run s a) (f u)

theorem carriesId : Carries D S S .var id := by
  intro t a u h
  simpa only [idRun,id] using h

theorem carriesComp {H K : Scope} {f q : Uses → Uses}
    (p : Carries D S H s f) (l : Carries D H K r q) :
    Carries D S K (run r ∘ s) (q ∘ f) := by
  intro t a u j
  simpa only [runRun,Function.comp_apply] using l _ _ _ (p _ _ _ j)

theorem link (ok : Yuta.Typing.Ready D.sig) {is} (l : Linked D is)
    (free : ∀ i m, l.ren.back i = none → l.out.scope.names[i]? = some m → Fits m 0) :
    Carries D (scope is) (scope l.out.items) l.ren.sub l.ren.pull :=
  fun _ _ _ p => iffTerm.mpr (l.term ok (iffTerm.mp p) free)

namespace Limits

/-- Same contexts and functions, different choices of the display map.
Even the existence of a section depends on this choice. -/
def splits (p : Bool → Bool) := ∃ t : Bool → Bool, ∀ x, p (t x) = x

theorem displayGap : splits id ∧ ¬ splits (fun _ => false) :=
  ⟨⟨id,fun _ => rfl⟩,fun ⟨_,h⟩ => Bool.noConfusion (h true)⟩

/-- A one-object category with arrows Bool, composition xor, identity false.
Both actions preserve every predicate of the first coordinate. -/
abbrev State := Bool × Bool
def act (flip f : Bool) (x : State) : State := (x.1, (flip && f) ^^ x.2)
def Laws (e : Bool → State → State) :=
  (∀ x, e false x = x) ∧
  (∀ f g x, e (f ^^ g) x = e f (e g x)) ∧
  (∀ (P : Bool → Prop) f x, P (e f x).1 ↔ P x.1)

theorem executionGap :
    ∃ e e', Laws e ∧ Laws e' ∧ e true (true,false) ≠ e' true (true,false) := by
  have law (b : Bool) : Laws (act b) := by
    refine ⟨?_,?_,fun _ _ _ => Iff.rfl⟩
    · rintro ⟨a,c⟩; cases b <;> cases c <;> rfl
    · rintro f g ⟨a,c⟩; cases b <;> cases f <;> cases g <;> cases c <;> rfl
  exact ⟨_,_,law false,law true,by decide⟩

/-- Knowing the exact pullback of every postcondition separates total
functions. Merely requiring preservation does not supply these pullbacks. -/
theorem observable {X Y : Type} (f g : X → Y) :
    (∀ (P : Y → Prop) x, P (f x) ↔ P (g x)) ↔ f = g := by
  constructor
  · intro h
    funext x
    exact (h (fun y => f x = y) x).mp rfl
  · rintro rfl _ _
    exact Iff.rfl

end Limits
end Yuta.ContextBasis
