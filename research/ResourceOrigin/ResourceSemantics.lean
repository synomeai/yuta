import research.ResourceOrigin.ResourceAlgebra
import research.ResourceOrigin.ContractBasis

/-! # Observable usage, contracts and ownership

Stock experiments use the token laws of ResourceAlgebra. Only the type
experiment imports a language-specific copy policy. The twelve profiles
are hypothetical interfaces; the current syntax realizes seven. -/
namespace Yuta.ResourceSemantics
open Yuta.ResourceAlgebra Yuta.ResourceBalance Yuta.ContractBasis
open YutaUsage Yuta.Origin Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission
variable {S : Type} (A : Tokens S)

/-! Each invocation borrows one token and hands back the agreed stock.
The zero-invocation experiment is identity, including unused frames. -/
def calls (refund : S) : Nat → ResourceAlgebra.Step S
  | 0 => Eq
  | n+1 => time (exchange A.toSpace A.token refund) (calls refund n)

theorem readCalls (r n : Nat) :
    A.readStep (calls A (A.stock r) n) = (uses r n).rel := by
  induction n with
  | zero =>
    funext x y
    change (A.stock x = A.stock y) = (0 ≤ x ∧ x + 0 = y + 0)
    simp [A.unique.eq_iff]
  | succ n ih =>
    have e : A.stock 1 = A.token := by
      change A.join A.token A.empty = _
      rw [A.comm,A.unit]
    have h := readExchange A ⟨1,r⟩
    change A.readStep (exchange A.toSpace (A.stock 1) (A.stock r)) = _ at h
    rw [e] at h
    rw [calls,A.readTime,ih,h,timeFlow,uses]

def pays (f : Flow) (n : Nat) :=
  calls A (A.stock f.give) n (A.stock f.need) (A.stock f.give)

theorem pays_iff (f : Flow) (n : Nat) : pays A f n ↔ paid f n := by
  change A.readStep (calls A (A.stock f.give) n) f.need f.give ↔ _
  rw [readCalls]; rfl

/-- No Grant or copy certificate appears in the experiment. -/
def test (s : Stock) (w : Paths) :=
  pays A s.l (w.count false + w.count true) ∧ pays A s.r (w.count true)

theorem result (s : Stock) (w : Paths) : test A s w ↔ acceptsTrace s w := by
  simp only [test,pays_iff,acceptsTrace]

theorem kernelTest (b : Grant) (w : Paths) :
    test A (encode b) w ↔ Fits b (Origin.measure w) :=
  (result A _ _).trans (fitsTrace b w)

/-- The quantitative experiments are all unmarked spatial generators. -/
def Same (w v : Paths) :=
  ∀ s, Basic s → s.cert = 0 → (test A s w ↔ test A s v)

theorem usage (w v : Paths) :
    Same A w v ↔ Origin.measure w = Origin.measure v := by
  constructor
  · intro h
    apply (preciseAll _ _).mp
    intro b
    rw [← kernelTest A,← kernelTest A]
    have e : Basic (eraseCert (encode b)) :=
      (basic _).mpr ⟨((basic _).mp (sound b)).1, by
        have k := ((basic _).mp (sound b)).2
        simp only [size,eraseCert] at *; omega⟩
    exact h (eraseCert (encode b)) e rfl
  · intro e s hs _
    rw [result,result]
    exact realization hs w v e

theorem rights {s t : Stock} (x : Basic s) (y : Basic t) :
    (∀ w, test A s w ↔ test A t w) ↔ eraseCert s = eraseCert t := by
  simp only [result,quantitative x y]

theorem compositional {w v w' v' : Paths} (h : Same A w w') (k : Same A v v') :
    Same A (w ++ v) (w' ++ v') ∧ Same A (plug w v) (plug w' v') := by
  simp only [usage,appendD,plugD] at *
  rw [h,k]; exact ⟨rfl,rfl⟩

theorem budgets (g : Ctx) (u : Nat → D) :
    Budget g u ↔ ∀ (i : Nat) (b : Binder), g[i]? = some b →
      test A (encode b.mode) (sample (u i)) := by
  simp only [kernelTest,sampled,Budget]

/-- A single token belongs to exactly one of the two owners. -/
theorem exclusive (x y : S) :
    A.join x y = A.token ↔
      (x = A.token ∧ y = A.empty) ∨ (x = A.empty ∧ y = A.token) := by
  constructor
  · obtain ⟨m,rfl⟩ := A.onto x
    obtain ⟨n,rfl⟩ := A.onto y
    have t : A.stock 1 = A.token := by
      change A.join A.token A.empty = _
      rw [A.comm,A.unit]
    rw [← A.add,← t,A.unique.eq_iff]
    intro e
    rcases (show m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [A.comm,A.unit]
    · rw [A.unit]

theorem move (x y : S) :
    transfer A.toSpace A.token (A.token,A.empty) (x,y) ↔
    x = A.empty ∧ y = A.token := by
  constructor
  · rintro ⟨⟨p,q⟩,h,k⟩
    simp only [owners,Prod.mk.injEq,A.unit] at h k
    have e : A.join A.token A.empty = A.token := by rw [A.comm,A.unit]
    have r := A.cancel (h.1.symm.trans e.symm)
    exact ⟨k.1.trans r,by rw [k.2,← h.2,e]⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨(A.empty,A.empty),?_,?_⟩ <;> simp [owners,A.comm A.token A.empty,A.unit]

/-- A conservative transition can duplicate only the empty stock.
Conversely that stock can always be duplicated by the identity. -/
theorem diagonal (x : S) :
    (∃ f : ResourceAlgebra.Step S, Preserves id f ∧ f x (A.join x x)) ↔ x = A.empty := by
  constructor
  · rintro ⟨f,h,p⟩
    obtain ⟨n,rfl⟩ := A.onto x
    have e : A.stock n = A.join (A.stock n) (A.stock n) := h _ _ p
    rw [← A.add,A.unique.eq_iff] at e
    rw [show n = 0 by omega]; rfl
  · rintro rfl
    exact ⟨Eq,fun _ _ h => h,(A.unit _).symm⟩

/-! The type layer. The primitive structural test 'copies' is supplied by
the language. A substitution must preserve every successful test, allowing
computation of its output. This definition never mentions a Grant. -/
def Stable (d : Sig) (src dst : Nat → Bool) (s : Metatheory.Sub) :=
  ∀ t, Admission.copies d src t = true →
    ∃ v, Star (run s t) v ∧ Admission.copies d dst v = true

theorem stable_iff (d : Sig) (src dst : Nat → Bool) (s : Metatheory.Sub) :
    Stable d src dst s ↔ Images d s src dst := by
  constructor
  · intro h i m
    have k := h (.var i) (by rw [Admission.copies]; exact m)
    rw [runVar] at k
    exact k
  · intro h t p
    obtain ⟨v,r,k⟩ := copiesRun (t := t) h
    exact ⟨v,r,k p⟩

def insert (x : Expr) : Metatheory.Sub
  | 0 => x
  | n+1 => .var n

/-- A copyable type is exactly an admissible replacement for an index
whose structural test succeeds. Testing the variable alone is complete. -/
theorem replacement (d : Sig) (free : Nat → Bool) (x : Expr) (flag : Bool) :
    Stable d (fun i => match i with | 0 => flag | n+1 => free n) free (insert x) ↔
    (flag = true → Copyable d free x) := by
  rw [stable_iff]
  constructor
  · exact fun h k => h 0 k
  · intro h i e
    cases i with
    | zero => exact h e
    | succ i => exact ⟨_,.refl,by rw [insert,Admission.copies]; exact e⟩

theorem gives (d : Sig) (g : Ctx) (b : Grant) (x : Expr) :
    Stable d (under b (marks g)) (marks g) (insert x) ↔ Gives d g b x := by
  have e : under b (marks g) =
      (fun i => match i with | 0 => b.marked | n+1 => marks g n) := by
    funext i
    cases i with
    | zero => apply Bool.eq_iff_iff.mpr; simp [Admission.under,Grant.marked_iff]
    | succ => rfl
  rw [e,replacement,Grant.marked_iff]; rfl

theorem stableCopy (d : Sig) (free : Nat → Bool) (x : Expr) :
    Stable d (fun i => match i with | 0 => true | n+1 => free n) free (insert x) ↔
      Copyable d free x := by
  rw [replacement]; simp

open Yuta.GrantObservation

/-- Plain accounting alone never detects which zero-usage binder was
promised. One well-typed replacement distinguishes the remaining pair. -/
theorem complete (d : Sig) (b c : Grant) :
    ((∀ w, test A (encode b) w ↔ test A (encode c) w) ∧
     (Stable d (under b (marks [])) (marks []) (insert token) ↔
      Stable d (under c (marks [])) (marks []) (insert token))) ↔ b = c := by
  simp only [kernelTest,gives,seven]

theorem noQuantityRule (d : Sig) :
    ¬ ∃ P : (Paths → Prop) → Prop, ∀ b : Grant,
      P (test A (encode b)) ↔ Gives d [] b token := by
  rintro ⟨P,h⟩
  have yes := (h .index).mpr ((probe d _).mpr (by decide))
  exact (probe d _).mp ((h .copied).mp yes) rfl

/-- The strongest copyable closure annotation, where the type may be
chosen, is observable by replaying the capture history twice. -/
theorem promotion {D : Fams} {G : Scope} {b : Grant} {a e t : Expr} {u : Uses}
    (one : TermOK D G (.lam .once b a e) (.pi .once b a t) u) :
    (∃ k, TermOK D G (.lam k b a e) (.pi k b a t) u ∧
      Copyable D.sig (marks G.ctx) (G.at_ (.pi k b a t))) ↔
    ∀ (i : Nat) (z : Binder), G.frame[i]? = some z →
      test A (encode z.mode) (sample (u i) ++ sample (u i)) := by
  rw [ClosureBalance.copyableChoice one,← ClosureBalance.unlimited,
      Composition.twice one.2.2]
  simp only [kernelTest,appendD,sampled,Budget,plus]

/-- An accepted closure with a fixed interface need not publish its
maximal capability. Both annotations have the very same capture bill. -/
theorem fixedInterface :
    (∀ k, ClosureBalance.Examples.returnsOuter .reuse k) ∧
    ¬ ∃ P : Uses → Prop, ∀ k : Calls,
      (P (tail (delta 1)) ↔ Copyable ClosureBalance.Examples.env.sig
        (marks (ClosureBalance.Examples.outer .reuse).ctx)
        (.pi k .index (.univ 1) (.univ 1))) := by
  refine ⟨Composition.ambiguity.1,?_⟩
  rintro ⟨P,h⟩
  simp only [ClosureBalance.piCopy] at h
  exact Calls.noConfusion ((h .once).mp ((h .many).mpr rfl))

/-- What forces the seventh class? We allow an optional structural
requirement only at a contract admitting no nonempty histories.
This is an explicit language restriction, not a law of composition. -/
def Silent (s : Stock) := ∀ w, test A s w → w = []

theorem silent (b : Grant) : Silent A (encode b) ↔ b.logical = 0 := by
  constructor
  · intro h
    have ok : test A (encode b) (sample b.weight) := by
      rw [kernelTest,sampled,Usage.fits_iff]; exact self _
    have e := h _ ok
    have z := (measure_zero _).mpr e
    rw [sampled] at z
    rw [← Grant.logical_eq,z]; rfl
  · intro h w ok
    rw [kernelTest,Usage.fits_iff] at ok
    have zero : b.weight.get 0 = 0 := (Grant.logical_eq b).trans h
    apply (measure_zero _).mp
    exact noPaid (((ok 0).2 (by rw [zero]; decide)).trans zero)

/-- Start with the six quantitative experiments and choose whether a
replacement must preserve the positive test at the new variable. -/
def profiles (restrict : Bool) : List (Stock × Bool) :=
  (basis.filter (·.cert == 0)).flatMap fun s =>
    if restrict && s.l.need != 0 then [(s,false)] else [(s,false),(s,true)]

theorem profileCount :
    (profiles true).Nodup ∧ (profiles true).length = 7 ∧
    (profiles false).Nodup ∧ (profiles false).length = 12 := by decide

theorem allowed (s : Stock) (flag : Bool) :
    (s,flag) ∈ profiles true ↔
    Basic s ∧ s.cert = 0 ∧ (flag = true → Silent A s) := by
  have m : (s,flag) ∈ profiles true ↔
      Basic s ∧ s.cert = 0 ∧ (flag = true → s.l.need = 0) := by
    simp only [profiles,List.mem_flatMap,List.mem_filter,enumerated,beq_iff_eq]
    constructor
    · rintro ⟨t,⟨h,k⟩,e⟩
      split at e <;> simp at e
      · obtain ⟨rfl,rfl⟩ := e; exact ⟨h,k,by simp⟩
      · rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
    · rintro ⟨h,k,a⟩
      refine ⟨s,⟨h,k⟩,?_⟩
      cases flag <;> by_cases z : s.l.need = 0 <;> simp_all
  rw [m]
  apply and_congr_right
  intro h
  obtain ⟨b,rfl⟩ := (representable _).mp h
  rw [silent]
  have e : (encode b).l.need = 0 ↔ b.logical = 0 := by
    change (flow b.logical).need = 0 ↔ b.logical = 0
    cases b.logical <;> decide
  rw [e]

def profile (b : Grant) := (eraseCert (encode b), b.marked)

theorem profileRange (p : Stock × Bool) :
    p ∈ profiles true ↔ ∃ b, profile b = p := by
  have e : profiles true =
      [Grant.index,.copied,.erased,.linear,.ghostReuse,.mixed,.reuse].map profile := by decide
  rw [e,List.mem_map]
  constructor
  · rintro ⟨b,_,h⟩; exact ⟨b,h⟩
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_,rfl⟩
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- All twelve choices are distinguishable if the silent-only
restriction is dropped. This is an observation on abstract interfaces,
not a claim that all twelve are well-formed Yuta binders. -/
def replacementTest (d : Sig) (flag : Bool) :=
  Stable d (fun i => match i with | 0 => flag | _+1 => false) (fun _ => false) (insert token)

theorem distinguishProfiles (d : Sig) {s t : Stock} {a b : Bool}
    (x : (s,a) ∈ profiles false) (y : (t,b) ∈ profiles false) :
    ((∀ w, test A s w ↔ test A t w) ∧ (replacementTest d a ↔ replacementTest d b)) ↔
      (s,a) = (t,b) := by
  have base {u : Stock} {f : Bool} (h : (u,f) ∈ profiles false) :
      Basic u ∧ eraseCert u = u := by
    simp [profiles,enumerated] at h
    rcases h with ⟨v,⟨i,j⟩,k⟩
    have e : u = v := by rcases k with h|h <;> exact h.1
    subst u; exact ⟨i,by cases v; simp_all [eraseCert]⟩
  have negative (f : Bool) : replacementTest d f ↔ f = false := by
    unfold replacementTest
    rw [replacement]
    simp [token,ClosureBalance.piCopy]
  rw [rights A (base x).1 (base y).1,(base x).2,(base y).2,negative,negative,Prod.mk.injEq]
  cases a <;> cases b <;> simp

theorem restrictedSubset {p : Stock × Bool} (h : p ∈ profiles true) :
    p ∈ profiles false := by
  simp only [profiles,List.mem_flatMap] at *
  obtain ⟨s,k,m⟩ := h
  refine ⟨s,k,?_⟩
  split at m <;> simp_all

#print axioms Yuta.ResourceSemantics.readCalls
#print axioms Yuta.ResourceSemantics.pays_iff
#print axioms Yuta.ResourceSemantics.result
#print axioms Yuta.ResourceSemantics.kernelTest
#print axioms Yuta.ResourceSemantics.usage
#print axioms Yuta.ResourceSemantics.rights
#print axioms Yuta.ResourceSemantics.compositional
#print axioms Yuta.ResourceSemantics.budgets
#print axioms Yuta.ResourceSemantics.exclusive
#print axioms Yuta.ResourceSemantics.move
#print axioms Yuta.ResourceSemantics.diagonal
#print axioms Yuta.ResourceSemantics.stable_iff
#print axioms Yuta.ResourceSemantics.replacement
#print axioms Yuta.ResourceSemantics.gives
#print axioms Yuta.ResourceSemantics.stableCopy
#print axioms Yuta.ResourceSemantics.complete
#print axioms Yuta.ResourceSemantics.noQuantityRule
#print axioms Yuta.ResourceSemantics.promotion
#print axioms Yuta.ResourceSemantics.fixedInterface
#print axioms Yuta.ResourceSemantics.silent
#print axioms Yuta.ResourceSemantics.profileCount
#print axioms Yuta.ResourceSemantics.allowed
#print axioms Yuta.ResourceSemantics.profileRange
#print axioms Yuta.ResourceSemantics.distinguishProfiles
#print axioms Yuta.ResourceSemantics.restrictedSubset
end Yuta.ResourceSemantics
