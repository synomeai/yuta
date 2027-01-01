import research.CoGeneration.Observation

/-!
An observable specification on already parsed trees. Only the reachable
child tuples must satisfy the local equation. Locality gives mathematical
existence of a fold on the image. Executable code needs a supplied local
algorithm or a computable section; classical choice is confined to proofs.
-/
namespace CoGeneration.ObservedFold
open Observation
variable {I : Type} {S : Sig I} {B X K : I → Type} {i j : I}

abbrev View (S : Sig I) (B : I → Type) := ∀ i, Tree S i → B i

def Local (o : View S B) (b : Alg S B) :=
  ∀ i a k, o i (.node a k) = b i a (fun p => o _ (k p))

/-- The main equivalence, including the converse on reachable children. -/
theorem exactFold (o : View S B) (b : Alg S B) :
    Local o b ↔ o = fold b :=
  ⟨(initial b).unique o,fun h => h.symm ▸ (show Local (fold b) b from fun _ _ _ => rfl)⟩

theorem fusion (a : Alg S X) (b : Alg S B) (project : ∀ i, X i → B i) :
    (∀ i (r : S.Rule i) (k : ∀ p, Tree S (S.next i r p)), project i (a i r (fun p => fold a _ (k p))) =
      b i r (fun p => project _ (fold a _ (k p)))) ↔
    (fun i t => project i (fold a i t)) = fold b :=
  exactFold (fun i t => project i (fold a i t)) b

/-- A specification may admit many derivations. It must determine one
observable result, which can itself be an Option encoding rejection. -/
def Reports (L : Law S X) (project : ∀ i, X i → B i)
    (t : Tree S i) (z : B i) := ∃ x, holds L t x ∧ project i x = z

theorem generated (L : Law S X) (project : ∀ i, X i → B i) (o : View S B)
    (spec : ∀ i (t : Tree S i) z, Reports L project t z ↔ o i t = z)
    (b : Alg S B) :
    Local o b ↔ ∀ i (t : Tree S i) z,
      Reports L project t z ↔ Nonempty (Check (computed b) i t z) := by
  simp only [spec,computedIff,exactFold]
  constructor
  · rintro rfl i t z; exact eq_comm
  · intro h; funext i t; exact (h i t _).mpr rfl

/-- Equality of observations is preserved under a constructor. -/
def Stable (o : View S B) :=
  ∀ i (a : S.Rule i) (x y : ∀ p, Tree S (S.next i a p)),
    (∀ p, o _ (x p) = o _ (y p)) → o i (.node a x) = o i (.node a y)

theorem stable {o : View S B} {b : Alg S B} (h : Local o b) : Stable o := by
  intro i a x y e
  rw [h,h,funext e]

abbrev Image (o : View S B) (i : I) := {v : B i // ∃ t, o i t = v}
def image (o : View S B) : View S (Image o) := fun _ t => ⟨_,t,rfl⟩

def assemble (o : View S B) (rep : ∀ i, Image o i → Tree S i) : Alg S (Image o) :=
  fun i a u => image o i (.node a fun p => rep _ (u p))

theorem sectionLaw (o : View S B) (rep : ∀ i, Image o i → Tree S i)
    (right : ∀ i u, o i (rep i u) = u.val) (h : Stable o) :
    Local (image o) (assemble o rep) :=
  fun i a k => Subtype.ext (h i a k _ (fun p => (right _ (image o _ (k p))).symm))

/-- The restriction to the image removes arbitrary behaviour off the image. -/
theorem factor (o : View S B) :
    Stable o ↔ ∃ b : Alg S (Image o), image o = fold b ∧
      ∀ d : Alg S (Image o), image o = fold d → d = b := by
  constructor
  · intro h
    let rep := fun i (u : Image o i) => Classical.choose u.property
    have right (i) (u : Image o i) : o i (rep i u) = u.val :=
      Classical.choose_spec u.property
    refine ⟨assemble o rep,(exactFold ..).mp (sectionLaw o rep right h),?_⟩
    intro d hd
    funext i a u
    have eq := (exactFold ..).mpr hd i a (fun p => rep _ (u p))
    have e : (fun p => image o _ (rep _ (u p))) = u :=
      funext fun p => Subtype.ext (right _ _)
    rw [e] at eq
    exact eq.symm
  · rintro ⟨b,h,_⟩ i a x y p
    exact congrArg Subtype.val (stable ((exactFold ..).mpr h) i a x y
      (fun k => Subtype.ext (p k)))


/-- Independent local rules suffice: the parent may forget every hidden
witness. Progress supplies at least one annotation at each node. -/
theorem fromLaw (L : Law S X) (project : ∀ i, X i → B i) (b : Alg S B)
    (progress : ∀ i a u, ∃ r, L i a r u)
    (step : ∀ i a r u, L i a r u → project i r = b i a (fun p => project _ (u p))) :
    ∀ i (t : Tree S i) z, Reports L project t z ↔ fold b i t = z := by
  have witness : ∀ i (t : Tree S i), ∃ r, holds L t r := by
    apply inductionOf
    intro i a k ih
    let u := fun p => Classical.choose (ih p)
    obtain ⟨r,h⟩ := progress i a u
    exact ⟨r,(localIff ..).mpr ⟨u,h,fun p => Classical.choose_spec (ih p)⟩⟩
  let o : View S B := fun i t => project i (Classical.choose (witness i t))
  have fixed : ∀ i (t : Tree S i) r, holds L t r → project i r = o i t := by
    apply inductionOf
    intro i a k ih r hr
    obtain ⟨u,hu,pu⟩ := (localIff ..).mp hr
    obtain ⟨v,hv,pv⟩ := (localIff ..).mp (Classical.choose_spec (witness i (.node a k)))
    unfold o
    rw [step _ _ _ _ hu,step _ _ _ _ hv]
    exact congrArg (b i a) (funext fun p =>
      (ih p _ (pu p)).trans (ih p _ (pv p)).symm)
  have spec (i) (t : Tree S i) (z) : Reports L project t z ↔ o i t = z := by
    constructor
    · rintro ⟨r,h,rfl⟩; exact (fixed i t r h).symm
    · intro hz; exact ⟨_,Classical.choose_spec (witness i t),hz⟩
  have h : Local o b := by
    intro i a k
    obtain ⟨u,hu,pu⟩ := (localIff ..).mp (Classical.choose_spec (witness i (.node a k)))
    exact (step _ _ _ _ hu).trans (congrArg (b i a) (funext fun p => fixed _ _ _ (pu p)))
  intro i t z
  rw [(generated L project o spec b).mp h,computedIff,eq_comm]

/-- A compiled client can be linked using just the supplied interface. -/
def link (b : Alg S B) (v : B i) : ∀ {j}, Context S i j → B j
  | _, .hole => v
  | _, .plug a k => b _ a (fun p => link b v (k p))

theorem linking {o : View S B} {b : Alg S B} (h : Local o b)
    (t : Tree S i) (c : Context S i j) :
    o j (fill t c) = link b (o i t) c := by
  rw [(exactFold ..).mp h]
  induction c with
  | hole => rfl
  | plug a k ih => simp only [fill,fold,link,ih]

theorem modular {o : View S B} {b : Alg S B} (h : Local o b) (x y : Tree S i) :
    o i x = o i y ↔ ∀ j (c : Context S i j), o j (fill x c) = o j (fill y c) := by
  constructor
  · intro e j c; rw [linking h,linking h,e]
  · exact fun w => w i .hole


/-- Sharp criterion for reuse by key equality, for arbitrary client contexts. -/
def Enough (key : View S K) (o : View S B) :=
  ∀ i (x y : Tree S i), key i x = key i y → o i x = o i y

theorem cache_iff {o : View S B} {b : Alg S B} (h : Local o b) (key : View S K) :
    Enough key o ↔ ∀ i (x y : Tree S i), key i x = key i y →
      ∀ j (c : Context S i j), link b (o i x) c = o j (fill y c) := by
  constructor
  · intro safe i x y same j c
    rw [← linking h]
    exact (modular h x y).mp (safe i x y same) j c
  · exact fun w i x y e => w i x y e i .hole

/-- Proof-only provenance. Old syntax is absent from runtime fields. -/
structure Saved (key : View S K) (o : View S B) (i : I) where
  stamp : K i
  value : B i
  valid : ∃ t, key i t = stamp ∧ o i t = value

variable {key : View S K} {o : View S B} {b : Alg S B}

def build (h : Local o b) (key : View S K) (t : Tree S i) : Saved key o i :=
  ⟨key i t,fold b i t,t,rfl,congrFun (congrFun ((exactFold ..).mp h) i) t⟩

def refresh [DecidableEq (K i)] (h : Local o b) (s : Saved key o i)
    (t : Tree S i) : Saved key o i :=
  if s.stamp = key i t then s else build h key t

theorem incremental [DecidableEq (K i)] (h : Local o b) (safe : Enough key o)
    (s : Saved key o i) (t : Tree S i) (c : Context S i j) :
    link b (refresh h s t).value c = o j (fill t c) := by
  unfold refresh
  split
  · rename_i e
    obtain ⟨u,k,v⟩ := s.valid
    rw [← v]
    exact (cache_iff h key).mp safe i u t (k.trans e) j c
  · rw [linking h t c]
    change link b (fold b i t) c = _
    rw [← (exactFold ..).mp h]

end CoGeneration.ObservedFold

namespace CoGeneration.ObservedFold
open Observation
variable {I : Type} {S : Sig I} {X : I → Type}

/-- Give the permitted child annotations for each requested parent.
Position lists need only cover the arity; no equality on annotations,
determinism or totality of the relation is needed. -/
structure Rules (S : Sig I) (X : I → Type) where
  positions : ∀ i (a : S.Rule i), List (S.Pos i a)
  cover : ∀ i a (p : S.Pos i a), p ∈ positions i a
  choices : ∀ i (a : S.Rule i), X i → List (∀ p, X (S.next i a p))

namespace Rules
variable (r : Rules S X)
def law : Law S X := fun i a x u => u ∈ r.choices i a x
def decideNode : Alg S (fun i => X i → Bool) :=
  fun i a k x => (r.choices i a x).any fun u => (r.positions i a).all fun p => k p (u p)

def accept : View S (fun i => X i → Bool) := fold r.decideNode

/-- A noncomputable observer used only to specify the generated checker. -/
noncomputable def oracle : View S (fun i => X i → Bool) :=
  fun _ t x => @decide (holds r.law t x) (Classical.propDecidable _)

theorem verified : Local r.oracle r.decideNode := by
  intro i a k
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [oracle,decide_eq_true_eq,localIff,decideNode,List.any_eq_true,
    List.all_eq_true,law,r.cover,true_implies]

theorem accepts {i} (t : Tree S i) (x : X i) :
    r.accept i t x = true ↔ Nonempty (Check r.law i t x) := by
  unfold accept
  rw [← (exactFold ..).mp r.verified]
  simp only [oracle,decide_eq_true_eq]
  rfl

theorem denial {i} (t : Tree S i) (x : X i) :
    r.accept i t x = false ↔ ¬ Nonempty (Check r.law i t x) := by
  rw [← r.accepts, Bool.not_eq_true]

/-- Incremental linking is sound even for nondeterministic rules with
failed queries. The oracle and provenance occur only in erased proofs. -/
theorem reuse {K : I → Type} {key : View S K} {i j} [DecidableEq (K i)]
    (safe : Enough key r.oracle) (old : Saved key r.oracle i)
    (t : Tree S i) (c : Context S i j) (x : X j) :
    link r.decideNode (refresh r.verified old t).value c x = true ↔
      Nonempty (Check r.law j (fill t c) x) := by
  rw [incremental r.verified safe]
  simp only [oracle,decide_eq_true_eq]
  rfl
end Rules
end CoGeneration.ObservedFold
