import Yuta.Ownership_ResourceOrigin_CompositionBalance
import Yuta.Kernel_ResourceOrigin_GrantObservation

/-! Spatial generators of contracts. No grade bound in the source model.
The two flows record logical and live stocks. A third coordinate counts
independent index-copy certificates, not copies of a physical address.
Setting it to zero recovers the purely quantitative experiment. -/
namespace Yuta.ContractBasis
open Yuta.ResourceBalance

structure Stock where
  l : Flow
  r : Flow
  cert : Nat
  deriving DecidableEq

def empty : Stock := ⟨⟨0,0⟩,⟨0,0⟩,0⟩
def par (a b : Stock) : Stock :=
  ⟨a.l.parallel b.l,a.r.parallel b.r,a.cert+b.cert⟩

/-- The live stock is supported by the logical one at each boundary.
For primitive accounts this is equivalent to extendibility of live histories. -/
def Legal (a : Stock) : Prop :=
  a.l.give ≤ a.l.need ∧ a.r.give ≤ a.r.need ∧
  a.r.need ≤ a.l.need ∧ a.r.give ≤ a.l.give

instance (a : Stock) : Decidable (Legal a) := by unfold Legal; infer_instance

theorem closed {a b : Stock} (h : Legal a) (k : Legal b) : Legal (par a b) := by
  simp only [Legal,par,Flow.parallel] at *; omega

/-- Keep the unit as well as the indecomposable nonzero elements. -/
def Basic (s : Stock) := Legal s ∧
  ∀ a b, Legal a → Legal b → par a b = s → a = empty ∨ b = empty

def size (s : Stock) := s.l.need + s.cert

theorem trivialStock {s : Stock} (h : Legal s) : size s = 0 ↔ s = empty := by
  rcases s with ⟨⟨_,_⟩,⟨_,_⟩,_⟩
  simp only [Legal,size,empty,Stock.mk.injEq,Flow.mk.injEq] at *; omega

private def head (n : Nat) := min 1 n
private def cut (f : Nat → Nat) (s : Stock) : Stock :=
  ⟨⟨f s.l.need,f s.l.give⟩,⟨f s.r.need,f s.r.give⟩,0⟩

theorem peel {s : Stock} (h : Legal s) (p : 0 < size s) :
    ∃ a b, Legal a ∧ Legal b ∧ size a = 1 ∧ par a b = s := by
  rcases s with ⟨l,r,c⟩
  cases c with
  | succ n => exact ⟨⟨⟨0,0⟩,⟨0,0⟩,1⟩,⟨l,r,n⟩,by decide,h,rfl,by
      cases l; cases r; simp [par,Flow.parallel,Nat.add_comm]⟩
  | zero =>
    refine ⟨cut head ⟨l,r,0⟩,cut (· - 1) ⟨l,r,0⟩,?_⟩
    cases l; cases r
    simp only [Legal,cut,head,size,par,Flow.parallel,Stock.mk.injEq,Flow.mk.injEq] at *
    repeat first | constructor | omega

theorem basic (s : Stock) : Basic s ↔ Legal s ∧ size s ≤ 1 := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    apply Classical.byContradiction; intro bad
    obtain ⟨a,b,x,y,t,e⟩ := peel h (by omega)
    have q : size s = size a + size b := by rw [← e]; simp only [size,par,Flow.parallel]; omega
    rcases k a b x y e with z|z
    · have := (trivialStock x).mpr z; omega
    · have := (trivialStock y).mpr z; omega
  · rintro ⟨h,k⟩
    refine ⟨h,fun a b x y e => ?_⟩
    rw [← trivialStock x,← trivialStock y]
    rw [← e] at k
    simp only [size,par,Flow.parallel] at *; omega

/-- Existence of decompositions does not assume unique factorization. -/
theorem generate (P : Stock → Prop)
    (atom : ∀ a, Basic a → P a) (add : ∀ a b, P a → P b → P (par a b))
    (s : Stock) (h : Legal s) : P s := by
  by_cases z : size s ≤ 1
  · exact atom s ((basic s).mpr ⟨h,z⟩)
  obtain ⟨a,b,x,y,t,e⟩ := peel h (by omega)
  have smaller : size b < size s := by
    rw [← e]; simp only [size,par,Flow.parallel] at *; omega
  rw [← e]
  exact add _ _ (atom _ ((basic a).mpr ⟨x,by omega⟩)) (generate P atom add b y)
termination_by size s

private def bits : List Nat := [0,1]
private def flows := bits.flatMap fun i => bits.map fun j => Flow.mk i j
private theorem listed (a : Flow) : a ∈ flows ↔ a.need ≤ 1 ∧ a.give ≤ 1 := by
  cases a; simp [flows,bits]; omega

def basis : List Stock :=
  (flows.flatMap fun l => flows.flatMap fun r => bits.map fun c => Stock.mk l r c).filter
    fun s => decide (Legal s ∧ size s ≤ 1)

theorem enumerated (s : Stock) : s ∈ basis ↔ Basic s := by
  rcases s with ⟨l,r,c⟩
  simp only [basis,List.mem_filter,List.mem_flatMap,List.mem_map,Stock.mk.injEq,
    decide_eq_true_eq,basic]
  constructor
  · exact And.right
  · intro h
    refine ⟨⟨l,(listed _).mpr ?_,r,(listed _).mpr ?_,c,?_,rfl,rfl,rfl⟩,h⟩ <;>
      simp [Legal,size,bits] at * <;> omega

theorem census : basis.Nodup ∧ basis.length = 7 ∧
    (basis.filter (·.cert == 0)).length = 6 := by decide

/-- Even on non-minting flows, closure is not the primitive basis.
A serial chain of disposals needs unbounded initial stock. -/
def drain (n : Nat) : Flow := ⟨n,0⟩

theorem drains (m n : Nat) :
    (drain m).seq (drain n) = drain (m+n) ∧
    (drain m).parallel (drain n) = drain (m+n) ∧
    ((drain m).rel n 0 ↔ n = m) := by
  simp [drain,Flow.parallel,Flow.seq,Flow.rel]; omega

theorem unbounded (P : Flow → Prop) (z : P Flow.empty) (one : P (drain 1))
    (seq : ∀ a b, P a → P b → P (a.seq b)) (n : Nat) : P (drain n) := by
  induction n with
  | zero => exact z
  | succ n ih => rw [← (drains n 1).1]; exact seq _ _ ih one

/-- Live and logical stocks cannot simply be sequenced independently:
the logical loan returns while the live token is spent twice. -/
theorem mismatch :
    let m : Stock := ⟨⟨1,1⟩,⟨1,0⟩,0⟩
    Basic m ∧ ¬ Legal ⟨m.l.seq m.l,m.r.seq m.r,0⟩ := by
  simp only [basic]; decide

open YutaUsage Yuta.Origin Yuta.GrantObservation

def flow (q : Q) : Flow := ⟨(account q).initial,(account q).final⟩
def encode (b : Grant) : Stock := ⟨flow b.logical,flow b.runtime,b.marked.toNat⟩

/-- Compare the independent finite enumeration with the existing syntax. -/
theorem encoded (s : Stock) : s ∈ basis ↔ ∃ b, encode b = s := by
  have e : basis = [Grant.index,.copied,.erased,.linear,.ghostReuse,.mixed,.reuse].map encode :=
    by decide
  rw [e,List.mem_map]
  constructor
  · exact fun ⟨b,_,h⟩ => ⟨b,h⟩
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_,rfl⟩
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem representable (s : Stock) : Basic s ↔ ∃ b, encode b = s :=
  (enumerated s).symm.trans (encoded s)

theorem sound (b : Grant) : Basic (encode b) :=
  (representable _).mpr ⟨b,rfl⟩

theorem faithful : Function.Injective encode := by
  have inj (x y : Q) : flow x = flow y → x = y := by cases x <;> cases y <;> decide
  rintro ⟨l,r,m,_,_⟩ ⟨l',r',m',_,_⟩ h
  simp only [encode,Stock.mk.injEq] at h
  have a := inj _ _ h.1
  have b := inj _ _ h.2.1
  have c : m = m' := by have := h.2.2; cases m <;> cases m' <;> simp_all
  subst_vars; rfl

def paid (a : Flow) (n : Nat) := (uses a.give n).rel a.need a.give

theorem paid_drain (m n : Nat) : paid (drain m) n ↔ n = m := by
  change (uses 0 n).rel m 0 ↔ _
  rw [uses_eq (Nat.zero_le 1),ite_eq_right (by decide)]
  exact (drains n m).2.2.trans eq_comm

theorem support (l r : Q) :
    Legal ⟨flow l,flow r,0⟩ ↔
      ∀ n, paid (flow r) n → ∃ k, paid (flow l) (k+n) := by
  change _ ↔ ∀ n, settles (account r) n → ∃ k, settles (account l) (k+n)
  rw [supported]
  cases l <;> cases r <;> decide

def acceptsTrace (s : Stock) (w : Paths) :=
  paid s.l (w.count false + w.count true) ∧ paid s.r (w.count true)

theorem fitsTrace (b : Grant) (w : Paths) :
    acceptsTrace (encode b) w ↔ Fits b (Yuta.Origin.measure w) :=
  (kernel b w).symm

/-- Every realization of the bill works equally well. No need to
privilege a particular order of erased and visible events. -/
theorem realization {s : Stock} (h : Basic s) (w v : Paths)
    (e : Yuta.Origin.measure w = Yuta.Origin.measure v) :
    acceptsTrace s w ↔ acceptsTrace s v := by
  obtain ⟨b,rfl⟩ := (representable _).mp h
  rw [fitsTrace,fitsTrace,e]

/-- No mention of Fits or lower and upper clipping bounds on the right. -/
theorem budget (g : Yuta.Term.Ctx) (u : Nat → D) :
    Yuta.Typing.Budget g u ↔ ∀ (i : Nat) (b : Yuta.Term.Binder), g[i]? = some b →
      acceptsTrace (encode b.mode) (sample (u i)) := by
  simp only [Yuta.Typing.Budget,fitsTrace,sampled]

/-- Spatial independence across binders is an additional assumption:
the joint contract checks each component separately. -/
theorem reconstructed (g : Yuta.Term.Ctx) (u : Nat → D) :
    Yuta.Typing.Budget g u ↔
      ∃ histories : Nat → Paths, (∀ i, Yuta.Origin.measure (histories i) = u i) ∧
        ∀ (i : Nat) (b : Yuta.Term.Binder), g[i]? = some b →
          acceptsTrace (encode b.mode) (histories i) := by
  constructor
  · intro h
    exact ⟨fun i => sample (u i),fun i => sampled _,(budget g u).mp h⟩
  · rintro ⟨w,e,h⟩ i b hi
    rw [← e i,← fitsTrace]
    exact h i b hi

theorem invisible :
    encode .index ≠ encode .copied ∧
    ∀ w, acceptsTrace (encode .index) w ↔ acceptsTrace (encode .copied) w :=
  ⟨by decide,fun _ => Iff.rfl⟩

theorem distinguish (d : Yuta.Typing.Sig) (b c : Grant) :
    ((∀ w, acceptsTrace (encode b) w ↔ acceptsTrace (encode c) w) ∧
      (Yuta.Admission.Gives d [] b token ↔ Yuta.Admission.Gives d [] c token)) ↔
    encode b = encode c := by
  simp only [fitsTrace,seven,faithful.eq_iff]

def eraseCert (s : Stock) := {s with cert := 0}

theorem quantitative {s t : Stock} (x : Basic s) (y : Basic t) :
    (∀ w, acceptsTrace s w ↔ acceptsTrace t w) ↔ eraseCert s = eraseCert t := by
  obtain ⟨b,rfl⟩ := (representable _).mp x
  obtain ⟨c,rfl⟩ := (representable _).mp y
  simp only [fitsTrace,countOnly]
  have e (b : Grant) : eraseCert (encode b) = encode (Reference.plain b.weight) := by
    simp [eraseCert,encode,Reference.plain,Grant.logical_eq,Grant.runtime_eq]
  rw [e,e,faithful.eq_iff]
  exact ⟨fun h => congrArg Reference.plain h,fun h => by simpa only [Reference.plain_weight] using congrArg Grant.weight h⟩

theorem quantitativeRange (s : Stock) :
    s ∈ basis.filter (·.cert == 0) ↔ ∃ a, Basic a ∧ eraseCert a = s := by
  simp only [List.mem_filter,enumerated,beq_iff_eq,basic]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨s,h,by cases s; simp_all [eraseCert]⟩
  · rintro ⟨a,⟨h,k⟩,rfl⟩
    exact ⟨⟨h,by simp only [size,eraseCert] at *; omega⟩,rfl⟩

/-- Even a *single* stock of size two has different decompositions. -/
theorem ambiguous :
    par (encode .linear) (encode .ghostReuse) = par (encode .erased) (encode .mixed) ∧
    encode .linear ≠ encode .erased ∧ encode .linear ≠ encode .mixed := by decide

theorem noMintClosed (a b : Flow) (x : a.give ≤ a.need) (y : b.give ≤ b.need) :
    (a.seq b).give ≤ (a.seq b).need ∧
    (a.parallel b).give ≤ (a.parallel b).need := by
  simp only [Flow.seq,Flow.parallel]; omega

/-- Another composition-closed discipline. No consuming operation
belongs to it, so composition closure cannot force exact spending. -/
theorem balancedClosed (a b : Flow) (x : a.give = a.need) (y : b.give = b.need) :
    (a.seq b).give = (a.seq b).need ∧
    (a.parallel b).give = (a.parallel b).need := by
  simp only [Flow.seq,Flow.parallel]; omega

/-- Any code answering all exact settlement queries for the serial
closure must distinguish every natural number. -/
theorem lowerBound {α : Type} (code : Flow → α) (test : α → Nat → Prop)
    (ok : ∀ n m, test (code (drain n)) m ↔ (drain n).rel m 0) :
    Function.Injective (fun n => code (drain n)) := by
  intro i j e
  change code (drain i) = code (drain j) at e
  have h := (ok i i).mpr ((drains i i).2.2.mpr rfl)
  rw [e] at h
  exact (drains j i).2.2.mp ((ok j i).mp h)

/-- Exact spending of a composite cannot be represented even by an
arbitrary predicate on clipped counts: 2 and 3 already collide. -/
theorem lost :
    ¬ ∃ P : Q → Prop, ∀ n, P (clip n) ↔ paid (drain 2) n := by
  rintro ⟨P,h⟩
  have x := (h 2).mpr ((paid_drain ..).mpr rfl)
  exact absurd ((paid_drain ..).mp ((h 3).mp x)) (by decide)

#print axioms closed
#print axioms trivialStock
#print axioms peel
#print axioms basic
#print axioms generate
#print axioms enumerated
#print axioms census
#print axioms drains
#print axioms unbounded
#print axioms mismatch
#print axioms sound
#print axioms faithful
#print axioms representable
#print axioms support
#print axioms fitsTrace
#print axioms realization
#print axioms budget
#print axioms reconstructed
#print axioms invisible
#print axioms distinguish
#print axioms quantitative
#print axioms quantitativeRange
#print axioms ambiguous
#print axioms noMintClosed
#print axioms balancedClosed
#print axioms lowerBound
#print axioms lost
end Yuta.ContractBasis
