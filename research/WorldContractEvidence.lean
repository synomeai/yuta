import research.WorldContract
namespace Z5
variable {S I C O : Type}

-- A family of evidence types can include checked derivations and metadata.
structure Entry (E : S → I → Type) where
  spec : S
  impl : I
  proof : E spec impl

namespace Entry
variable {E : S → I → Type}
abbrev Bundle (E : S → I → Type) := Σ s, Σ i, E s i
def pack (e : Entry E) : Bundle E := ⟨e.spec,e.impl,e.proof⟩
def unpack (b : Bundle E) : Entry E := ⟨b.1,b.2.1,b.2.2⟩
theorem round (e : Entry E) : unpack (pack e) = e := rfl
theorem back (b : Bundle E) : pack (unpack b) = b := rfl

-- Two presentations, keeping both endpoint catalogues fixed.
def ends (e : Entry E) := (e.spec,e.impl)
theorem fiber (E : S → I → Type) (s : S) (i : I) :
    Nonempty (E s i) ↔ ∃ e : Entry E, e.ends = (s,i) := by
  constructor
  · rintro ⟨p⟩; exact ⟨⟨s,i,p⟩,rfl⟩
  · rintro ⟨⟨a,b,p⟩,h⟩
    change (a,b) = (s,i) at h
    cases h; exact ⟨p⟩

theorem unique (E : S → I → Type) :
    Function.Injective (@ends S I E) ↔ ∀ s i, Subsingleton (E s i) := by
  constructor
  · intro h s i
    constructor
    intro p q
    have eq := h (a₁ := ⟨s,i,p⟩) (a₂ := ⟨s,i,q⟩) rfl
    cases eq; rfl
  · rintro h ⟨s,i,p⟩ ⟨t,j,q⟩ e
    change (s,i) = (t,j) at e
    cases e
    rw [(h s i).elim p q]
end Entry

-- Exactly which questions can be answered after projection?
theorem sufficient (keep : S → I) (ask : S → O) :
    (∃ answer : {i // ∃ s, keep s = i} → O, ∀ s, answer ⟨keep s,s,rfl⟩ = ask s) ↔
      ∀ s t, keep s = keep t → ask s = ask t := by
  constructor
  · rintro ⟨a,h⟩ s t e
    rw [← h s,← h t]
    exact congrArg a (Subtype.ext e)
  · intro h
    exact ⟨fun i => ask i.property.choose,fun s => h _ _ (Exists.choose_spec (show ∃ t, keep t = keep s from ⟨s,rfl⟩))⟩

-- Sound and complete checking recovers truth, not a particular certificate.
structure Checker (R : S → I → Prop) (C : Type) where
  check : S → I → C → Bool
  sound : ∀ s i c, check s i c = true → R s i
  complete : ∀ s i, R s i → ∃ c, check s i c = true

def Cert {R : S → I → Prop} (k : Checker R C) (s : S) (i : I) :=
  {c // k.check s i c = true}

theorem recover {R : S → I → Prop} (k : Checker R C) (s : S) (i : I) :
    R s i ↔ Nonempty (Cert k s i) := by
  constructor
  · intro h; obtain ⟨c,hc⟩ := k.complete s i h; exact ⟨⟨c,hc⟩⟩
  · rintro ⟨⟨c,hc⟩⟩; exact k.sound s i c hc

-- With propositional validity, evidence is a field of a subtype.
abbrev Checked (R : S → I → Prop) (s : S) := {i // R s i}
theorem forget {R : S → I → Prop} {s : S} :
    Function.Injective (fun v : Checked R s => v.val) := fun _ _ => Subtype.ext

theorem generate (R : S → I → Prop) :
    (∀ s, ∃ i, R s i) ↔ Nonempty (∀ s, Checked R s) := by
  constructor
  · intro h; exact ⟨fun s => ⟨(h s).choose,(h s).choose_spec⟩⟩
  · rintro ⟨f⟩ s; exact ⟨(f s).val,(f s).property⟩

-- Independent proof obligations cannot in general be assembled after
-- forgetting which implementation each witness refers to.
theorem mismatch :
    (∀ s : Bool, ∃ i : Bool, s = i) ∧ ¬ ∃ i : Bool, ∀ s : Bool, s = i := by decide

-- A complete table of positive matches cannot record an isolated declaration.
def rows (declared : Pred S) (R : Rel S I) (s : S) (i : I) := declared s ∧ R s i
theorem catalog (R : Rel S I) :
    Function.Injective (fun d => rows d R) ↔ ∀ s, ∃ i, R s i := by
  constructor
  · intro h s
    have e : rows (fun a => ∃ i, R a i) R = rows (fun _ => True) R := by
      funext a i
      exact propext ⟨fun x => ⟨trivial,x.2⟩,fun x => ⟨⟨i,x.2⟩,x.2⟩⟩
    exact (congrFun (h e) s).mpr trivial
  · intro h a b eq
    funext s
    obtain ⟨i,hi⟩ := h s
    have e := congrFun (congrFun eq s) i
    exact propext ⟨fun ha => (e.mp ⟨ha,hi⟩).1,fun hb => (e.mpr ⟨hb,hi⟩).1⟩

#print axioms generate
#print axioms Entry.unique
end Z5

namespace Z5
variable {S I : Type}
-- Reconstruct the two roles as rows and columns of the same relation.
def extent (R : Rel S I) (s : S) := R s
def theory (R : Rel S I) (i : I) := fun s => R s i

theorem rowFaithful (R : Rel S I) :
    Function.Injective (extent R) ↔ ∀ s t, (∀ i, R s i ↔ R t i) → s = t :=
  ⟨fun h _ _ e => h (funext fun i => propext (e i)),
   fun h _ _ e => h _ _ fun i => Iff.of_eq (congrFun e i)⟩

theorem colFaithful (R : Rel S I) :
    Function.Injective (theory R) ↔ ∀ i j, (∀ s, R s i ↔ R s j) → i = j :=
  rowFaithful (fun i s => R s i)

-- Collapsing either role independently to its marginal loses correlation.
theorem crossed :
    let a := fun x y : Bool => x = y
    let b := fun x y : Bool => x ≠ y
    (∀ x, (∃ y, a x y) ↔ ∃ y, b x y) ∧
    (∀ y, (∃ x, a x y) ↔ ∃ x, b x y) ∧ ¬ (a true true ↔ b true true) := by decide

-- Finite synthesis without choice, returning a checked implementation.
def search (p : Pred I) [DecidablePred p] : List I → Option {i // p i}
  | [] => none
  | i::is => if h : p i then some ⟨i,h⟩ else search p is

theorem coverage (p : Pred I) [DecidablePred p] (xs : List I) :
    search p xs = none ↔ ∀ i ∈ xs, ¬ p i := by
  induction xs with
  | nil => simp [search]
  | cons a xs ih =>
    by_cases h : p a <;> simp [search,h,ih]
#print axioms coverage
end Z5
