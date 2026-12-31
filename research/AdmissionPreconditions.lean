import research.OutcomePreconditions
import Yuta.Kernel.Walk
import Yuta.Kernel.TypingSubstitution
import Yuta.Kernel.Tables

/-! Admission and result observations. See also Yuta.Decision.Requirements.weakest,
Z5Type.State.wpSeq and the earlier Yuta.B6.Policy (8d0525b2).
The negative result is for the public placement operation, before a
successful admission proof has been assumed. -/
namespace Yuta.Foundation.AdmissionWP
open Yuta.Term Yuta.Metatheory Yuta.Admission

variable {D : Fams} {S : Scope} {t a : Expr} {u : Uses}

def hide (a t : Expr) : Expr := .app (.lam .once .index a (.var 0)) t

theorem hide_eq (S : Scope) (a t : Expr) : S.at_ (hide a t) = S.at_ t := by
  simp [Scope.at_,hide,place,Yuta.Metatheory.Sub.put]

theorem unpaid (D : Fams) (S : Scope) (a t : Expr) (u : Uses) :
    ¬ Admit D S true (hide a t) u := by
  intro h
  unfold hide at h
  cases h with
  | useApp no => contradiction
  | useRedex _ _ _ _ _ _ body paid =>
    cases body
    exact (by decide : ¬ YutaUsage.Fits .index 1) (paid rfl)

open Yuta.Foundation.OutcomeWP
def Accept (D : Fams) (S : Scope) (a t : Expr) := ∃ u, TermOK D S t a u

/-- Even the placed type and any declared outer budget are unchanged. -/
theorem gap (h : TermOK D S t a u) :
    S.at_ (hide a t) = S.at_ t ∧
    Yuta.Typing.Types D.sig S.ctx (S.at_ (hide a t)) (S.at_ a) ∧
    Yuta.Typing.Budget S.frame u ∧ ¬ Accept D S a (hide a t) :=
  ⟨hide_eq ..,by rw [hide_eq]; exact h.typed,h.budget,
    fun ⟨v,j⟩ => unpaid D S a t v j.admit⟩

/-- Every inhabited acceptance problem has a counterexample for every
observation factoring through placement, even the identity observation. -/
theorem impossible {V : Type} (see : Expr → V) (h : Accept D S a t) :
    ¬ ∃ P : V → Prop, ∀ x, P (see (S.at_ x)) ↔ Accept D S a x := by
  rintro ⟨P,iff⟩
  have held := (iff t).mpr h
  rw [← hide_eq S a t] at held
  obtain ⟨u,j⟩ := (iff _).mp held
  exact unpaid _ _ _ _ _ j.admit

theorem noResultWP {Y : Type} (run : Expr → Option Y) (h : Accept D S a t) :
    ¬ ∃ Q, ∀ x, pre (fun z => run (S.at_ z)) Q x ↔ Accept D S a x := by
  rintro ⟨Q,ok⟩
  exact impossible id h ⟨pre run Q,ok⟩

theorem concrete (d : Fams) :
    Accept d {} (.univ 1) (.univ 0) ∧
    Red (hide (.univ 1) (.univ 0)) (.univ 0) ∧
    Yuta.Typing.Types d.sig [] (hide (.univ 1) (.univ 0)) (.univ 1) ∧
    ¬ Accept d {} (.univ 1) (hide (.univ 1) (.univ 0)) := by
  refine ⟨⟨Yuta.Metatheory.zero,?_,.useUniv,?_⟩,?_,?_,fun ⟨u,j⟩ => unpaid _ _ _ _ _ j.admit⟩
  · change Yuta.Typing.Types d.sig [] (.univ 0) (.univ 1)
    exact .univ
  · exact Yuta.Typing.Budget.nil
  · simpa [hide,Yuta.Term.subst,mapVars,lift] using Red.beta (k := .once) (b := .index) (a := .univ 1) (t := .var 0) (x := .univ 0)
  · have lam : Yuta.Typing.Types d.sig [] (.lam .once .index (.univ 1) (.var 0))
        (.pi .once .index (.univ 1) (.univ 1)) :=
      .lam .univ (by
        simpa [lift,mapVars] using Yuta.Typing.Derivation.var (d := d.sig)
          (g := [⟨.index,.univ 1⟩]) (i := 0) (b := ⟨.index,.univ 1⟩) rfl)
    simpa [hide,Yuta.Term.subst,mapVars] using
      Yuta.Typing.Derivation.app (x := .univ 0) (e := .univ 1) lam (Join.refl _)
        (.cons (by simp [Yuta.Term.subst,mapVars]; exact .univ) .nil)



/-- In fact even one sound positive answer based on placement alone is
impossible over the unrestricted source domain. -/
theorem noPositive (P : Expr → Prop)
    (sound : ∀ x, P (S.at_ x) → Accept D S a x) (x : Expr) :
    ¬ P (S.at_ x) := by
  intro yes
  obtain ⟨v,h⟩ := sound (hide a x) (by rwa [hide_eq])
  exact unpaid _ _ _ _ _ h.admit

theorem normalizing (ok : Yuta.Typing.Ready D.sig) :
    SN (hide (.univ 1) (.univ 0)) ∧
    Yuta.Typing.Types D.sig [] (hide (.univ 1) (.univ 0)) (.univ 1) ∧
    ¬ Accept D {} (.univ 1) (hide (.univ 1) (.univ 0)) := by
  have h := (concrete D).2.2
  exact ⟨Yuta.Typing.rawSN ok .nil h.1,h⟩

abbrev Report := Expr × Uses

/-- The same projection works on the checking and generating paths. -/
def report {e : Bool} (w : WalkWith.Checked e D S t)
    (P : Uses → Prop) (pay : ∀ s : Sparse, Decidable (P s.den)) : Option Report :=
  (w.resolve true P pay "budget" (fun q => (q.ty,q.cost.den))).toOption

abbrev emit {e : Bool} (w : WalkWith.Checked e D S t) :=
  report w (Yuta.Typing.Budget S.frame) (fun s => budgetR _ s.den)

/-- A budget filters answers without changing the inferred representative. -/
theorem emit_iff {e : Bool} (w : WalkWith.Checked e D S t) (r : Report) :
    emit w = some r ↔
      report w (fun _ => True) (fun _ => .isTrue trivial) = some r ∧ Yuta.Typing.Budget S.frame r.2 := by
  cases w with
  | no => simp [emit,report,WalkWith.Checked.resolve,Except.toOption]
  | yes v =>
    simp only [emit,report,WalkWith.Checked.resolve,Good.issueWith,Yuta.Decision.Total.Via.withWitness]
    split
    · simp [Except.toOption]
    · split <;> simp_all [Except.toOption] <;> grind

def query (A : Expr) (v : Uses) (r : Report) := Join r.1 A ∧ r.2 = v

/-- Expected types in the underlying kernel context. A surface question
uses A = S.at_ a. No source judgment occurs in the postcondition. -/
def AtType (D : Fams) (S : Scope) (x A : Expr) (v : Uses) :=
  Judgment D S x fun ty use => ty A ∧ use true v ∧ Yuta.Typing.Budget S.frame v

theorem report_iff {e : Bool} (w : WalkWith.Checked e D S t)
    (P : Uses → Prop) (pay : ∀ s : Sparse, Decidable (P s.den)) (A : Expr) :
    (∃ r, report w P pay = some r ∧ query A u r) ↔
      Judgment D S t (fun ty use => ty A ∧ use true u ∧ P u) := by
  refine Iff.trans ?_ (w.resolve_iff true P pay "budget" A u)
  unfold report
  rw [w.resolve_map true P pay pay]
  cases w.resolve true P pay "budget" id <;> simp [query,Except.map,Except.toOption]

theorem observe {e : Bool} (w : WalkWith.Checked e D S t) (A : Expr) :
    (∃ r, emit w = some r ∧ query A u r) ↔ AtType D S t A u :=
  report_iff w _ (fun s => budgetR S.frame s.den) A

variable (ok : Yuta.Typing.Ready D.sig) (ctx : Known D S)

def scan (x : Expr) := emit (walk ok ctx x)

theorem emit_eq_scan (x : Expr) :
    emit (WalkWith.walkBoth ok ctx x) = scan ok ctx x := by
  unfold scan emit report
  rw [← WalkWith.forgetWalk]
  exact congrArg Except.toOption ((WalkWith.walkBoth ok ctx x).resolve_forget true
    (Yuta.Typing.Budget S.frame) (fun s => budgetR _ s.den) "budget" (fun A s => (A,s.den)))

theorem scanWP :
    pre (scan ok ctx) (query (S.at_ a) u) t ↔ TermOK D S t a u :=
  observe (walk ok ctx t) (S.at_ a)

theorem oneBit (typed : Yuta.Typing.Types D.sig S.ctx (S.at_ t) (S.at_ a)) :
    (scan ok ctx t).isSome = true ↔ Accept D S a t := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨b,v⟩,hit⟩
    have h := (observe (u := v) (walk ok ctx t) b).mp ⟨_,hit,Join.refl b,rfl⟩
    exact ⟨v,typed,h.2.1,h.2.2⟩
  · rintro ⟨v,h⟩
    obtain ⟨r,e,_⟩ := (scanWP ok ctx).mpr h
    exact ⟨r,e⟩

/-- Minimal information for the family of all underlying type and exact
usage queries. Failed reports are indistinguishable. -/
def Same := Option.Rel (fun r s : Report => query s.1 s.2 r)

theorem separates (r s : Option Report) :
    Same r s ↔ ∀ A v, (∃ p, r = some p ∧ query A v p) ↔
                       (∃ p, s = some p ∧ query A v p) := by
  have law : Equivalence (fun x y : Report => query y.1 y.2 x) :=
    ⟨fun _ => ⟨Join.refl _,rfl⟩,
     fun h => ⟨h.1.symm,h.2.symm⟩, fun h k => ⟨h.1.trans k.1,h.2.trans k.2⟩⟩
  exact (rel_iff _ law r s).trans
    ⟨fun h A v => h (A,v), fun h q => h q.1 q.2⟩

/-- Type and usage queries see the inferred type up to conversion,
the exact usage, and a single failure class. -/
theorem scan_same_iff (x y : Expr) :
    Same (scan ok ctx x) (scan ok ctx y) ↔
      ∀ A v, AtType D S x A v ↔ AtType D S y A v := by
  rw [separates]
  simp only [scan,observe]

/-- Apply the general observation criterion to just these queries. -/
theorem minimal {V : Type} (see : Expr → V) :
    (∀ A v, ∃ answer : V → Prop, ∀ x, answer (see x) ↔ AtType D S x A v) ↔
    ∀ x y, see x = see y → Same (scan ok ctx x) (scan ok ctx y) := by
  simp only [scan_same_iff]
  simpa only [Prod.forall] using
    Yuta.Information.factorFamily see (fun (q : Expr × Uses) x => AtType D S x q.1 q.2)

/-- A single predicate-valued decoder suffices for every type and usage
query. Its existence gives no decision procedure for those predicates. -/
theorem recoverQueries {V : Type} (see : Expr → V) :
    Yuta.Information.Factors (fun x (q : Expr × Uses) => AtType D S x q.1 q.2) see ↔
      ∀ x y, see x = see y → Same (scan ok ctx x) (scan ok ctx y) := by
  let ask := fun (q : Expr × Uses) x => AtType D S x q.1 q.2
  rw [Yuta.Information.profile_iff see (fun x q => ask q x), ← Yuta.Information.answers_iff see ask]
  simpa only [Prod.forall, ask] using minimal ok ctx see

/-- Uniformity includes the identity world. Testing only complete
fillings would not justify the reverse implication. -/
theorem openWP (ctx : Known D S) :
    TermOK D S t a u ↔
      ∀ (T : Scope) (k : Known D T), Follows D S T →
        pre (scan ok k) (query (T.at_ a) u) t := by
  constructor
  · intro h T k e
    exact (scanWP ok k).mpr (e.term ok h)
  · intro all
    exact (scanWP ok ctx).mp (all S ctx (.refl ctx.formed))

/-- A prior verified observation of the type allows one extra bit to
decide existence. Any correct additional signal must distinguish the
two terms, even if the placed source is also provided for free. -/
theorem bitNecessary {V : Type} (extra : Expr → V)
    (test : Expr → V → Prop)
    (correct : ∀ x, Yuta.Typing.Types D.sig S.ctx (S.at_ x) (S.at_ a) →
      (test (S.at_ x) (extra x) ↔ Accept D S a x))
    (h : TermOK D S t a u) : extra t ≠ extra (hide a t) := by
  intro e
  obtain ⟨same,typed,_,no⟩ := gap h
  apply no
  apply (correct _ typed).mp
  rw [same,← e]
  exact (correct _ h.typed).mpr ⟨u,h⟩

namespace Tests
private abbrev families : Fams := {sig := {}}
private theorem table : Table families := Log.nil.tabled.table.2
private def accepted (t : Expr) := (scan table.ready Known.empty t).isSome
#guard accepted (.univ 0)
#guard accepted (.app (.lam .once (.linear) (.univ 1) (.var 0)) (.univ 0))
#guard !accepted (hide (.univ 1) (.univ 0))
#guard !accepted (.var 0)
end Tests

#print axioms impossible
#print axioms noPositive
#print axioms normalizing
#print axioms emit_eq_scan
#print axioms scanWP
#print axioms oneBit
#print axioms minimal
#print axioms openWP
#print axioms bitNecessary
end Yuta.Foundation.AdmissionWP
