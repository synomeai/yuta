import Yuta.Surface.Observation
import research.Four.Basic
import research.Instances.Claims

/-! The application to actual module links needs more than the type action:
a resource condition on new entries, the declaration table and closure. -/
namespace Yuta.Four
open Yuta.Term Yuta.Metatheory Surface Yuta.Decision.Total
open Yuta.Admission (Fams Linked Whole TermOK scope)

variable {D : Fams} {is : List Yuta.Admission.Item} {t A : Expr} {u : Uses}

def Free (l : Linked D is) :=
  ∀ i m, l.ren.back i = none → l.out.scope.names[i]? = some m → YutaUsage.Fits m 0

def image (l : Linked D is) (t : Expr) :=
  (scope l.out.items).at_ (run l.ren.sub t)

/-- One and the same substitution works for every input and its type,
independently of any evaluation. -/
theorem linking (l : Linked D is) (whole : Whole l.out.items) :
    ∃ s, Yuta.Typing.Maps D.sig s (scope is).ctx [] ∧
      ∀ t, image l t = run s ((scope is).at_ t) := by
  obtain ⟨s,typed,onVar⟩ := l.values whole
  refine ⟨s,typed,fun t => ?_⟩
  unfold image Yuta.Admission.Scope.at_
  rw [← l.out.eq,Yuta.Admission.runPlace]
  exact Yuta.Admission.placeRen _ t _ _ (funext onVar)

def Output (l : Linked D is) (t A n : Expr) :=
  Normalizes (image l t) n ∧ Paid D.sig [] n (image l A) ∧
  ∃ v, (∃ ready : Yuta.Typing.Ready D.sig, ∃ i, ∀ j ≥ i, Machine.loadAt ready j l.out
        (run l.ren.sub t) = .ok v) ∧
    (∀ j y, computeAt j (image l t) = .ok y → y = n) ∧
    ∀ j b, Machine.viewAt (Machine.families D.sig) j v = .ok b ↔
      Yuta.Observation.payload (Machine.families D.sig) j n = .ok b

/-- The linking and reduction square, with a machine witness. -/
theorem executeWith (table : Yuta.Admission.Tabled D) (l : Linked D is) (whole : Whole l.out.items)
    (client : TermOK D (scope is) t A u)
    {v} (use : TermOK D (scope l.out.items) (run l.ren.sub t) (run l.ren.sub A) v) :
    ∃ n, Output l t A n := by
  obtain ⟨decl,T⟩ := table.table
  obtain ⟨s,typed,eq⟩ := linking l whole
  obtain ⟨n,norm,_⟩ := solutions decl .nil client.typed typed
  rw [← eq] at norm
  obtain ⟨ty,_,paid⟩ := l.out.built.safe T use norm.1
  rw [Yuta.Admission.wholeCtx whole] at ty paid
  obtain ⟨v,w,load,step,last,answer,see⟩ := Machine.runs T l.out whole use
  have same := irreducibleFixed norm.2 (Machine.meets norm.1 step last)
  subst w
  exact ⟨n,norm,⟨ty,paid⟩,v,⟨T.ready,load⟩,answer,see⟩

theorem execute (table : Yuta.Admission.Tabled D) (l : Linked D is) (whole : Whole l.out.items)
    (free : Free l) (client : TermOK D (scope is) t A u) :
    ∃ n, Output l t A n :=
  executeWith table l whole client (l.term table.table.2.ready client free)

/-- End-to-end for the actual linker, including its check of the providers.
Success alone would not justify discarding extra linear resources. -/
theorem deliver (table : Yuta.Admission.Tabled D) {base : Yuta.Admission.Module D}
    {built : Yuta.Admission.Prepared D is} {fills l}
    (closed : Whole base.items) (drop : Yuta.Admission.Instances.Droppable base)
    (full : Yuta.Admission.Instances.Filled is fills)
    (made : Yuta.Admission.linkAll table.table.2 base is built fills = some l)
    (client : TermOK D (scope is) t A u) :
    ∃ n, Output l t A n := by
  obtain ⟨_,use⟩ := Yuta.Admission.Instances.client table.table.2 drop made client
  exact executeWith table l (Yuta.Admission.Instances.whole table.table.2 closed full made) client use

def supplies (l : Linked D is) : Sub := l.out.scope.sub ∘ l.ren.to

theorem byName (l : Linked D is) (t : Expr) :
    image l t = Yuta.Admission.place (supplies l) t := by
  unfold image Yuta.Admission.Scope.at_
  rw [← l.out.eq]
  exact Yuta.Admission.placeRen _ _ _ _ rfl

/-- A client-specific sufficient test. Unread slots, including additional
providers and the order of the output items, need not be compared. -/
theorem reuse (table : Yuta.Admission.Tabled D) (l r : Linked D is)
    (cl : Whole l.out.items) (cr : Whole r.out.items) (fl : Free l) (fr : Free r)
    (client : TermOK D (scope is) t A u)
    (same : ∀ i, Machine.Reads t i → Join (supplies l i) (supplies r i)) :
    ∃ n, Output l t A n ∧ Output r t A n := by
  obtain ⟨x,hx⟩ := execute table l cl fl client
  obtain ⟨y,hy⟩ := execute table r cr fr client
  have j : Join (image l t) (image r t) := by
    rw [byName,byName]
    exact (Machine.joinPlace _ t (supplies l) fun _ _ => .refl _).symm.trans
      (Machine.joinPlace _ t _ same)
  cases equalNormal j hx.1 hy.1
  exact ⟨_,hx,hy⟩

/-- An open normal form can be stored before any provider is chosen. -/
theorem cached (l : Linked D is) (whole : Whole l.out.items) :
    ∃ s, Yuta.Typing.Maps D.sig s (scope is).ctx [] ∧ ∀ t n,
      Normalizes ((scope is).at_ t) n → ∀ y,
        Normalizes (image l t) y ↔ Normalizes (run s n) y := by
  obtain ⟨s,m,e⟩ := linking l whole
  refine ⟨s,m,fun t n p y => ?_⟩
  rw [e]
  have q := p.1.map (run s) (fun h => h.sub fun _ => .same _)
  constructor
  · intro normal
    obtain ⟨z,l,r⟩ := confluence q normal.1
    cases irreducibleFixed normal.2 r
    exact ⟨l,normal.2⟩
  · exact fun h => ⟨q.trans h.1,h.2⟩
/-- A typed open client admits the same computation through a stored
normal form, for every completed link. The substitution is supplied by
the link, and termination follows from typing in the empty context. -/
theorem linkedNormal (table : Yuta.Admission.Tabled D) (l : Linked D is)
    (whole : Whole l.out.items) (client : TermOK D (scope is) t A u)
    {y} (norm : Normalizes ((scope is).at_ t) y) :
    ∃ σ, Yuta.Typing.Maps D.sig σ (scope is).ctx [] ∧
      ∃ h : SN (image l t), ∃ hy : SN (run σ y), nf (image l t) h = nf (run σ y) hy := by
  obtain ⟨σ,m,eq⟩ := linking l whole
  have j := Yuta.Typing.substitution table.table.1.tidy client.typed m
  have h := Yuta.Typing.rawSN table.table.2.ready .nil j
  refine ⟨σ,m,?_⟩
  rw [eq]
  unfold Yuta.Admission.Scope.at_ at norm h ⊢
  rw [Yuta.Admission.runPlace] at h ⊢
  exact ⟨h,Computation.link norm σ h⟩

#print axioms linkedNormal
end Yuta.Four
