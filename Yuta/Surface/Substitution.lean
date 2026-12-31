import Yuta.Surface.Link

/-! UK-H64, for the actual open contexts used by the elaborator.
The substitution concerns translated entries. Public spelling and selection
are checked separately, before any use of an earlier judgment. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Yuta.Typing

/-- Unlike Linked.values, the destination need not be closed. -/
theorem Linked.openMap {D : Fams} {xs} (l : Linked D xs) :
    ∃ σ : Sub, Maps D.sig σ (scope xs).ctx l.out.scope.ctx ∧
      ∀ t, l.out.scope.at_ (run l.ren.sub t) = run σ ((scope xs).at_ t) := by
  obtain ⟨_,⟨move⟩,w⟩ := l.ext
  rename_i σ g
  exact ⟨σ,by rw [w.ctx]; exact move.typed,fun a => (w.at_ a).trans (atMap ..)⟩

/-- A further filling can be supplied later, with dependent types
interpreted in the intermediate context. -/
theorem Linked.composeMap {D : Fams} {xs} (l : Linked D xs)
    (ok : Tidy D.sig) {r : Sub} {g} (f : Maps D.sig r l.out.scope.ctx g) :
    ∃ σ : Sub, Maps D.sig σ (scope xs).ctx g ∧
      ∀ t, run r (l.out.scope.at_ (run l.ren.sub t)) = run σ ((scope xs).at_ t) := by
  obtain ⟨σ,m,place⟩ := l.openMap
  refine ⟨run r ∘ σ,?_,fun t => by rw [place,runRun]⟩
  intro i b found
  simpa only [runRun,Function.comp_apply] using Yuta.Typing.substitution ok (m i b found) f

end Yuta.Admission

namespace Surface
open Yuta.Term Yuta.Metatheory
open Yuta.Admission (scope TermOK)

/-- The source may have residual assumptions. Reusing a term with its
old charges is exact only if additional slots permit zero uses. -/
def World.Instantiates (source destination : World) : Prop :=
    let p := source.env.kernel
    let o := destination.env.kernel
    ∃ (r : Yuta.Admission.Ren) (σ : Sub),
      _root_.Yuta.Typing.Maps o.fams.sig σ p.module.scope.ctx o.module.scope.ctx ∧
      (∀ t, o.module.scope.at_ (Yuta.Metatheory.run r.sub t) = Yuta.Metatheory.run σ (p.module.scope.at_ t)) ∧
      ∀ t A u, TermOK p.fams p.module.scope t A u →
        (TermOK o.fams o.module.scope (Yuta.Metatheory.run r.sub t) (Yuta.Metatheory.run r.sub A) (r.pull u) ↔
          ∀ i m, r.back i = none → o.module.scope.names[i]? = some m → YutaUsage.Fits m 0)

/-- Grouping or recording the names of a substitution does not change
the resulting family table, translated entries or their budgets. -/
theorem World.substitute_context {base source : World} {l : Linking}
    (made : base.substitute source = .ok l) :
    source.Instantiates l.out := by
  have kernel : ∃ d : Kernel, d.link source.env.kernel l.fills l.names.name l.names.act =
      some l.out.env.kernel := by
    unfold substitute at made
    dsimp only at made
    generalize h : linkAll source _ = result at made
    cases result with
    | error => cases made
    | ok x =>
      simp only [bind, Except.bind] at made
      split at made
      · cases made
      · cases made; obtain ⟨d,hd⟩ := linkAll_kernel h; exact ⟨d,hd⟩
  obtain ⟨d,hit⟩ := kernel
  obtain ⟨u,j,_,families,items⟩ := Kernel.link_context hit
  obtain ⟨σ,m,act⟩ := j.openMap
  dsimp only [Instantiates]
  rw [source.env.kernel.module.eq,l.out.env.kernel.module.eq,items,families,← j.out.eq]
  refine ⟨j.ren,σ,m,act,?_⟩
  intro t A v client
  exact j.ext.term_iff u.log.tabled.table.2.ready
    (client.grow u.left)

theorem World.substitute_destinations {base source : World} {l : Linking}
    {applyCtx} (made : base.substitute source applyCtx = .ok l) :
    l.fills = source.destinations l.names := by
  unfold substitute at made
  dsimp only at made
  generalize h : applyCtx source _ = result at made
  cases result with
  | error => cases made
  | ok x =>
    simp only [bind, Except.bind] at made
    split at made
    · cases made
    · rename_i good
      cases made
      simpa using good

/-- A proof-only history, newest substitution first. Each action is the
one the kernel accepted at that point, even for an open intermediate result. -/
inductive World.Derived : World →
    List (DerivationStep World) → Prop where
  | empty : Derived {} []
  | generic {scope} {src : World} {past} :
      Derived {} past → src.genericKey?.isSome →
      Derived {} (.generic scope src :: past)
  | step {base src : World} {l : Linking} {past target ms} :
      Derived base past → base.substitute src = .ok l → src.Instantiates l.out →
      Derived l.out (.subst target ms src l.names :: past)

theorem World.compose_derived {base past xs out} (prior : World.Derived base past)
    (ok : base.compose past xs = .ok out) :
    ∃ w, w.core = out.core ∧ World.Derived w out.history.reverse := by
  induction xs generalizing base past with
  | nil =>
    simp only [compose, Except.ok.injEq] at ok
    subst out
    exact ⟨base,rfl,by simpa using prior⟩
  | cons x xs ih =>
    obtain ⟨target,ms,src⟩ := x
    rw [compose] at ok
    cases h : base.substitute src with
    | error => rw [h] at ok; cases ok
    | ok l =>
      rw [h] at ok
      exact ih (.step prior h (World.substitute_context h)) ok

theorem link_derived {xs out} (ok : link xs = .ok out) :
    ∃ w, w.core = out.core ∧ World.Derived w out.history.reverse := by
  simp only [link] at ok
  split at ok
  · cases ok
  · exact World.compose_derived .empty ok

/-- Generic premises precede the first substitution and leave its input
unchanged. Their correspondence with current source is checked by Reread. -/
theorem World.Derived.prefix {w steps init} (h : World.Derived w steps)
    (start : World.Derived {} init) : World.Derived w (steps ++ init) := by
  induction h with
  | empty => exact start
  | generic _ key ih => exact .generic ih key
  | step _ made typed ih => exact .step ih made typed

theorem link_history {xs out} (ok : link xs = .ok out) (ts : List Trial)
    (keys : ∀ t ∈ ts, t.2.genericKey?.isSome) :
    ∃ w, w.core = (out.withGenerics ts).core ∧
      World.Derived w (out.withGenerics ts).history.reverse := by
  obtain ⟨w,eq,h⟩ := link_derived ok
  refine ⟨w,eq,?_⟩
  simp only [World.withGenerics,List.reverse_append]
  apply h.prefix
  induction ts with
  | nil => exact .empty
  | cons t ts ih =>
    rw [List.map_cons,List.reverse_cons]
    exact (ih (fun x hx => keys x (List.mem_cons_of_mem _ hx))).prefix
      (.generic .empty (keys t (List.mem_cons_self ..)))

/-- Composition records every input exactly once per occurrence, in order. -/
theorem World.compose_inputs {base : World} {past xs out}
    (ok : base.compose past xs = .ok out) :
    out.substitutions.map Prod.fst =
      (past.reverse.filterMap DerivationStep.substitution?).map Prod.fst ++ xs := by
  induction xs generalizing base past with
  | nil =>
    simp only [compose, Except.ok.injEq] at ok
    subst out
    simp [substitutions]
  | cons x xs ih =>
    obtain ⟨target,ms,src⟩ := x
    rw [compose] at ok
    cases h : base.substitute src with
    | error => rw [h] at ok; cases ok
    | ok l =>
      rw [h] at ok
      rw [ih ok]
      simp [List.filterMap_append, DerivationStep.substitution?]

theorem link_inputs {xs out} (ok : link xs = .ok out) (ts : List Trial) :
    (out.withGenerics ts).substitutions.map Prod.fst =
      xs.filter fun (target,ms,_) => contributes (xs.filterMap Prod.fst) target ms := by
  rw [World.withGenerics_substitutions]
  simp only [link] at ok
  split at ok
  · cases ok
  · exact World.compose_inputs ok

end Surface
