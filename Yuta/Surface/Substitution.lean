import Yuta.Surface.Link

/-! UK-H64, for the actual open contexts used by the elaborator.
The substitution concerns translated entries. Public spelling and selection
are checked separately, before any use of an earlier judgment. -/
namespace OneContext
open UK2 UK3 Param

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
  simpa only [runRun,Function.comp_apply] using Param.substitution ok (m i b found) f

end OneContext

namespace Surface
theorem Kernel.link_context {d p out : Kernel} {fills rename act}
    (made : d.link p fills rename act = some out) :
    ∃ u : OneContext.Union p.fams d.fams, ∃ l : OneContext.Linked u.fams p.module.items,
      OneContext.union d.log p.log = some u ∧
      out.fams = u.fams ∧ out.module.items = l.out.items := by
  unfold link at made
  obtain ⟨u,hu,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨l,_,made⟩ := Option.bind_eq_some_iff.mp made
  refine ⟨u,l,hu,?_⟩
  cases made
  apply List.foldlRecOn (motive := fun k : Kernel =>
    k.fams = u.fams ∧ k.module.items = l.out.items)
  · exact ⟨rfl,rfl⟩
  · rintro k h ⟨key,i⟩ _
    dsimp only
    constructor
    · split <;> exact h.1
    · by_cases b : k.level.contains (rename key) = true
      · rw [ite_eq_left b]; exact h.2
      · rw [ite_eq_right b]; exact h.2

private theorem afterOk {α β} {x : Err α} {k : α → Err β} {b}
    (h : (x >>= k) = .ok b) : ∃ a, k a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a,h⟩

/-- Extract the actual substitution after specialization and name resolution. -/
theorem linkAll_kernel {w i : World} {l : Linking} (made : linkAll w i = .ok l) :
    ∃ d : Kernel, d.link w.env.kernel l.fills l.names.name l.names.act = some l.out.env.kernel := by
  unfold linkAll at made
  split at made
  · obtain ⟨_,h⟩ := afterOk made
    dsimp only at h
    split at h
    · rename_i _ linked
      cases h
      exact ⟨_,linked⟩
    · obtain ⟨_,fail⟩ := afterOk h
      cases fail
  · cases made

open UK2 UK3
open OneContext (scope TermOK)

/-- The source may have residual assumptions. Reusing a term with its
old charges is exact only if additional slots permit zero uses. -/
def World.Instantiates (source destination : World) : Prop :=
    let p := source.env.kernel
    let o := destination.env.kernel
    ∃ (r : OneContext.Ren) (σ : Sub),
      _root_.Param.Maps o.fams.sig σ p.module.scope.ctx o.module.scope.ctx ∧
      (∀ t, o.module.scope.at_ (UK3.run r.sub t) = UK3.run σ (p.module.scope.at_ t)) ∧
      ∀ t A u, TermOK p.fams p.module.scope t A u →
        (TermOK o.fams o.module.scope (UK3.run r.sub t) (UK3.run r.sub A) (r.pull u) ↔
          ∀ i m, r.back i = none → o.module.scope.names[i]? = some m → YutaUsage.Fits m 0)

theorem World.substitute_context {base source : World} {l : Linking}
    (made : linkAll source base = .ok l) : source.Instantiates l.out := by
  obtain ⟨d,hit⟩ := linkAll_kernel made
  obtain ⟨u,j,_,families,items⟩ := Kernel.link_context hit
  obtain ⟨σ,m,act⟩ := j.openMap
  dsimp only [Instantiates]
  rw [source.env.kernel.module.eq,l.out.env.kernel.module.eq,items,families,← j.out.eq]
  refine ⟨j.ren,σ,m,act,?_⟩
  intro t A v client
  exact j.ext.term_iff u.log.tabled.table.2.ready
    (client.grow u.left source.env.kernel.log.tabled.table.1.known u.log.tabled.table.1.tidy)

end Surface
