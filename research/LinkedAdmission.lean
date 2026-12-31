import research.ProductionAcceptance
import research.AdmissionPreservation

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

/-! # Linking stays inside the total checker

`weave` checks each part alone and never audits the result. The result is
nevertheless a `Built` environment, so everything proved about acceptance
holds for linked programs too. -/
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

/-- A linked environment is built, without a second audit. Every definition is
counted here: a law that does not count its uses is outside `Built`. -/
-- The old Trusted certificate only records silence at runtime grade zero.
-- It cannot establish the exact live use required by a mixed global.
def NoMixedGlobals (s : Weaving) :=
  ∀ a ∈ s.env.globals, a.binding.mode ≠ .mixed

theorem linkedBuilt {s : Weaving} (g : Good (fun _ => false) s) (l : Lawful s) (plain : NoMixedGlobals s) : Built s.env := by
  obtain ⟨fam,data⟩ := auditFamilies g.base
  simp only at fam data
  refine ⟨data,?_⟩
  have go : ∀ {es}, Yuta.Metatheory.Trusted (fun _ => false) s.env es → (∀ a ∈ es, a ∈ s.env.globals) →
      Entries s.env.families es := by
    intro es h
    have shape : ∀ es : List Entry, ({s.env with globals := es} : Env) = prefixEnv s.env.families es :=
      fun es => by simp only [prefixEnv,← data]
    induction h with
    | nil => intro _; exact fam
    | @cons a es _ fresh ty body ih =>
      intro sub
      have mem := sub a (List.mem_cons_self ..)
      obtain ⟨t,src⟩ := g.closed a mem
      obtain ⟨j,use⟩ := body t src
      obtain ⟨v,sp,cap,dead⟩ := use rfl
      rw [shape] at ty j sp cap dead
      have fixed := fixedAt_iff.mpr (Yuta.Metatheory.Delta.bound ty.choose_spec)
      refine (ih fun x m => sub x (List.mem_cons_of_mem _ m)).define fresh fixed src ty j
        ⟨v,sp,?_⟩ (data ▸ l.globals a mem)
      apply CapturesOnlyReusable.iff_zipIdx.mpr
      intro z at_ used
      have found : (resources (prefixEnv s.env.families es) [])[z.2]? = some z.1.binding := by
        simp [resources,prefixEnv,List.mem_zipIdx_iff_getElem?.mp at_]
      have plain := plain z.1 (sub _ (List.mem_cons_of_mem _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp at_))))
      exact (capture_iff (b := z.1.binding.mode) (u := v z.2)).mpr
        ⟨(Yuta.Metatheory.Usage.absorb_iff ..).mp (cap _ _ found),dead _ _ found,
          fun _ mixed => (plain mixed).elim⟩ used
  exact go g.trusted fun _ m => m

/-- What a part accepts with its holes unknown, the linked program accepts. -/
theorem linkedRequest {d : Env} {r : Reading} {s s' : Weaving} {q : Request} {t : Expr}
    (counted : r.free = fun _ => false) (g : Good r.free s) (l : Lawful s)
    (plain : NoMixedGlobals s') (base : ({d with globals := []} : Env).audit true = .ok ()) (h : Trusted r.free d d.globals)
    (all : ∀ a ∈ d.globals, Declared d.data a) (ok : weave r d s = .ok s')
    (yes : RequestOK d q t) (at_ : Yuta.Metatheory.avoids r.hidden t = true) (aa : Yuta.Metatheory.avoids r.hidden q.expected = true)
    (ag : ∀ b ∈ q.ctx, Yuta.Metatheory.avoids r.hidden b.ty = true)
    (safe : ∀ vs, Filled d s'.env r.hidden d.globals (place r.fam s'.images) vs →
      ∀ u, InBudget (d.globals.map Entry.binding) u → InBudget (s'.env.globals.map Entry.binding) (wire vs u)) :
    let θ := place r.fam s'.images
    accepts s'.env ⟨q.ctx.map θ.binder,θ.act q.expected⟩ (θ.act t) = true := by
  obtain ⟨g',w⟩ := weaveSound g base h ok
  obtain ⟨l',pic,keep⟩ := weaveMarks g base h all l ok
  obtain ⟨vs,f,_⟩ := w.filled
  have v := linkedBuilt (counted ▸ g') l' plain
  exact (accepts_iff ..).mpr ⟨v,RequestOK.fill v f ⟨w.closed,keep,pic⟩ yes at_ aa ag
    fun _ b => besidesBudget (safe vs f) b⟩

#print axioms linkedBuilt
#print axioms linkedRequest
end Yuta.Decision.Total
