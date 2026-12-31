import research.ProductionAcceptance
import research.AdmissionPreservation

/-! # Linking stays inside the total checker

`weave` checks each part alone and never audits the result. The result is
nevertheless a `Built` environment, so everything proved about acceptance
holds for linked programs too. -/
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Mode Fits D)

theorem fixedOf {g t a} {d : Env} (j : Judges d g t a) (closed : g = []) : fixedAt 0 t = true := by
  subst closed
  have h := Yuta.Metatheory.Delta.bound j (fun _ => .univ 0)
  have e : atDepth (fun _ => Expr.univ 0) = restrictVars 0 := by
    funext k i; simp [atDepth,restrictVars,lift,mapVars]
  rw [fixedAt,← e]
  exact beq_iff_eq.mpr h

private theorem usable (m : Mode) (x : D) (many : m.weight.get 0 = .many)
    (dead : m.weight.get 1 = 0 → x.get 1 = 0) : Fits m x := by
  intro c
  cases m with
  | index | copied => exact absurd many (by decide)
  | pass k => cases k with
    | linear | erased => exact absurd many (by decide)
    | reuse => match c with
      | 0 | 1 => exact ⟨Nat.zero_le _,by generalize x.get _ = y; cases y <;> decide⟩
    | ghostReuse => match c with
      | 0 => exact ⟨Nat.zero_le _,by cases x.get 0 <;> decide⟩
      | 1 => rw [dead rfl]; decide

/-- A linked environment is built, without a second audit. Every definition is
counted here: a law that does not count its uses is outside `Built`. -/
theorem linkedBuilt {s : Weaving} (g : Good (fun _ => false) s) (l : Lawful s) : Built s.env := by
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
      refine (ih fun x m => sub x (List.mem_cons_of_mem _ m)).define fresh (fixedOf ty.choose_spec rfl) src ty j
        ⟨v,sp,?_⟩ (data ▸ l.globals a mem)
      apply CapturesOnlyReusable.iff_zipIdx.mpr
      intro z at_ used
      have found : (resources (prefixEnv s.env.families es) [])[z.2]? = some z.1.binding := by
        simp [resources,prefixEnv,List.mem_zipIdx_iff_getElem?.mp at_]
      have many := (cap _ _ found).resolve_right used
      exact ⟨many,usable _ _ many (dead _ _ found)⟩
  exact go g.trusted fun _ m => m

/-- What a part accepts with its holes unknown, the linked program accepts. -/
theorem linkedRequest {d : Env} {r : Reading} {s s' : Weaving} {q : Request} {t : Expr}
    (counted : r.free = fun _ => false) (g : Good r.free s) (l : Lawful s)
    (base : ({d with globals := []} : Env).audit true = .ok ()) (h : Trusted r.free d d.globals)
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
  have v := linkedBuilt (counted ▸ g') l'
  exact (accepts_iff ..).mpr ⟨v,RequestOK.fill v f ⟨w.closed,keep,pic⟩ yes at_ aa ag
    fun _ b => besidesBudget (safe vs f) b⟩

#print axioms linkedBuilt
#print axioms linkedRequest
end Yuta.Decision.Total
