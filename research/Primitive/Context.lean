import research.Primitive.Basic
import research.Four.Limits

namespace Yuta.Primitive
open Yuta.Term Yuta.Metatheory Yuta.Decision.Total
open Yuta.Typing (Types Formed Declared)

variable {d : Yuta.Typing.Sig} {g h : Ctx}

def Observed (d : Yuta.Typing.Sig) (g h : Ctx) :=
  g.map (Yuta.Four.probe ∘ Binder.mode) = h.map (Yuta.Four.probe ∘ Binder.mode) ∧
  ∀ i a, Profile d g i a ↔ Profile d h i a

theorem probeModes (p : Observed d g h) : g.map Binder.mode = h.map Binder.mode := by
  have inj : Function.Injective Yuta.Four.probe := fun {_ _} e => (Yuta.Four.recoverMode _ _).mp e
  have mapInj : ∀ xs ys : List YutaUsage.Mode,
      xs.map Yuta.Four.probe = ys.map Yuta.Four.probe → xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys; cases ys <;> simp
    | cons x xs ih =>
      rintro (_|⟨y,ys⟩) e
      · cases e
      · simp only [List.map_cons,List.cons.injEq] at e
        rw [inj e.1,ih _ e.2]
  apply mapInj
  simpa only [List.map_map] using p.1

theorem extend {a b : Binder} (inc : Includes g h) (j : Join b.ty a.ty) :
    Includes (a::g) (b::h) := by
  rintro (_|i) c f
  · cases f; exact ⟨_,rfl,j⟩
  · exact inc i c (by simpa using f)

theorem representative (ok : Declared d) (formed : Formed d g) :
    ∃ h, Formed d h ∧ Settled h ∧ Observed d g h := by
  induction formed with
  | nil => exact ⟨[],.nil,by intro i b e; simp at e,rfl,fun _ _ => Iff.rfl⟩
  | @cons g l b f j ih =>
    obtain ⟨h,hf,hn,hp⟩ := ih
    have ab := (profile_iff (d := d) (g := g) (h := h)).mp fun i a => (hp.2 i a).mp
    have ba := (profile_iff (d := d) (g := h) (h := g)).mp fun i a => (hp.2 i a).mpr
    obtain ⟨r,n⟩ := nfSpec (Yuta.Typing.strong ok f j)
    let c : Binder := ⟨b.mode,nf b.ty (Yuta.Typing.strong ok f j)⟩
    have eq : Join b.ty c.ty := r.join
    refine ⟨c::h,.cons hf (l := l) (Yuta.Typing.multiType ok.tidy ((all_iff ok.tidy).mpr ab _ _ j) r),?_,?_,?_⟩
    · rintro (_|i) a e
      · cases e; exact n
      · exact hn i a (by simpa using e)
    · simp only [List.map_cons,hp.1]; rfl
    · intro i a
      exact ⟨(profile_iff (d := d)).mpr (extend (a := b) (b := c) ab eq.symm) i a,
        (profile_iff (d := d)).mpr (extend (a := c) (b := b) ba eq) i a⟩

theorem uniqueRepresentative (ok : Declared d) (formed : Formed d g) :
    ∃ h, Formed d h ∧ Settled h ∧ Observed d g h ∧
      ∀ k, Settled k → Observed d g k → h = k := by
  obtain ⟨h,f,n,p⟩ := representative ok formed
  refine ⟨h,f,n,p,?_⟩
  intro k s q
  exact exactCtx (d := d) n s ((probeModes p).symm.trans (probeModes q))
    fun i a j => (q.2 i a).mp ((p.2 i a).mpr j)

theorem outcome (d : Yuta.Typing.Sig) (g : Ctx) {t n : Expr} (sn : SN t) :
    Normalizes t n ↔ Irreducible n ∧ Types d (.index t :: g) (.var 0) (lift 1 n) := by
  rw [← conversion]
  constructor
  · exact fun h => ⟨h.2,h.1.join⟩
  · rintro ⟨irr,join⟩
    have e := Yuta.Four.equalNormal join (nfSpec sn) (show Normalizes n n from ⟨.refl,irr⟩)
    exact e ▸ nfSpec sn
end Yuta.Primitive
