import Candidate.Rules

namespace Yuta.Pilot.Conversion
open Expr

-- P6/P7. Observe a head step or descend into the result of a Pi.
-- This is deliberately not a license to convert arbitrary program terms.
inductive Step : Expr → Expr → Prop where
  | head : Head f f' → Step f f'
  | result : Step t t' → Step (.pi k b a t) (.pi k b a t')

inductive Path : Expr → Expr → Prop where
  | refl : Path a a
  | step : Step a b → Path b c → Path a c

section
variable {g : Ctx} {e t x y z : Expr} {d : Bag} {c : Cap}

theorem atHead (s : Head x y) (q : Has g x t d) : Has g y t d := by
  induction q generalizing y with
  | perm _ p ih => exact (ih s).perm p
  | app f v safe sup ih _ =>
    cases s with
    | beta => exact preserve (.app f v safe sup)
    | left h => exact .app (ih h) v safe sup
  | sort | nat | var | pi | lam | sigma | pair | unpack => cases s

theorem step (s : Step x y) (q : Has g x t d) :
    Has g y t d ∧ (Fact g c x ↔ Fact g c y) := by
  induction q generalizing y with
  | perm _ p ih =>
    obtain ⟨h,v⟩ := ih s
    exact ⟨h.perm p,v⟩
  | pi a ok ret _ ih =>
    cases s with
    | head h => cases h
    | result r =>
      obtain ⟨new,iff⟩ := ih r
      refine ⟨.pi a ok new,?_,?_⟩
      · intro f
        cases f with
        | fn => exact .fn
        | result v => exact .result (iff.mp v)
      · intro f
        cases f with
        | fn => exact .fn
        | result v => exact .result (iff.mpr v)
  | app f v safe sup _ _ =>
    cases s with
    | head h =>
      have q := Has.app f v safe sup
      exact ⟨atHead h q,Fact.head h q⟩
  | sort | nat | var | lam | sigma | pair | unpack =>
    cases s with
    | head h => cases h

theorem path (s : Path x y) (q : Has g x t d) :
    Has g y t d ∧ (Fact g c x ↔ Fact g c y) := by
  induction s with
  | refl => exact ⟨q,Iff.rfl⟩
  | step r _ ih =>
    obtain ⟨p,v⟩ := step (c := c) r q
    obtain ⟨p',v'⟩ := ih p
    exact ⟨p',v.trans v'⟩

theorem stepSub (h : Step x y) (σ : Sub) : Step (subst σ x) (subst σ y) := by
  induction h generalizing σ with
  | head r => exact .head (r.sub σ)
  | result _ inner => exact .result (inner (upSub σ))

theorem pathSub (s : Path x y) (σ : Sub) : Path (subst σ x) (subst σ y) := by
  induction s with
  | refl => exact .refl
  | step h _ ih => exact .step (stepSub h σ) ih

theorem common (l : Has g x t d) (r : Has g y t d) (p : Path x z) (q : Path y z) :
    Fact g c x ↔ Fact g c y :=
  (path p l).2.trans (path q r).2.symm

theorem providerStep (s : Step x y) : Provider runtime x ↔ Provider runtime y := by
  induction s with
  | head h =>
    constructor
    · intro p
      cases p with
      | type | prop | fn => cases h
      | expand r w => rw [h.unique r]; exact w
    · intro p
      cases h with
      | beta => exact .expand .beta p
      | left v => exact .expand (.left v) p
  | result _ ih =>
    constructor
    · intro p; cases p with | fn v => exact ih.mp v |> Provider.fn
    · intro p; cases p with | fn v => exact ih.mpr v |> Provider.fn

theorem providerPath (s : Path x y) : Provider runtime x ↔ Provider runtime y := by
  induction s with
  | refl => rfl
  | step h _ ih => exact (providerStep h).trans ih

theorem allowedPath (s : Path x y) (q : Has g x (.sort u) []) :
    Allowed g b x u ↔ Allowed g b y u := by
  have pv := providerPath (runtime := b.requires.value) s
  have val := (path (c := .value) s q).2
  have sh := (path (c := .share) s q).2
  constructor
  · intro h
    exact ⟨h.basic.imp_right (fun w => ⟨w.1,pv.mp w.2⟩),
      fun l => sh.mp (h.copy l),fun l => ⟨(h.repr l).1,val.mp (h.repr l).2⟩⟩
  · intro h
    exact ⟨h.basic.imp_right (fun w => ⟨w.1,pv.mpr w.2⟩),
      fun l => sh.mpr (h.copy l),fun l => ⟨(h.repr l).1,val.mpr (h.repr l).2⟩⟩

end
end Yuta.Pilot.Conversion

namespace Yuta.Pilot.Conversion

theorem Step.unique (p : Step a b) (q : Step a c) : b = c := by
  induction p generalizing c with
  | head h =>
    cases q with
    | head v => exact h.unique v
    | result => cases h
  | result _ ih =>
    cases q with
    | head v => cases v
    | result v => rw [ih v]

theorem Path.append (p : Path a b) (q : Path b c) : Path a c := by
  induction p with
  | refl => exact q
  | step h _ ih => exact .step h (ih q)

-- Two finite prefixes of the same deterministic computation are comparable.
theorem Path.prefix (p : Path a b) (q : Path a c) : Path b c ∨ Path c b := by
  induction p generalizing c with
  | refl => exact .inl q
  | step h rest ih =>
    cases q with
    | refl => exact .inr (.step h rest)
    | step s t =>
      cases h.unique s
      exact ih t

end Yuta.Pilot.Conversion
