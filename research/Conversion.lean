import Candidate.Projection
import research.Gates

namespace Yuta.Pilot.Conversion
open Expr Examples Gates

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

def aliasU := app (lam idx (.sort (.type 1)) (.var 0)) U
theorem aliasOK : Allowed [] dataArg aliasU (.type 1) := by
  have ok : Allowed [] idx (.sort (.type 1)) (.type 2) :=
    ⟨.inl rfl,fun _ => .sort,by intro h; contradiction⟩
  have f : Has [] (lam idx (.sort (.type 1)) (.var 0))
      (.pi .unrestricted idx (.sort (.type 1)) (.sort (.type 1))) [] :=
    Has.lam .sort ok .sort (Has.var .here) (fun _ => rfl)
  have q : Has [] aliasU (.sort (.type 1)) [] :=
    Has.app f .sort (fun _ => rfl) (empty rfl)
  exact (allowedPath (y := U) (.step (.head .beta) .refl) q).mpr dataOK

theorem repairedPi (cap : Cap) :
    Fact [] cap (.pi .unrestricted live n wrapped) ↔ Fact [] cap many := by
  obtain ⟨_,d,h,w⟩ := underPiTyped
  exact (step (c := cap) (y := many) (.result (.head .beta)) h).2

-- An applied family where the first step is below the application head.
def spine := app (app (lam idx U (lam idx U (.var 0))) n) n

theorem spineTy : Has [] spine U [] := by
  have ok {ctx : Ctx} : Allowed ctx idx U (.type 1) :=
    ⟨.inl rfl,fun _ => .sort,by intro h; contradiction⟩
  have inner : Has [(idx,U)] (lam idx U (.var 0)) (.pi .unrestricted idx U U) [] :=
    Has.lam .sort ok .sort (Has.var .here) (fun _ => rfl)
  have outer : Has [] (lam idx U (lam idx U (.var 0)))
      (.pi .unrestricted idx U (.pi .unrestricted idx U U)) [] :=
    Has.lam .sort ok (.pi .sort ok .sort) inner (fun _ => rfl)
  have f : Has [] (app (lam idx U (lam idx U (.var 0))) n) (.pi .unrestricted idx U U) [] :=
    Has.app outer .nat (fun _ => rfl) (empty rfl)
  exact Has.app f .nat (fun _ => rfl) (empty rfl)

theorem spineOK (cap : Cap) : Fact [] cap spine :=
  (common (c := cap) spineTy (Has.nat (g := []))
    (.step (.head (.left .beta)) (.step (.head .beta) .refl)) .refl).mpr .nat

-- The stronger fact can now be required at the actual application boundary.
theorem applyWrapped : Accept [] (app client wrapped) (instantiate out wrapped) := by
  obtain ⟨_,d,h,w⟩ := typedWrapped
  have eq : d = [] := List.Perm.eq_nil w
  subst d
  exact ⟨.nil,[],Has.app clientTy h (fun _ => rfl)
    (fun _ _ => .expand .beta .nat),.refl _⟩

theorem plugWrapped :
    Accept [] (instantiate (lam lin (.var 0) (.var 0)) wrapped) (instantiate out wrapped) :=
  accepted_beta applyWrapped

end

-- P8. Any two derivations of the same expression agree on all parameter
-- binders along the result spine. Only calls may vary there.
inductive Shape : Expr → Expr → Prop where
  | same : Shape a a
  | fn : Shape t u → Shape (.pi k b a t) (.pi l b a u)

section
variable {g : Ctx} {e a a' t u x y : Expr} {b b' : Binder} {d r : Bag} {k l : Usage}

theorem Shape.sub (v : Shape t u) (σ : Sub) : Shape (subst σ t) (subst σ u) := by
  induction v generalizing σ with
  | same => exact .same
  | fn _ ih => exact .fn (ih (upSub σ))

theorem Shape.inv (v : Shape (.pi k b a t) (.pi l b' a' u)) :
    b = b' ∧ a = a' ∧ Shape t u := by
  cases v with
  | same => exact ⟨rfl,rfl,.same⟩
  | fn w => exact ⟨rfl,rfl,w⟩

-- Strip demand permutations once to expose a syntax-directed last rule.
def Last (g : Ctx) (e a : Expr) : Prop :=
  match e with
  | .sort v => a = .sort (next v)
  | .const _ => a = U
  | .var i => lookup g i = some a
  | .pi _ b s t => ∃ v w, Has g s (.sort v) [] ∧ Has ((b,s)::g) t (.sort w) [] ∧
      a = .sort (product v w)
  | .sigma b _ s t => ∃ v w, Has g s (.sort v) [] ∧ Has ((b,s)::g) t (.sort w) [] ∧
      a = .sort (sumSort v w)
  | .pair ann _ _ => a = ann
  | .unpack x y => ∃ b s u t d r, Has g x (.sigma b s u t) d ∧
      Has ((s,t)::(b,u)::g) y (liftTwo a) r
  | .lam b s t => ∃ k z d, Has ((b,s)::g) t z d ∧ a = .pi k b s z
  | .app f x => ∃ k b s t d, Has g f (.pi k b s t) d ∧ a = instantiate t x
  | _ => False

theorem last (q : Has g e a d) : Last g e a := by
  induction q with
  | sort | nat => rfl
  | var v => exact slotLookup v
  | pi l _ r _ _ => exact ⟨_,_,l,r,rfl⟩
  | sigma l _ r _ _ _ => exact ⟨_,_,l,r,rfl⟩
  | pair => rfl
  | unpack f _ h _ _ _ => exact ⟨_,_,_,_,_,_,f,h⟩
  | lam _ _ _ h _ _ _ _ => exact ⟨_,_,_,h,rfl⟩
  | app f _ _ _ _ _ => exact ⟨_,_,_,_,_,f,rfl⟩
  | perm _ _ ih => exact ih

theorem Shape.ren (q : Shape t u) (ρ : Ren) : Shape (rename ρ t) (rename ρ u) := by
  induction q generalizing ρ with
  | same => exact .same
  | fn _ ih => exact .fn (ih (upRen ρ))

theorem agreement (p : Has g e a d) (q : Has g e a' r) : Shape a a' := by
  induction p generalizing a' r with
  | perm _ _ ih => exact ih q
  | sort | nat | pair =>
    have v := last q
    simp only [Last] at v
    rw [v]
    exact .same
  | var l =>
    have v := last q
    simp only [Last,slotLookup l, Option.some.injEq] at v
    rw [v]
    exact .same
  | pi _ _ _ f g =>
    obtain ⟨_,_,v,w,rfl⟩ := last q
    cases f v
    cases g w
    exact .same
  | sigma _ _ _ _ f g =>
    obtain ⟨_,_,v,w,rfl⟩ := last q
    cases f v
    cases g w
    exact .same
  | unpack _ _ _ ix _ ie =>
    obtain ⟨_,_,_,_,_,_,v,w⟩ := last q
    cases ix v
    have z := (ie w).ren (fun i => i - 2)
    rwa [lowerTwo,lowerTwo] at z
  | lam _ _ _ _ _ _ _ ih =>
    obtain ⟨_,_,_,v,rfl⟩ := last q
    exact .fn (ih v)
  | app _ _ _ _ ih _ =>
    obtain ⟨_,_,_,_,_,v,rfl⟩ := last q
    exact (ih v).inv.2.2.sub _

theorem binderUnique (p : Has g e (.pi k b a t) d) (q : Has g e (.pi l b' a' u) r) :
    b = b' := (agreement p q).inv.1
end

variable {g : Ctx} {e a x y : Expr} {d : Bag}

-- Every checked projection has the structural form used by P4.
theorem structural (p : Emit g e x) {R : Links}
    (links : ∀ i j, position g i = some j → R i j) : Project R e x := by
  induction p generalizing R with
  | var v => exact .var (links _ _ v)
  | lam h _ ih =>
    refine .lam h (ih ?_)
    intro i j l
    cases i with
    | zero => simp [position,h] at l; subst j; exact .here
    | succ i =>
      simp [position,h] at l
      obtain ⟨z,w,rfl⟩ := l
      exact .there (links _ _ w)
  | ghost h _ ih =>
    refine .ghost h (ih ?_)
    intro i j l
    cases i with
    | zero => simp [position,h] at l
    | succ i =>
      simp [position,h] at l
      exact .there (links _ _ l)
  | app _ _ _ _ f x => exact .app (f links) (x links)
  | skip _ _ _ _ _ f => exact .skip (f links)

  | both _ _ _ _ l r => exact .both (l links) (r links)
  | first _ _ _ _ _ l => exact .first (l links)
  | second _ _ _ _ _ r => exact .second (r links)
  | neither => exact .neither
  | unpack _ _ _ l r => exact .unpack (l links) (r links)

theorem unique (p : Emit g e x) (q : Emit g e y) : x = y := by
  induction p generalizing y with
  | var h =>
    cases q with
    | var w => rw [h] at w; rw [Option.some.inj w]
  | lam h _ ih =>
    cases q with
    | lam _ w => rw [ih w]
    | ghost w _ => rw [w] at h; contradiction
  | ghost h _ ih =>
    cases q with
    | lam w _ => rw [w] at h; contradiction
    | ghost _ w => exact ih w
  | app f h _ _ l r =>
    cases q with
    | app _ _ v w => rw [l v,r w]
    | skip f' w _ _ _ => rw [binderUnique f f',w] at h; contradiction
  | skip f h _ _ _ ih =>
    cases q with
    | app f' w _ _ => rw [binderUnique f f',w] at h; contradiction
    | skip _ _ _ _ u => exact ih u

  | both h w _ _ l r =>
    cases q <;> simp_all
    all_goals congr 1 <;> first | apply l; assumption | apply r; assumption
  | first h w _ _ _ l =>
    cases q <;> simp_all
    all_goals congr 1; apply l; assumption
  | second h w _ _ _ r =>
    cases q <;> simp_all
    all_goals congr 1; apply r; assumption
  | neither => cases q <;> simp_all
  | unpack p _ _ l r =>
    cases q with
    | unpack f u v =>
      cases agreement p f
      rw [l u,r v]

-- Interface with a primitive consuming a ghost argument. Both source
-- contexts type the same call. Only the ghost slot may disappear.
def sinkTy := pi .unrestricted ghost n n
def inputsFor (b : Binder) : Ctx := [(live,sinkTy),(b,n)]
def send := app (.var 0) (.var 1)
theorem sinkOK : Allowed g live sinkTy (.type 0) :=
  ⟨.inl rfl,fun _ => .fn,fun _ => ⟨by decide,.result .nat⟩⟩
theorem sinkForm : Has g sinkTy U [] :=
  Has.pi .nat ⟨.inl rfl,by intro h; contradiction,by intro h; contradiction⟩ .nat
theorem sourceLive : Accept (inputsFor lin) send n := by
  have f : Has (inputsFor lin) (.var 0) sinkTy [] := Has.var .here
  have v : Has (inputsFor lin) (.var 1) n [1] := Has.var (.there .here)
  exact ⟨.bind (.bind .nil .nat linOK) sinkForm sinkOK,[1],
    Has.app f v (by intro h; contradiction) (empty rfl),.refl _⟩
theorem sourceGhost : Accept (inputsFor ghost) send n := by
  have f : Has (inputsFor ghost) (.var 0) sinkTy [] := Has.var .here
  have v : Has (inputsFor ghost) (.var 1) n [1] := Has.var (.there .here)
  have ok : Allowed [] ghost n (.type 0) :=
    ⟨.inl rfl,by intro h; contradiction,by intro h; contradiction⟩
  exact ⟨.bind (.bind .nil .nat ok) sinkForm sinkOK,[1],
    Has.app f v (by intro h; contradiction) (empty rfl),.refl _⟩

theorem emitGhost : Emit (inputsFor ghost) send (.var 0) := by
  have f : Has (inputsFor ghost) (.var 0) sinkTy [] := Has.var .here
  have v : Has (inputsFor ghost) (.var 1) n [1] := Has.var (.there .here)
  refine .skip f rfl v ?_ (.var rfl)
  intro i hi
  simp at hi
  subst i
  exact ⟨ghost,n,rfl,rfl⟩

theorem demandOne (h : Has (inputsFor lin) (.var 1) a d) : 1 ∈ d := by
  generalize hg : inputsFor lin = ctx at h
  generalize hx : Expr.var 1 = z at h
  induction h <;> cases hx
  case var s =>
    rw [← hg] at s
    cases s with
    | there w => cases w; exact List.mem_singleton_self 1
  case perm p _ ih => exact p.mem_iff.mp (ih hg rfl)

theorem refuseLive : ¬ Emit (inputsFor lin) send y := by
  have f : Has (inputsFor lin) (.var 0) sinkTy [] := Has.var .here
  intro q
  cases q with
  | app f' w _ _ => rw [binderUnique f' f] at w; contradiction
  | skip _ _ v h _ =>
    obtain ⟨b,a,l,w⟩ := h 1 (demandOne v)
    change some (lin,n) = _ at l
    cases l
    contradiction
end Yuta.Pilot.Conversion
