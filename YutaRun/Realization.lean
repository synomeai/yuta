import YutaRun.Derive

namespace YutaRun.Realization
open YutaCore YutaUsage ModuleBoundary Meaning Binding Readiness

variable {I J K : Interface} {f : Component I J} {u : Component J K}
  {g d w : List Value}

-- All requested instances at a slot refer to ONE value.
abbrev Contract (I : Interface) := Fin I.n → Ty → Prop

def Real (A : Contract I) (g : List Value) :=
  Frame I g ∧ ∀ i t, A i t → Models t (read g i.val)

def Carries (f : Component I J) (A : Contract I) (B : Contract J) :=
  ∀ g, Real A g → ∃ d, Supplies f g d ∧ Real B d

variable {A : Contract I} {B : Contract J} {C : Contract K}

theorem preserves {t : Ty} {x y : Value} (r : Same x y) (m : Models t x) : Models t y := by
  induction t generalizing x y with
  | off => rw [Models] at m; subst x; cases r; rfl
  | data => exact r.live_eq.symm.trans m
  | pair a b l h =>
    rw [Models] at m
    obtain ⟨v,w,rfl,hv,hw⟩ := m
    cases r with
    | refl => exact ⟨_,_,rfl,hv,hw⟩
    | product p q => exact ⟨_,_,rfl,l p hv,h q hw⟩
  | fn a b _ h =>
    rw [Models] at m
    obtain ⟨c,env,rfl,call⟩ := m
    cases r with
    | refl => exact ⟨_,_,rfl,call⟩
    | closure template =>
      refine ⟨_,_,rfl,fun z hz => ?_⟩
      obtain ⟨_,run,ok⟩ := call z hz
      obtain ⟨_,run',r'⟩ := simulate run (push template .refl)
      exact ⟨_,run',h r' ok⟩

-- A live output cannot read an erased input, even when other output
-- columns take responsibility for the remaining linear obligations.
private theorem zero_at (v : Vec Q n) (i : Fin n) (h : total v = 0) : v i = 0 := by
  have le : rank (total (fun j => basis i j * v j)) ≤ rank (total v) := by
    apply sumMono
    intro j
    by_cases e : j = i
    · simp [basis,e,Rig.om]
    · simp [basis,e,Rig.zm]; exact Nat.zero_le _
  rw [select,h] at le
  cases e : v i <;> rw [e] at le <;> first | rfl | contradiction

theorem columnSilent (f : Component I J) (i : Fin J.n)
    (on : (modes J.ctx i).live = true) : Silent I (f.plan i) := by
  intro j off
  have z : (modes I.ctx j).weight.get 1 = 0 := by
    generalize modes I.ctx j = b at *
    cases b with
    | index => rfl
    | pass m => cases m <;> first | rfl | contradiction
  have l := (f.safe (ceiling J) (fun _ k => ⟨bounds _ k,Nat.le_refl _⟩) j 1).2
  rw [z] at l
  have h : (act (Plan.columns f.plan) (ceiling J) j).get 1 = 0 := by
    generalize (act (Plan.columns f.plan) (ceiling J) j).get 1 = v at *
    cases v <;> first | rfl | contradiction
  unfold act at h
  rw [total_get] at h
  have q := zero_at _ i h
  change ((f.plan i).demand j).get 1 * (modes J.ctx i).weight.get 1 = 0 at q
  apply Plan.silent
  generalize ((f.plan i).demand j).get 1 = x at *
  generalize modes J.ctx i = b at *
  cases b with
  | index => contradiction
  | pass m => cases m <;> cases x <;> first | rfl | contradiction

theorem Carries.ready (h : Carries f A B) (env : Real A g) :
    ∃ d, Real B d ∧ ∀ {t T : Term J.n} {p}, Accepted J.ctx t T p → Ready d g p f.plan := by
  obtain ⟨_,s,r⟩ := h g env
  exact ⟨_,r,fun a => supplies_ready s a⟩

theorem identity (A : Contract I) : Carries (ident I) A A := by
  intro g h
  refine ⟨g,?_,h⟩
  intro i on
  have l := (h.1.2 i).trans on
  exact ⟨l,_,rfl,read_ok l⟩

theorem composeFrames (sf : Supplies f g d) (su : Supplies u d w) (hw : Real C w) :
    ∃ out, Supplies (chain f u) g out ∧ Real C out ∧
      ∀ i : Fin K.n, Same (read w i.val) (read out i.val) := by
  have each (i : Fin K.n) (on : (modes K.ctx i).live = true) :
      ∃ c y, emit ((chain f u).plan i) = some c ∧ Runs g c y ∧ Same (read w i.val) y := by
    obtain ⟨_,_,h,r⟩ := su i on
    have ready : Ready d g (u.plan i) f.plan := by
      intro j hj
      apply sf
      cases e : (modes J.ctx j).live
      · rw [columnSilent u i on j e] at hj; contradiction
      · rfl
    obtain ⟨c,hc,step,_⟩ := substitute h ready
    obtain ⟨_,run,same⟩ := step _ r
    exact ⟨c,_,hc,run,same⟩
  have tot : Total (chain f u) g := by
    intro i on
    obtain ⟨c,y,h,r,s⟩ := each i on
    exact ⟨c,y,h,r,s.live_eq.symm.trans ((hw.1.2 i).trans on)⟩
  obtain ⟨out,fo,so⟩ := total_iff.mp tot
  have stable (i : Fin K.n) : Same (read w i.val) (read out i.val) := by
    cases e : (modes K.ctx i).live with
    | false =>
      have off {x : Value} (h : live x = false) : x = .absent := by
        cases x <;> first | rfl | contradiction
      rw [off ((hw.1.2 i).trans e),off ((fo.2 i).trans e)]
      exact .refl
    | true =>
      obtain ⟨_,_,hc,r,s⟩ := each i e
      obtain ⟨_,_,eq,r'⟩ := so i e
      rw [hc] at eq; cases eq
      rw [← unique r r']; exact s
  exact ⟨out,so,⟨fo,fun i t h => preserves (stable i) (hw.2 i t h)⟩,stable⟩

theorem Carries.thenDo (l : Carries f A B) (r : Carries u B C) :
    Carries (chain f u) A C := by
  intro g env
  obtain ⟨d,s,h⟩ := l g env
  obtain ⟨_,t,q⟩ := r d h
  obtain ⟨_,v,p,_⟩ := composeFrames s t q
  exact ⟨_,v,p⟩

-- A certificate may be reused through a weaker public interface.
def Offers (A B : Contract I) :=
  ∀ (i : Fin I.n) t, B i t → ∃ a, A i a ∧ Derive.View a t

theorem Real.restrict {A' : Contract I} (h : Real A g) (sub : Offers A A') : Real A' g := by
  refine ⟨h.1,fun i t r => ?_⟩
  obtain ⟨a,ha,v⟩ := sub i t r
  exact v _ (h.2 i a ha)

theorem link {B' : Contract J} (provider : Carries f A B) (client : Carries u B' C)
    (sub : Offers B B') : Carries (chain f u) A C :=
  provider.thenDo (fun _ h => client _ (h.restrict sub))

def fixed (s : Profile I) : Contract I := fun i t => t = s.ty i.val

theorem fixed_iff (s : Profile I) : Real (fixed s) g ↔ Realizes s g := by
  constructor
  · intro h
    refine ⟨h.1.1,fun i => ?_⟩
    by_cases hi : i < I.n
    · exact h.2 ⟨i,hi⟩ _ rfl
    · rw [s.outside i (by omega),Models]
      simp [Meaning.read,List.getElem?_eq_none (show g.length ≤ i by rw [h.1.1]; omega)]
  · intro h
    refine ⟨⟨h.1,fun i => (h.2 i.val).mode.trans (s.mode i)⟩,?_⟩
    intro i t ht
    change t = s.ty i.val at ht
    exact ht.symm ▸ h.2 i.val

theorem fromCertificate (cert : Derive.Certificate f) :
    Carries f (fixed cert.source) (fixed cert.target) := by
  intro g env
  obtain ⟨_,_,s,h⟩ := realize cert.checked ((fixed_iff _).mp env)
  exact ⟨_,s,(fixed_iff _).mpr h⟩

-- Derive each instance separately, then use determinism to tie them to
-- one frame. Every live slot must have at least one requested instance.
def Covered (A : Contract I) :=
  ∀ i, (modes I.ctx i).live = true → ∃ t, A i t ∧ t.on = true

def Instances (f : Component I J) (A : Contract I) (B : Contract J) :=
  ∀ i t, B i t → ∃ c, emit (f.plan i) = some c ∧
    ∀ g, Real A g → ∃ v, Runs g c v ∧ Models t v

theorem assemble (cover : Covered B) (active : ∀ i t, B i t → (modes J.ctx i).live = true)
    (cert : Instances f A B) : Carries f A B := by
  intro g env
  have total : Total f g := by
    intro i on
    obtain ⟨t,b,l⟩ := cover i on
    obtain ⟨_,e,h⟩ := cert i t b
    obtain ⟨_,r,m⟩ := h g env
    exact ⟨_,_,e,r,m.mode.trans l⟩
  obtain ⟨d,fr,s⟩ := total_iff.mp total
  refine ⟨d,s,fr,?_⟩
  intro i t b
  obtain ⟨_,e,h⟩ := cert i t b
  obtain ⟨_,r,m⟩ := h g env
  obtain ⟨_,_,e',r'⟩ := s i (active i t b)
  rw [e] at e'; cases e'
  rwa [unique r r'] at m

-- Calls use only public evidence about the selected slot.
theorem specialize (env : Real A g) (i : Fin I.n) {t : Ty} (req : A i (.fn .off t)) :
    ∃ v, Runs g (.app (.slot i.val) .absent) v ∧ Models t v := by
  have m := env.2 i _ req
  have op := read_ok (g := g) (i := i.val) m.mode
  rw [Models] at m
  obtain ⟨_,_,eq,h⟩ := m
  rw [eq] at op
  obtain ⟨_,r,v⟩ := h .absent rfl
  exact ⟨_,.app op .absent rfl r,v⟩


-- Parameters live in verification only. Reindexing uses ordinary composition.
def allAt {α : Type} (F : α → Contract I) : Contract I :=
  fun i t => ∃ a, F a i t

theorem atInstance {α : Type} (F : α → Contract I) (a : α) :
    Offers (allAt F) (F a) :=
  fun _ _ h => ⟨_,⟨a,h⟩,fun _ m => m⟩

theorem selectInstances {α β : Type} (F : α → Contract I) (σ : β → α) :
    Offers (allAt F) (allAt (F ∘ σ)) := by
  rintro i t ⟨b,h⟩
  exact atInstance F (σ b) i t h

-- For a FIXED component and common input contract, pointwise certificates
-- suffice. Nonemptiness ensures at least one witness of actual supply.
theorem uniform_iff {α : Type} [Nonempty α] (F : α → Contract J) :
    Carries f A (allAt F) ↔ ∀ a, Carries f A (F a) := by
  constructor
  · intro h a g env
    obtain ⟨d,s,r⟩ := h g env
    exact ⟨d,s,r.restrict (atInstance F a)⟩
  · intro h g env
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨d,s,r⟩ := h a g env
    refine ⟨d,s,r.1,?_⟩
    rintro i t ⟨b,hb⟩
    obtain ⟨w,u,q⟩ := h b g env
    have e := unique_frame r.1 s q.1 u
    rw [e]; exact q.2 i t hb

end YutaRun.Realization
