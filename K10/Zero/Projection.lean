import K10.Zero.Visibility

namespace Yuta.K10.Z.Projection
open K7 (Plan Layout Code Value emit run)
variable {n : Nat}

-- An erased slot may have no address, or a different address. Retained
-- references must still point at identical compact machine slots.
def agree (q : Plan n) (a b : Layout n) :=
  ∀ i, reads q i = true → a i = b i

private theorem ext (k : Bool) (a b : Layout n) (q : Plan (n+1))
    (h : ∀ i, reads q i.succ = true → a i = b i) :
    agree q (K7.extend k a) (K7.extend k b) := by
  intro i hi
  cases i using Fin.cases with
  | zero => cases k <;> rfl
  | succ j => cases k <;> simp [K7.extend,h j hi]

theorem emit_eq {q : Plan n} {a b : Layout n} (h : agree q a b) :
    emit a q = emit b q := by
  induction q with
  | missing => rfl
  | var j => simp only [emit,h j (by simp [reads])]
  | lam k t ih =>
    simp only [emit,ih (ext k a b t h)]
  | app f x ih jh =>
    have l : agree f a b := fun i e => h i (by simp [reads,e])
    have r : agree x a b := fun i e => h i (by simp [reads,e])
    simp only [emit,ih l,jh r]
  | pack l r x y ih jh =>
    have p (e : l = true) : agree x a b := fun i f => h i (by simp [reads,e,f])
    have s (e : r = true) : agree y a b := fun i f => h i (by simp [reads,e,f])
    cases l <;> cases r <;> simp [emit]
    all_goals first
      | rw [ih (p rfl),jh (s rfl)]
      | rw [ih (p rfl)]
      | rw [jh (s rfl)]
  | split l r x y ih jh =>
    have p : agree x a b := fun i e => h i (by simp [reads,e])
    have s : agree y (K7.extend r (K7.extend l a)) (K7.extend r (K7.extend l b)) := by
      apply ext
      intro i e
      cases i using Fin.cases with
      | zero => cases l <;> rfl
      | succ j =>
        have v := h j (by simp [reads,e])
        cases l <;> simp [K7.extend,v]
    simp only [emit,ih p,jh s]

theorem machine_eq {g : Ctx n} {x : Term n} {t q} {a b : Layout n}
    (h : scan g x = some (t,q))
    (same : ∀ i, (UseTree.demand t i).get 1 ≠ 0 → a i = b i)
    (fuel : Nat) (env : List Value) :
    (emit a q).bind (run fuel env) = (emit b q).bind (run fuel env) := by
  have eq : agree q a b := by
    intro i e
    exact same i (fun z => by rw [scanSilent h i z] at e; contradiction)
  rw [emit_eq eq]

-- Emission may also fail at a live type constructor. Together with covered, ready
-- characterizes exactly which plans can be lowered.
def ready {n : Nat} : Plan n → Bool
  | .missing => false
  | .var _ => true
  | .lam b q => (!reads q 0 || b) && ready q
  | .app p q => ready p && ready q
  | .pack b c p q => (!b || ready p) && (!c || ready q)
  | .split b c p q => (!reads q 1 || b) && (!reads q 0 || c) && ready p && ready q

def covered (q : Plan n) (a : Layout n) := ∀ i, reads q i = true → (a i).isSome = true

private theorem coverExt (k : Bool) (a : Layout n) (q : Plan (n+1))
    (first : reads q 0 = true → k = true)
    (tail : ∀ i, reads q i.succ = true → (a i).isSome = true) :
    covered q (K7.extend k a) := by
  intro i e
  cases i using Fin.cases with
  | zero => rw [first e]; rfl
  | succ j => cases k <;> simp [K7.extend,tail j e]

theorem emit_ready {q : Plan n} {a : Layout n} (ok : ready q = true) (cov : covered q a) :
    ∃ c, emit a q = some c := by
  induction q with
  | missing => contradiction
  | var i =>
    have u := cov i (by simp [reads])
    cases v : a i <;> simp_all [emit]
  | lam k q ih =>
    simp [ready] at ok
    have first : reads q 0 = true → k = true := by
      intro h; simp_all
    obtain ⟨c,h⟩ := ih ok.2 (coverExt k a q first cov)
    simp [emit,h]
  | app p q ih jh =>
    simp only [ready,Bool.and_eq_true] at ok
    obtain ⟨x,h⟩ := ih ok.1 (a := a) (fun i e => cov i (by simp [reads,e]))
    obtain ⟨y,k⟩ := jh ok.2 (a := a) (fun i e => cov i (by simp [reads,e]))
    simp [emit,h,k]
  | pack b c p q ih jh =>
    have l (h : b = true) : ∃ x, emit a p = some x := by
      apply ih
      · simp [ready,h] at ok; exact ok.1
      · exact fun i e => cov i (by simp [reads,h,e])
    have r (h : c = true) : ∃ y, emit a q = some y := by
      apply jh
      · simp [ready,h] at ok; exact ok.2
      · exact fun i e => cov i (by simp [reads,h,e])
    cases b <;> cases c
    · simp [emit]
    · obtain ⟨y,k⟩ := r rfl; simp [emit,k]
    · obtain ⟨x,h⟩ := l rfl; simp [emit,h]
    · obtain ⟨x,h⟩ := l rfl; obtain ⟨y,k⟩ := r rfl; simp [emit,h,k]
  | split b c p q ih jh =>
    simp [ready] at ok
    have s : covered q (K7.extend c (K7.extend b a)) := by
      apply coverExt
      · intro e; simp_all
      intro i e
      cases i using Fin.cases with
      | zero =>
        have hb : b = true := by simp_all
        rw [hb]; rfl
      | succ j =>
        have v := cov j (by simp [reads,e])
        cases b <;> simp [K7.extend,v]
    obtain ⟨x,h⟩ := ih ok.1.2 (a := a) (fun i e => cov i (by simp [reads,e]))
    obtain ⟨y,k⟩ := jh ok.2 s
    simp [emit,h,k]

theorem closed_ready {t : Term 0} {a q} (h : check t = some (a,q)) (ok : ready q = true) :
    ∃ c, executable t = some c := by
  obtain ⟨c,e⟩ := emit_ready ok (a := K7.layout .nil) (fun i => Fin.elim0 i)
  exact ⟨c,by simp [executable,h,e]⟩

private theorem coverAt {k : Bool} {a : Layout n} {q : Plan (n+1)}
    (h : covered q (K7.extend k a)) :
    (!reads q 0 || k) = true ∧ ∀ i, reads q i.succ = true → (a i).isSome = true := by
  constructor
  · cases b : reads q 0 with
    | false => rfl
    | true => have z := h 0 b; cases k <;> simp_all [K7.extend]
  · intro i e
    have z := h i.succ e
    cases k <;> simpa [K7.extend] using z

theorem emit_needs {q : Plan n} {a : Layout n} {c : Code}
    (h : emit a q = some c) : ready q = true ∧ covered q a := by
  induction q generalizing c with
  | missing => contradiction
  | var j =>
    refine ⟨rfl,?_⟩
    intro i hi
    simp [reads] at hi
    subst i
    cases e : a j <;> simp_all [emit]
  | lam k t ih =>
    simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,e,_⟩ := h
    obtain ⟨r,v⟩ := ih e
    exact ⟨by simp [ready,r,(coverAt v).1],(coverAt v).2⟩
  | app p q ih jh =>
    simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,x,_,y,_⟩ := h
    obtain ⟨rp,vp⟩ := ih x
    obtain ⟨rq,vq⟩ := jh y
    refine ⟨by simp [ready,rp,rq],?_⟩
    intro i e
    simp [reads] at e
    exact e.elim (vp i) (vq i)
  | pack b d p q ih jh =>
    have l (hb : b = true) : ready p = true ∧ covered p a := by
      cases e : emit a p with
      | none => simp [emit,hb,e] at h
      | some _ => exact ih e
    have r (hd : d = true) : ready q = true ∧ covered q a := by
      cases e : emit a q with
      | none => cases b <;> cases f : emit a p <;> simp [emit,hd,e,f] at h
      | some _ => exact jh e
    constructor
    · cases b <;> cases d <;> simp_all [ready]
    · intro i e
      simp [reads] at e
      rcases e with ⟨k,f⟩|⟨k,f⟩
      · exact (l k).2 i f
      · exact (r k).2 i f
  | split b d p q ih jh =>
    simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,x,_,y,_⟩ := h
    obtain ⟨rp,vp⟩ := ih x
    obtain ⟨rq,vq⟩ := jh y
    obtain ⟨snd,tail⟩ := coverAt vq
    have fst : (!reads q 1 || b) = true := by
      cases z : reads q 1 with
      | false => rfl
      | true =>
        have k := tail 0 z
        cases b <;> first | rfl | contradiction
    refine ⟨by simp only [ready,fst,snd,rp,rq]; rfl,?_⟩
    intro i e
    simp [reads] at e
    rcases e with k|k
    · exact vp _ k
    · have z := tail i.succ k
      cases b <;> simpa [K7.extend] using z

theorem closed_exact {t : Term 0} {a q} (h : check t = some (a,q)) :
    (∃ c, executable t = some c) ↔ ready q = true := by
  constructor
  · rintro ⟨c,e⟩
    simp [executable,h] at e
    exact (emit_needs e).1
  · exact closed_ready h
end Yuta.K10.Z.Projection
