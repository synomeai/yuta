import Yuta.Surface.Capture

/-! The scope of every possible local lookup is accounted for by Syn.free. -/
namespace Surface.Reread.Judgement
open UK2 UK3

variable {D : Language} {Φ : Facts} {Γ Δ : Context} {x : String}
  {p : Pat} {t a : Expr}

private theorem absent (h : (Γ ++ Δ).lookup x = none) :
    Γ.lookup x = none ∧ Δ.lookup x = none := by
  rw [List.lookup_append] at h
  cases q : Γ.lookup x <;> rw [q] at h
  · exact ⟨rfl,h⟩
  · cases h

private theorem absentBoth {first rest : Option Context}
    (eq : combine first rest = some Γ) (h : Γ.lookup x = none) :
    ∃ l r, first = some l ∧ rest = some r ∧ l.lookup x = none ∧ r.lookup x = none := by
  cases first <;> cases rest <;> cases eq
  exact ⟨_,_,rfl,rfl,(absent h).2,(absent h).1⟩

theorem Pattern.unbound (h : Pattern D Φ p t a (some Γ)) (no : Γ.lookup x = none) :
    x ∉ p.binds := by
  generalize eq : some Γ = out at h
  induction h using Pattern.rec
    (motive_2 := fun ps _ _ _ out _ => ∀ {Γ}, Γ.lookup x = none → some Γ = out →
      ∀ q ∈ ps, x ∉ q.binds) generalizing Γ with
  | wild => simp [Pat.binds,Pat.bindingSites]
  | var =>
    cases eq
    simp [Pat.binds,Pat.bindingSites]
    rintro rfl
    simp at no
  | conv _ _ _ ih => exact ih no eq
  | pair _ _ _ l r =>
    obtain ⟨_,_,i,j,u,v⟩ := absentBoth eq.symm no
    have a := l u i.symm
    have b := r v j.symm
    simpa [Pat.binds,Pat.bindingSites] using And.intro a b
  | con _ _ _ _ _ _ _ ih =>
    intro mem
    obtain ⟨z,m,e⟩ := List.mem_map.mp mem
    rw [Pat.bindingSites] at m
    obtain ⟨_,i,j⟩ := List.mem_flatten.mp m
    obtain ⟨⟨q,mem⟩,_,rfl⟩ := List.mem_map.mp i
    exact ih no eq q mem (List.mem_map.mpr ⟨z,j,e⟩)
  | nil => contradiction
  | cons _ _ l r =>
    rename_i no eq q mem
    obtain ⟨_,_,i,j,u,v⟩ := absentBoth eq.symm no
    cases mem with
    | head => exact l u i.symm
    | tail _ m => exact r v j.symm q m
  | pairMiss | miss => cases eq
  | missHead => contradiction

theorem Arm.unbound {alts b} (h : Arm D Φ t a alts Γ b) (no : Γ.lookup x = none) :
    ∃ p, (p,b) ∈ alts ∧ x ∉ p.binds := by
  induction h with
  | hit pat => exact ⟨_,.head _,pat.unbound no⟩
  | skip _ _ ih =>
    obtain ⟨p,m,u⟩ := ih no
    exact ⟨p,.tail _ m,u⟩

theorem Equation.unbound {eq} (h : Equation D eq Δ) (no : Δ.lookup x = Option.none)
    (m : x ∉ p.binds) : x ∉ boundNames (.pattern p eq) := by
  cases h with
  | none => simpa [boundNames]
  | named ne _ =>
    simp [boundNames,ne,m]
    rintro rfl
    simp at no

private def Found (x : String) (os : List Occurrence) :=
  ∃ o ∈ os, o.name = x

private theorem Found.left {os more} (h : Found x os) : Found x (os ++ more) := by
  obtain ⟨o,m,e⟩ := h
  exact ⟨o,List.mem_append_left _ m,e⟩

private theorem Found.right {os more} (h : Found x os) : Found x (more ++ os) := by
  obtain ⟨o,m,e⟩ := h
  exact ⟨o,List.mem_append_right _ m,e⟩

private theorem Found.part {α : Type} {xs : List α} {f : {a // a ∈ xs} → List Occurrence}
    {a : α} (m : a ∈ xs) (h : Found x (f ⟨a,m⟩)) : Found x (xs.attach.flatMap f) := by
  obtain ⟨o,i,e⟩ := h
  exact ⟨o,List.mem_flatMap.mpr ⟨_,List.mem_attach _ ⟨a,m⟩,i⟩,e⟩

private theorem telBody {b : Syn} {mode : Bool} {ps : List Surface.Param}
    (body : ∀ bs, x ∉ bs → Found x (b.freeAt mode bs []))
    (no : x ∉ ps.map Surface.Param.name) (bs) (outer : x ∉ bs) :
    Found x (Syn.free.tel mode bs ps b) := by
  induction ps generalizing bs with
  | nil => rw [Syn.free.tel]; exact body _ outer
  | cons a ps ih =>
    obtain ⟨p,u,n,ty⟩ := a
    rw [List.map_cons,List.mem_cons,not_or] at no
    rw [Syn.free.tel.eq_def]
    exact Found.right (ih no.2 _ (by simpa [boundNames] using And.intro no.1 outer))


private theorem used {mode b} (h : Uses x mode b) (bs args) (no : x ∉ bs) :
    Found x (b.freeAt mode bs args) := by
  induction h generalizing bs args with
  | name =>
    rw [Syn.freeAt]
    exact Found.left ⟨⟨x,false,[],bs,some args⟩,by simp [Occurrence.outside,no],rfl⟩
  | head _ ih => rw [Syn.freeAt]; exact (ih bs _ no).left
  | arg m _ ih => rw [Syn.freeAt]; exact (Found.part m (ih bs [] no)).right
  | @lam b p ps outside _ ih =>
    rw [Syn.freeAt]
    refine telBody (fun ns h => ih ns [] h) ?_ bs no
    have eq : (asNames ps).map Surface.Param.name = ps.map Meaning.paramName := by
      rw [asNames,List.map_map]
      exact List.map_congr_left fun a _ => (nameOf_eq a).symm.trans (nameParam a)
    rwa [eq]
  | lhs _ ih | proof _ ih => rw [Syn.freeAt]; exact (ih bs [] no).left
  | rhs _ ih | rewritten _ ih => rw [Syn.freeAt]; exact (ih bs [] no).right
  | @left _ _ _ z _ eq _ ih =>
    obtain ⟨_,_,_,ty⟩ := z
    simp only [Surface.Param.ty] at eq
    subst_vars
    rw [Syn.freeAt]
    exact (ih bs [] no).left
  | @right _ _ z _ ih =>
    cases z
    rw [Syn.freeAt.eq_def]
    exact (ih bs [] no).right
  | @product _ _ z ne _ ih =>
    cases z
    rw [Syn.freeAt.eq_def]
    exact Found.right (ih _ [] (by simpa [boundNames] using And.intro ne no))
  | @domain _ _ _ z _ _ eq _ ih =>
    obtain ⟨_,_,_,ty⟩ := z
    simp only [Surface.Param.ty] at eq
    subst_vars
    rw [Syn.freeAt,Syn.free.tel]
    exact (ih bs [] no).left
  | @range _ _ _ _ z ne _ ih =>
    cases z
    rw [Syn.freeAt,Syn.free.tel.eq_def]
    have tail := ih (_ :: bs) [] (by rw [List.mem_cons]; exact not_or.mpr ⟨ne,no⟩)
    rw [Syn.freeAt] at tail
    exact Found.right tail
  | endType _ ih => rw [Syn.freeAt,Syn.free.tel]; exact ih bs [] no
  | annot _ ih => rw [Syn.freeAt]; exact (ih bs [] no).left.left.left
  | value _ ih => rw [Syn.freeAt.eq_def]; exact (ih bs [] no).right.left.left
  | body pat n _ ih =>
    rw [Syn.freeAt.eq_def]
    exact Found.right (ih _ [] (by simp [boundNames,pat.unbound n,no]))
  | subject _ ih => rw [Syn.freeAt]; exact (ih bs [] no).left
  | arm hit eq n _ ih =>
    obtain ⟨l,r⟩ := absent n
    obtain ⟨p,m,i⟩ := hit.unbound l
    rw [Syn.freeAt]
    refine Found.right (Found.part m (Found.right (ih _ [] ?_)))
    exact fun mem => (List.mem_append.mp mem).elim (eq.unbound r i) no

theorem covers (ps : List Surface.Param) (b : Syn) : Covers ps b := by
  intro k outside h
  obtain ⟨o,i,e⟩ := used h [] [] (by simp)
  refine List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨i,?_⟩,e⟩
  have ident : ps.map nameOf = ps.map Meaning.paramName :=
    List.map_congr_left fun a _ => nameParam a
  simp [Occurrence.outside,e,ident,outside]

theorem reuseClosure {v : View} {c d : Case} {p ps b g} {w : Reread.Waiting} {θ : SigMap}
    (fits : TrueAt Φ → Reread.Fits θ v c)
    (run : sameWaiting p ps b g w v c = .ok (true,d))
    (old : Reads D Φ (inputs θ w.view.vars) (.lam p w.params w.body) t (θ.act w.type)) :
    Reads D Φ (inputs θ v.vars) (.lam p ps b) t (θ.act g) :=
  reuse fits run (covers ps b) old

#print axioms covers
#print axioms reuseClosure

end Surface.Reread.Judgement
