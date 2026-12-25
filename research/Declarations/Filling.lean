import research.Declarations.Closed

/-! Filling a hole and linking two parts are the same step: the column grows.
Only what is new is checked. -/
namespace Decl
open UK2 UK3 Expr

/-- `Fills s t`: the column `t` has every declaration of `s` in order. Holes may
have received bodies, and new declarations may stand anywhere. Each premise
speaks only of what is new. -/
inductive Fills : List Item → List Item → Prop where
  | nil : Fills [] []
  | data : Fills s t → (env t).families.lookup key = none →
      Fills (.data key share f::s) (.data key share f::t)
  | const : Fills s t → Delta.Fresh (env t).globals a.name → Fills (.const a share::s) (.const a share::t)
  | fill : Fills s t → Delta.Fresh (env t).globals a.name → b.name = a.name → b.binding = a.binding →
      body a = none → body b = some x → View (env t).globals σ → Types (env t) σ [] x a.binding.ty →
      (a.binding.mode.consumes = true → ∃ u, Costs (env t) σ [] x u ∧ Usage.Upper (resources (env t) []) u) →
      Fills (.const a share::s) (.const b share::t)
  | newData : Fills s t → View (env t).globals σ → (env t).families.lookup key = none →
      familyScoped key f = true → IndexTypes (env t) σ [] f.indices →
      (∀ row ∈ f.rows, RowTypes (env t) σ key f row.result [] row.fields) →
      Fills s (.data key share f::t)
  | newConst : Fills s t → View (env t).globals σ → Delta.Fresh (env t).globals a.name →
      Types (env t) σ [] a.binding.ty (.univ l) → (∀ x, body a = some x → Types (env t) σ [] x a.binding.ty) →
      (∀ x, body a = some x → a.binding.mode.consumes = true →
        ∃ u, Costs (env t) σ [] x u ∧ Usage.Upper (resources (env t) []) u) →
      Fills s (.const a share::t)

variable {d e : Env} {s t : List Item} {θ σ : SigMap}

theorem consFam {fs : List (String × Bool × Family)} {gs ds gs' ds' key b f}
    (fresh : fs.lookup key = none) : ∀ k g, family ⟨fs,gs,ds⟩ k = .ok g → family ⟨(key,b,f)::fs,gs',ds'⟩ k = .ok g :=
  fun k g h => (includes (d := ⟨fs,gs,ds⟩) (b := b) (f := f) fresh).fam k g h

theorem Fills.grows (w : Fills s t) : Grows (env s) (env t) := by
  induction w with
  | nil => exact ⟨fun _ _ h => h,by simp [env]⟩
  | @data s t key share f w fresh ih =>
    refine ⟨fun k g h => ?_,ih.glob⟩
    unfold family at h ⊢
    simp only [env,List.lookup_cons] at h ⊢
    cases q : k == key with
    | true => rw [q] at h; exact h
    | false =>
      rw [q] at h
      exact ih.fam k g h
  | const _ _ ih =>
    refine ⟨ih.fam,List.forall_mem_cons.mpr ⟨⟨_,List.mem_cons_self ..,rfl,rfl⟩,fun a m => ?_⟩⟩
    obtain ⟨b,m,z⟩ := ih.glob a m
    exact ⟨b,List.mem_cons_of_mem _ m,z⟩
  | fill _ _ n t _ _ _ _ _ ih =>
    refine ⟨ih.fam,List.forall_mem_cons.mpr ⟨⟨_,List.mem_cons_self ..,n,t⟩,fun a m => ?_⟩⟩
    obtain ⟨b,m,z⟩ := ih.glob a m
    exact ⟨b,List.mem_cons_of_mem _ m,z⟩
  | newData _ _ fresh _ _ _ ih => exact ⟨fun k g h => consFam fresh k g (ih.fam k g h),ih.glob⟩
  | newConst _ _ _ _ _ _ ih =>
    refine ⟨ih.fam,fun a m => ?_⟩
    obtain ⟨b,m,z⟩ := ih.glob a m
    exact ⟨b,List.mem_cons_of_mem _ m,z⟩

theorem Fills.longer (w : Fills s t) : ∃ F, Longer (env s).globals (env t).globals F := by
  induction w with
  | nil => exact ⟨_,.nil⟩
  | data _ _ ih => exact ih
  | const _ _ ih => exact ⟨_,.keep ih.choose_spec rfl rfl⟩
  | fill _ _ n t _ _ _ _ _ ih => exact ⟨_,.keep ih.choose_spec n t⟩
  | newData _ _ _ _ _ _ ih => exact ih
  | newConst _ _ _ _ _ _ ih => exact ⟨_,.skip ih.choose_spec⟩

theorem Longer.fresh {es fs F k} (w : Longer es fs F) (h : Delta.Fresh fs k) : Delta.Fresh es k := by
  intro a m
  obtain ⟨i,q⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨b,j,x,n,_⟩ := w.found i a q
  exact n ▸ h b (List.mem_of_getElem? x)

theorem bodyFresh {es k t} (h : bodyOf es k = some t) : ¬Delta.Fresh es k := by
  intro f
  induction es with
  | nil => simp [bodyOf] at h
  | cons a es ih =>
    rw [bodyOf] at h
    simp only [f a (List.mem_cons_self ..),ite_false] at h
    exact ih h fun b m => f b (List.mem_cons_of_mem _ m)

/-- Bodies are only added. -/
theorem Fills.bodies (w : Fills s t) : ∀ k x, bodyOf (env s).globals k = some x → bodyOf (env t).globals k = some x := by
  induction w with
  | nil => simp [env,bodyOf]
  | data _ _ ih => exact ih
  | const _ _ ih =>
    intro k t h
    simp only [env] at h ⊢
    rw [bodyOf] at h ⊢
    split <;> simp_all
  | fill _ _ n _ none _ _ _ _ ih =>
    intro k t h
    simp only [env] at h ⊢
    rw [bodyOf] at h ⊢
    rw [n]
    split <;> simp_all
  | newData _ _ _ _ _ _ ih => exact ih
  | newConst _ _ fresh _ _ _ ih =>
    intro k t h
    have h := ih k t h
    simp only [env]
    rw [bodyOf]
    split
    · rename_i eq; subst eq; exact (bodyFresh h fresh).elim
    · exact h

theorem Column.covers (h : Column t) (w : Fills s t) (θ) : Covers (env s).globals θ (full (env t).globals) :=
  fun k t b _ => fullBody h.ordered.1 (w.bodies k t b)

theorem Insts.grow {d e θ σ g seen bs xs} (w : Grows d e) (cl : σ.Closed) (r : ∀ t, σ.act (θ.act t) = σ.act t)
    (j : Insts d θ g seen bs xs) : Insts e σ g seen bs xs := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih => cases j with | cons a t => exact .cons (a.grow w cl r) (ih t)

theorem IndexTypes.grow (w : Grows d e) (cl : σ.Closed) (r : ∀ t, σ.act (θ.act t) = σ.act t) :
    ∀ {as g}, IndexTypes d θ g as → IndexTypes e σ g as
  | [],_,_ => trivial
  | _::_,_,h => ⟨h.1.grow w cl r,IndexTypes.grow w cl r h.2⟩

theorem RowTypes.grow (w : Grows d e) (cl : σ.Closed) (r : ∀ t, σ.act (θ.act t) = σ.act t) {key f res} :
    ∀ {fs g}, RowTypes d θ key f res g fs → RowTypes e σ key f res g fs
  | [],_,h => Insts.grow w cl r h
  | .stored _::_,_,h => ⟨h.1.grow w cl r,RowTypes.grow w cl r h.2⟩
  | .child _ _::_,_,h => ⟨Insts.grow w cl r h.1,RowTypes.grow w cl r h.2⟩

/-- What the older column says, the grown one says too. -/
theorem Fills.typed (w : Fills s t) (old : Column s) (new : Column t) (v : View (env s).globals θ) {g x a}
    (j : Types (env s) θ g x a) : Types (env t) (full (env t).globals) g x a :=
  j.grow w.grows new.closes (v.refine old.ordered.1 (fullFam _) (new.covers w θ))

theorem Fills.counted (w : Fills s t) (old : Column s) (new : Column t) (v : View (env s).globals θ) {g x u}
    (j : Costs (env s) θ g x u) :
    ∃ u', Costs (env t) (full (env t).globals) g x u' ∧ ∀ i, i < g.length → u' i = u i := by
  obtain ⟨F,l⟩ := w.longer
  refine ⟨_,j.grow w.grows new.closes (v.refine old.ordered.1 (fullFam _) (new.covers w θ)) (l.moves.over g),?_⟩
  intro i lt
  rw [besidesAt]; simp [lt]

theorem Longer.upper {es fs F} (w : Longer es fs F) : ∀ u, Usage.Upper (es.map Entry.binding) u →
    Usage.Upper (fs.map Entry.binding) (F u) := by
  induction w with
  | nil => intro _ _ i b h; simp at h
  | keep _ _ t ih =>
    intro u c i b h
    cases i with
    | zero => exact c 0 b (by simpa [← t] using h)
    | succ i => exact ih (tail u) (fun j b f => c (j+1) b (by simpa using f)) i b (by simpa using h)
  | skip _ ih =>
    intro u c i b h
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact ih u c i b (by simpa using h)

/-- Filling and linking keep a column correct. -/
theorem Fills.column (w : Fills s t) (h : Column s) : Column t := by
  induction w with
  | nil => exact .empty
  | @data s t key share f w fresh ih =>
    cases h with
    | @data _ θ _ _ _ h v _ sc ix rows =>
      have new := ih h
      have r := v.refine h.ordered.1 (fullFam _) (new.covers w θ)
      exact .data new new.view fresh sc (ix.grow w.grows new.closes r) fun row m => (rows row m).grow w.grows new.closes r
  | @const s t a share w fresh ih =>
    cases h with
    | @const _ θ _ _ l h v _ ty b paid =>
      have new := ih h
      have r := v.refine h.ordered.1 (fullFam _) (new.covers w θ)
      refine .const new new.view fresh (ty.grow w.grows new.closes r) (fun x q => (b x q).grow w.grows new.closes r) ?_
      intro x q use
      obtain ⟨u,j,up⟩ := paid x q use
      obtain ⟨F,l⟩ := w.longer
      exact ⟨_,j.grow w.grows new.closes r l.moves,by simpa [resources] using l.upper u (by simpa [resources] using up)⟩
  | @fill s t a b x σ share w fresh n ty none some v j paid ih =>
    cases h with
    | @const _ θ _ _ l h v' _ sort _ _ =>
      have new := ih h
      have r := v'.refine h.ordered.1 (fullFam _) (new.covers w θ)
      have back := v.refine new.ordered.1 (fullFam _) (fullCovers new.ordered.1 σ)
      have self : Grows (env t) (env t) := ⟨fun _ _ h => h,fun a m => ⟨a,m,rfl,rfl⟩⟩
      refine .const new new.view (n ▸ fresh) (ty ▸ sort.grow w.grows new.closes r) ?_ ?_
      · intro x' q
        rw [some] at q; cases q
        exact ty ▸ j.grow self new.closes back
      · intro x' q use
        rw [some] at q; cases q
        obtain ⟨u,c,up⟩ := paid (ty ▸ use)
        exact ⟨u,c.grow self new.closes back ⟨idLinear,by simp,fun a i m => ⟨a,i,m,rfl,rfl⟩,fun _ h => h⟩,up⟩
  | newData w v fresh sc ix rows ih => exact .data (ih h) v fresh sc ix rows
  | newConst w v fresh ty b paid ih => exact .const (ih h) v fresh ty b paid

/-- A part that was checked alone runs correctly after every hole is filled:
the filled column is not checked again. -/
theorem Fills.runs (w : Fills s t) (h : Column s) (c : Complete (env t)) (v : View (env s).globals θ) {x a}
    (j : Types (env s) θ [] x a) :
    ∃ b u, Canonical.Value (flat (env t)) ((full (env t).globals).act a) u ∧
      ∀ n ≥ b, computeAt n ((full (env t).globals).act x) = .ok u :=
  (w.column h).canonical c (w.column h).view (w.typed h (w.column h) v j)

#print axioms Fills.column
#print axioms Fills.typed
#print axioms Fills.counted
#print axioms Fills.runs
end Decl
