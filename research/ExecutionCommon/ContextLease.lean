import SharedLifetime

/-! Contextual access is a proposition about the existing substitution.
No program transformation or executable region metadata. -/
namespace Arena.ContextLease
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Flow Live Pop
variable {sig : Param.Sig} {b : Book} {g : Ctx} {σ : Sub} {r : Rho}
  {a : History} {u v : Uses} {i : Nat} {l : Yuta.Memory.ReadsAt}
  {D : Fams} {S : Scope} {F : Uses → Uses} {t : Expr}

/-- A single substituted name can supply a view of i, even through fields. -/
def View (a : History) (b : Book) (σ : Sub) (r : Rho) (i j : Nat) :=
  ∃ y, r[j]? = some (some y) ∧ Points b y.val (σ j) ∧ Flow.ReadsAt a [y] i

/-- Pull back any predicate on context positions along a usage. -/
def Needs (P : Nat → Prop) (u : Uses) := ∃ j, (u j).get 1 ≠ 0 ∧ P j

variable {P : Nat → Prop}
theorem add : Needs P (plus u v) ↔ Needs P u ∨ Needs P v := by
  have h : ∀ x y : YutaUsage.Q, x + y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
    intro x y; cases x <;> cases y <;> decide
  simp only [Needs, show ∀ j, (plus u v j).get 1 = (u j).get 1 + (v j).get 1 from
    fun _ => rfl,h,or_and_right,exists_or]

theorem scale {k : YutaUsage.D} :
    Needs P (times k u) ↔ k.get 1 ≠ 0 ∧ Needs P u := by
  have h : ∀ x y : YutaUsage.Q, x * y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
    intro x y; cases x <;> cases y <;> decide
  simp only [Needs, show ∀ j, (times k u j).get 1 = k.get 1 * (u j).get 1 from
    fun _ => rfl,h,and_assoc,exists_and_left]

theorem siblings (pay : OneContext.Pays D S F) :
    Needs P (F (plus u v)) ↔ Needs P (F u) ∨ Needs P (F v) := by
  rw [pay.linear.add,add]

theorem reuseView (pay : OneContext.Pays D S F) :
    (Needs P (F (times reuse.weight u)) ↔ Needs P (F u)) ∧
    (Needs P (F (plus u u)) ↔ Needs P (F u)) := by
  rw [pay.linear.scale,scale,siblings pay,or_self,and_iff_right (by decide : reuse.weight.get 1 ≠ 0)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem put {w : Uses} :
    Needs P ((Usage.replaceTop w ∘ UK3.extend F) u) ↔
      (u 0).get 1 ≠ 0 ∧ Needs P w ∨ Needs P (F (tail u)) := by
  change Needs P (plus (times (u 0) w) (F (tail u))) ↔ _
  rw [add,scale]

theorem bind :
    Needs P (UK3.extend F u) ↔
      (u 0).get 1 ≠ 0 ∧ P 0 ∨ Needs (fun j => P (j+1)) (F (tail u)) := by
  constructor
  · rintro ⟨_|j,h,q⟩
    · exact .inl ⟨h,q⟩
    · exact .inr ⟨j,h,q⟩
  · rintro (⟨h,q⟩|⟨j,h,q⟩)
    · exact ⟨0,h,q⟩
    · exact ⟨j+1,h,q⟩

/-- Only the many grade can account for an overestimate. -/
theorem access (st : Stock sig b g σ r u l) (m : Mask v l) :
    (Flow.ReadsAt a (Lifetime.inputs l r) i ↔
      Needs (fun j => l j = true ∧ View a b σ r i j) v) ∧
    (Needs (View a b σ r i) v ↔ Flow.ReadsAt a (Lifetime.inputs l r) i ∨
      ∃ j, (v j).get 1 = .many ∧ l j = false ∧ View a b σ r i j) := by
  rw [Lifetime.roots st]
  have nz : ∀ j, l j = true → (v j).get 1 ≠ 0 := by
    intro j h z
    exact Bool.noConfusion (h.symm.trans ((m j).1 z))
  constructor
  · exact ⟨fun ⟨j,h,q⟩ => ⟨j,nz j h,h,q⟩,fun ⟨j,_,h,q⟩ => ⟨j,h,q⟩⟩
  · constructor
    · rintro ⟨j,h,q⟩
      cases e : l j with
      | true => exact .inl ⟨j,e,q⟩
      | false =>
        refine .inr ⟨j,?_,e,q⟩
        cases z : (v j).get 1 with
        | none => exact (h z).elim
        | once => exact Bool.noConfusion (e.symm.trans ((m j).2 z))
        | many => rfl
    · rintro (⟨j,h,q⟩|⟨j,h,_,q⟩)
      · exact ⟨j,nz j h,q⟩
      · exact ⟨j,by rw [h]; decide,q⟩

/-- Least bound over ALL reads compatible with Stock and Mask. A singleton
Stock is just the existing read premise at j, with no new judgement. -/
theorem least (st : Stock sig b g σ r v l) (m : Mask v l) :
    Needs (fun j => Stock sig b g σ r v (fun k => k == j) ∧ View a b σ r i j) v ↔
      ∃ l', Stock sig b g σ r v l' ∧ Mask v l' ∧
        Flow.ReadsAt a (Lifetime.inputs l' r) i := by
  constructor
  · rintro ⟨j,nz,sj,q⟩
    let l' := fun k => if k = j then true else l k
    have s' : Stock sig b g σ r v l' := by
      refine ⟨st.size,?_⟩
      intro k h
      by_cases e : k = j
      · subst k; exact sj.read j (by simp)
      · exact st.read k (by simpa [l',e] using h)
    refine ⟨l',s',?_,(Lifetime.roots s').mpr ⟨j,by simp [l'],q⟩⟩
    intro k
    by_cases e : k = j
    · subst k; exact ⟨fun z => (nz z).elim,fun _ => by simp [l']⟩
    · simpa [l',e] using m k
  · rintro ⟨l',s',m',h⟩
    obtain ⟨j,nz,rj,q⟩ := (access s' m').1.mp h
    refine ⟨j,nz,⟨s'.size,?_⟩,q⟩
    intro k e
    simp at e
    subst k
    exact s'.read j rj

variable {c : Config} {s : Store} {rest : Stack} {ids : List Nat}

/-- A uniform criterion over all Stock/Mask-compatible selections.
It quantifies over abstract selections, not realizability by a fixed term. -/
theorem uniform (st : Stock sig b g σ r v l) (m : Mask v l) :
    (∀ l', Stock sig b g σ r v l' → Mask v l' →
      ∀ i ∈ ids, ¬ Flow.ReadsAt a (Lifetime.inputs l' r ++ rest) i) ↔
    ∀ i ∈ ids, ¬ Needs (fun j => Stock sig b g σ r v (fun k => k == j) ∧
      View a b σ r i j) v ∧ ¬ Flow.ReadsAt a rest i := by
  constructor
  · intro off i mem
    refine ⟨fun hit => ?_,fun h => off l st m i mem (Lifetime.readsAppend.mpr (.inr h))⟩
    obtain ⟨l',s',m',h⟩ := (least st m).mp hit
    exact off l' s' m' i mem (Lifetime.readsAppend.mpr (.inl h))
  · intro off l' s' m' i mem h
    rcases Lifetime.readsAppend.mp h with x|x
    · exact (off i mem).1 ((least st m).mpr ⟨l',s',m',x⟩)
    · exact (off i mem).2 x

/-- Exact for the current layout. No closed-region assumption. -/
theorem release (st : Stock sig b g σ r u l) (m : Mask v l)
    (layout : c.stack = Lifetime.inputs l r ++ rest) (ok : Live.Sound c s) :
    Live.Sound c (ids.foldl Live.release s) ↔
      ∀ i ∈ ids, ¬ Needs (fun j => l j = true ∧ View c.history b σ r i j) v ∧
        ¬ Flow.ReadsAt c.history rest i := by
  simp only [Lifetime.cutIff layout ok,(access st m).1]

theorem placed (tab : Tabled D) (j : Param.Has D.sig S.ctx (S.at_ t))
    (bill : Admit D S true t v) (pay : OneContext.Pays D S F)
    (src : Usage.Upper S.frame v) (dst : Usage.Upper (Param.frame D.sig S.ctx) (F v)) :
    ∃ u z, Yuta.Memory.Paid (Param.flat D.sig) S.ctx (S.at_ t) z u ∧
      ∀ {b σ r}, Stock D.sig b S.ctx σ r u z.reads →
      ∀ {c : Config} {s rest} {ids : List Nat}, c.stack = Lifetime.inputs z.reads r ++ rest →
      Live.Sound c s →
      (Live.Sound c (ids.foldl Live.release s) ↔
        ∀ i ∈ ids, ¬ Needs (fun k => z.reads k = true ∧ View c.history b σ r i k) (F v) ∧
          ¬ Flow.ReadsAt c.history rest i) := by
  obtain ⟨u,z,_,p,h,_⟩ := PaidRights.placed tab j bill pay src dst
  refine ⟨u,z,p,?_⟩
  intro b σ r st c s rest ids layout ok
  exact release st (PaidRights.widen h dst st p.tracks).2 layout ok

/-- With a reuse-scaled bill, the selected inputs supply no private edges.
Only the caller might still supply such an edge. -/
theorem reuseBoundary {p : Program} {w : World}
    (pay : OneContext.Pays D S F)
    (st : Stock D.sig b S.ctx σ r u l) (m : Mask u l)
    (le : Within u (F (times reuse.weight v)))
    (hi : Usage.Upper (Param.frame D.sig S.ctx) (F (times reuse.weight v)))
    (rec : Records (shareAt D.sig b.ty) p w c.history)
    (layout : c.stack = Lifetime.inputs l r ++ rest)
    (ok : Valid c) (cov : Live.Sound c s)
    (closed : SharedLifetime.ClosedIn (shareAt D.sig b.ty) c.history ids) :
    ∃ f, Law (shareAt D.sig b.ty) c.history f ∧
      (Live.Sound c (ids.foldl Live.release s) ↔
        SharedLifetime.Clear c.stack ids ∧
        SharedLifetime.NoEdge c.history (held f rest) ids) := by
  obtain ⟨st',m'⟩ := PaidRights.widen le hi st m
  obtain ⟨f,law,eq⟩ := SharedLifetime.entry st' m' rec layout ok cov closed
  rw [pay.linear.scale,Conserve.reuseDue,List.nil_append,← layout] at eq
  exact ⟨f,law,eq⟩

/-- The same view in two selected contexts is covered by the common
generation, independently of which context is evaluated first. -/
theorem parallel {l' : Yuta.Memory.ReadsAt} {f : Nat → List Nat}
    {h : Owner.Memory} {L : Owner.Tickets}
    (x : Stock sig b g σ r u l) (y : Stock sig b g σ r v l')
    (mx : Mask u l) (my : Mask v l')
    (parts : Partition.Parts (shareAt sig b.ty) f c s)
    (layout : c.stack = Lifetime.inputs l r ++ Lifetime.inputs l' r)
    (law : Law (shareAt sig b.ty) c.history f) (ok : Valid c)
    (cov : Live.Sound c s) (track : Owner.Tracks s h L)
    (left : Needs (fun j => l j = true ∧ View c.history b σ r i j) u)
    (right : Needs (fun j => l' j = true ∧ View c.history b σ r i j) v) :
    Partition.pick L (Conserve.due f u r) i = none ∧
    Partition.pick L (Conserve.due f v r) i = none ∧
    Partition.common (shareAt sig b.ty) L i = some (h i).gen := by
  rw [← (Conserve.ofStock mx x law.shared).1,← (Conserve.ofStock my y law.shared).1]
  exact Partition.overlap parts layout law ok (List.prefix_refl _) cov track
    ((access x mx).1.mpr left) ((access y my).1.mpr right)

#print axioms reuseView
#print axioms least
#print axioms placed
#print axioms reuseBoundary
#print axioms parallel
end Arena.ContextLease
