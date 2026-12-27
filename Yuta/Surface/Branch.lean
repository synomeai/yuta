import Yuta.Surface.Meets

/-! The part of a comparison that can ask the caller for another case. -/
namespace Surface.Reread
open UK2 UK3
open _root_.Param (Sig Declared)
open OneContext.Moves (El Ty)

variable {s : Sig} {L : String → Prop} {θ : SigMap} {v : View} {c d : Case}
variable {p : Pos} {name : String} {body : Syn} {a t : Expr}

attribute [local irreducible] deep

/-- The retry in equalAt is private. Only these two steps matter for requests. -/
def comparisonStart (body : Syn) (a t : Expr) : R Unit := do
  let r ← check deep body a
  discard (equal deep t r)

theorem sameBodyError {e} (h : sameBody p name body a t v c = .error e) :
    (∃ m, e = .wrong m) ∨ comparisonStart body a t v c = .error e := by
  unfold sameBody at h
  unfold comparisonStart
  rcases runError h with err | ⟨r,d,ok,h⟩
  · right
    change Except.bind (check deep body a v c) (fun i => discard (equal deep t i.1) v i.2) = _
    rw [err]; rfl
  rcases runError h with err | ⟨b,_,_,err⟩
  · rcases equalAtError err with wrong | eq
    · exact .inl wrong
    right
    change Except.bind (check deep body a v c) (fun i => discard (equal deep t i.1) v i.2) = _
    rw [ok]
    change Except.bind (equal deep t r v d) (fun j => .ok ((),j.2)) = _
    rw [eq]; rfl
  left
  split at err
  · cases err
  · exact ((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ =>
      Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).2 _ err

variable {A : (String → Prop) → Unit → Prop} {B : SigMap → Unit → Prop}

theorem sameBodyInterprets
    (steps : ∀ {M e}, (∀ k, L k → M k) → Made M v e →
      Says s (Ext L θ) M v e (comparisonStart body a t) A B) :
    InterpretsOpen s (sameBody p name body a t) v L θ (fun _ => True) := by
  intro M η e u b ws _ sub ext m g q
  rcases sameBodyError q with ⟨_,eq⟩ | err
  · cases eq
  exact Says.interpretsOpen (T := fun _ => True)
    (fun _ w h => steps w h) (fun _ _ => trivial) M η e u b ws trivial sub ext m g err

/-- Find a successful comparison for the given interpretation, allowing
    functions to survive a split. No condition on the final table is used. -/
theorem comparedBranch (D : Declared s) (full : s.holes = []) {y}
    (ok : everywhere 256 (sameBody p name body a t) v c = .ok y)
    (m : Made L v c) (g : Good L θ s v c)
    (steps : ∀ {M e}, (∀ k, L k → M k) → Made M v e →
      Says s (Ext L θ) M v e (comparisonStart body a t) A B) :
    ∃ e r d z M η, check deep body a v e = .ok (r,d) ∧
      equalAt deep a t r v d = .ok (true,z) ∧ (∀ k, L k → M k) ∧ Ext L θ η ∧
      Made M v e ∧ Good M η s v e ∧ e.env.families = c.env.families := by
  obtain ⟨e,M,η,⟨_,fam⟩,w,x,me,ge,out⟩ := (everywhereCovers ok).withTable D full
    trivial (sameBodyInterprets steps) m g
  rcases out with ⟨_,ok⟩ | ⟨ws,q⟩
  · unfold sameBody at ok
    obtain ⟨r,d,read,ok⟩ := runBind.mp ok
    obtain ⟨b,z,eq,ok⟩ := runBind.mp ok
    split at ok
    · rename_i h; subst h; exact ⟨e,r,d,z,M,η,read,eq,w,x,me,ge,fam⟩
    · exact (((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ =>
        Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).1 _ _ ok).2.elim
  · rcases sameBodyError q with ⟨_,eq⟩ | err
    · cases eq
    exact ((steps w me).never ws err η ge x).elim

/-- Specialization for readers whose successful results and requests leave
    the table empty. Calm supplies both properties when there is no lambda. -/
theorem comparedEmpty (D : Declared s) (full : s.holes = []) {x} (h : everywhere 256 (sameBody p name body a t) v c = .ok x) (still : c.waiting = []) (m : Made L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : Ty s.fams (θ.act a)) (R : Rests s v body a)
    (clean : ∀ e u b ws, e.waiting = [] → check deep body a v e = .error (.open_ u b ws) → ws = [])
    (reading : ∀ {L' e}, (∀ k, L k → L' k) → Made L' v e →
      ValueIs s (Ext L θ) L' v e a (check deep body a)) :
    ∃ e r d L' θ', check deep body a v e = .ok (r,d) ∧ d.waiting = [] ∧ (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧ e.env.families = c.env.families ∧
      Meets s (θ.act a) (θ.act t) (θ'.act r) := by
  -- With an empty table only check can ask for another case.
  have rest : ∀ {e r d q}, e.waiting = [] → check deep body a v e = .ok (r,d) → sameBody p name body a t v e = .error q → ∃ m, q = .wrong m := fun {e r d q} st ok h => by
    unfold sameBody at h
    rcases runError h with h | ⟨_,_,p,h⟩
    · rw [ok] at h; cases h
    cases ok.symm.trans p
    rcases runError h with h | ⟨b,_,p,h⟩
    · exact equalAtLooks (R.done _ _ _ st ok) h
    split at h
    · cases h
    · exact ((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ => Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).2 _ h
  have first : ∀ {e q}, e.waiting = [] → sameBody p name body a t v e = .error q → (∃ m, q = .wrong m) ∨ check deep body a v e = .error q := fun {e q} st h => by
    cases o : check deep body a v e with
    | ok r => exact .inl (rest st o h)
    | error q' =>
      unfold sameBody at h
      rcases runError h with h | ⟨_,_,p,_⟩
      · exact .inr (o.symm.trans h)
      · rw [o] at p; cases p
  have opening : InterpretsOpen s (sameBody p name body a t) v L θ (· = []) := by
    intro M η e u b ws st w ext me ge q
    rcases first st q with ⟨_,eq⟩ | err
    · cases eq
    obtain ⟨K,d,gr,eq,md,ku,kb,run⟩ := (reading w me).opened _ _ _ err
    obtain ⟨ξ,x,gd,j⟩ := run η ge ext
    obtain ⟨mk,keep⟩ := gr.restore (s := s) me md
    subst ws
    exact ⟨K,ξ,clean _ _ _ _ st err,gr.sub,x,mk,keep _ gd,ku,kb,j⟩
  obtain ⟨e,L',θ',⟨st,fams⟩,w,x,m',g',o⟩ :=
    (everywhereCovers h).withTable D full still opening m g
  rcases o with ⟨u,o⟩ | ⟨ws,q⟩
  · unfold sameBody at o
    obtain ⟨r,d,q,o⟩ := runBind.mp o
    have still := R.done _ _ _ st q
    obtain ⟨L₂,g₂,m₂,k₂,z⟩ := (reading w m').ok _ _ q
    -- Where none waits, only `L'` has values.
    obtain rfl : L₂ = L' := funext fun k => propext ⟨fun l => (g₂.new k l).resolve_right (by simp [Waits,still]),g₂.sub k⟩
    refine ⟨e,r,d,L₂,θ',q,still,w,x,m',g',fams,?_⟩
    obtain ⟨yes,_,q',o⟩ := runBind.mp o
    split at o
    · rename_i y; subst y
      have := equalAtSame still q' m₂ (g'.back m' g₂.toLater (still.trans st.symm)) (kt.mono w) k₂ (ka.mono w) (by rw [x.act ka]; exact ty)
      rwa [x.act ka,x.act kt] at this
    · exact (((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ => Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).1 _ _ o).2.elim
  · exfalso
    rcases first st q with ⟨_,e⟩ | q'
    · cases e
    exact (reading w m').never _ q' θ' g' x

#print axioms comparedEmpty

#print axioms sameBodyError
#print axioms sameBodyInterprets
#print axioms comparedBranch
end Surface.Reread
