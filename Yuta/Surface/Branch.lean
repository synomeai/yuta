import Yuta.Surface.Meets
import Yuta.Surface.Reads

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

/-- Cases reached by an actual request and a successful shape. This keeps
    the choice of the original branch, including its learned equations. -/
inductive RetryFrom (v : View) (body : Syn) (a : Expr) (start : Case) : Case → Prop where
  | startAt : RetryFrom v body a start start
  | next {e u b ss d y e'} : RetryFrom v body a start e →
      check deep body a v e = .error (.open_ u b []) →
      shapes u b v (e.keep []) = .ok (ss,d) → y ∈ ss → y v (e.keep []) = .ok ((),e') →
      RetryFrom v body a start {e' with next := e.next}

theorem RetryFrom.only {e r d}
    (ok : check deep body a v c = .ok (r,d)) (h : RetryFrom v body a c e) : e = c := by
  induction h with
  | startAt => rfl
  | next _ request _ _ _ ih => rw [ih,ok] at request; cases request

#print axioms RetryFrom.only

/-- The invariant is needed at the initial case and at actual retries.
    In particular, arbitrary extensions of the set of names need not be
    well-typed starting points for the source reader. -/
theorem comparedAlong (D : Declared s) (full : s.holes = []) {x} (h : everywhere 256 (sameBody p name body a t) v c = .ok x) (still : c.waiting = []) (m : Made L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : Ty s.fams (θ.act a)) (R : Rests s v body a)
    {I : (String → Prop) → SigMap → Case → Prop} (init : I L θ c)
    (clean : ∀ {M η e u b ws}, I M η e → e.waiting = [] → (∀ k, L k → M k) →
      Ext L θ η → Made M v e → Good M η s v e →
      check deep body a v e = .error (.open_ u b ws) → ws = [])
    (retry : ∀ {M η e u b ss d y e' K ξ}, I M η e → e.waiting = [] →
      check deep body a v e = .error (.open_ u b []) →
      shapes u b v (e.keep []) = .ok (ss,d) → y ∈ ss → y v (e.keep []) = .ok ((),e') →
      (∀ k, M k → K k) → Ext M η ξ → Made K v e' → Good K ξ s v e' → I K ξ {e' with next := e.next})
    (reading : ∀ {M η e}, I M η e → e.waiting = [] → (∀ k, L k → M k) →
      Ext L θ η → Made M v e → Good M η s v e →
      ValueIs s (· = η) M v e a (check deep body a)) :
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
  let AtCase := fun e : Case => ∃ M η, I M η e ∧ e.waiting = [] ∧
    e.env.families = c.env.families ∧ (∀ k, L k → M k) ∧ Ext L θ η ∧ Made M v e ∧ Good M η s v e
  have here : AtCase c := ⟨L,θ,init,still,rfl,fun _ l => l,.refl _ _,m,g⟩
  obtain ⟨e,⟨L',θ',inv,st,fams,w,x,m',g'⟩,o⟩ := Covered.found (P := AtCase)
    (fun e u b ws ss d ⟨M,η,inv,st,fams,w,ext,me,ge⟩ q shape fine => by
      rcases first st q with ⟨_,eq⟩ | err
      · cases eq
      cases clean inv st w ext me ge err
      obtain ⟨J,r,gr,tab,mr,ku,kb,run⟩ := (reading inv st w ext me ge).opened _ _ _ err
      obtain ⟨ζ,z,gr',j⟩ := run η ge rfl
      obtain ⟨mk,keep⟩ := gr.restore (s := s) me mr
      rw [tab] at mk keep
      obtain ⟨y,i,e',K,ξ,ok,sub,ex,md,gd,n⟩ := shapesCover D full mk (keep ζ gr') ku kb j shape fine
      have steady := shapesSteady shape y i _ _ _ _ ok
      have le := fun k p => sub k (gr.sub k p)
      have back := z.trans ex gr.sub
      exact ⟨y,i,e',ok,K,ξ,retry inv st err shape i ok le back md gd,steady.1,steady.2.trans fams,
        fun k p => le k (w k p),ext.trans back w,md.again n,⟨gd.right,gd.facts,gd.typed,gd.vars,gd.captured⟩⟩)
    (everywhereCovers h) here
  rcases o with ⟨u,o⟩ | ⟨ws,q⟩
  · unfold sameBody at o
    obtain ⟨r,d,q,o⟩ := runBind.mp o
    have still := R.done _ _ _ st q
    obtain ⟨L₂,g₂,m₂,k₂,z⟩ := (reading inv st w x m' g').ok _ _ q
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
    exact (reading inv st w x m' g').never _ q' θ' g' rfl

/-- Use the checked reader only on the cases reached by the comparison. -/
theorem comparedReady (D : Declared s) (full : s.holes = []) {x}
    (h : everywhere 256 (sameBody p name body a t) v c = .ok x)
    (still : c.waiting = []) (m : Ready s (· = θ) L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : Ty s.fams (θ.act a)) (R : Rests s v body a)
    (read : Reads s deep)
    (clean : ∀ {M η e u b ws}, Ready s (· = η) M v e → e.waiting = [] → (∀ k, L k → M k) →
      Ext L θ η → Made M v e → Good M η s v e →
      check deep body a v e = .error (.open_ u b ws) → ws = [])
    (retry : ∀ {M η e u b ss d y e' K ξ}, Ready s (· = η) M v e → e.waiting = [] →
      check deep body a v e = .error (.open_ u b []) →
      shapes u b v (e.keep []) = .ok (ss,d) → y ∈ ss → y v (e.keep []) = .ok ((),e') →
      (∀ k, M k → K k) → Ext M η ξ → Made K v e' → Good K ξ s v e' →
      Ready s (· = ξ) K v {e' with next := e.next}) :
    ∃ e r d L' θ', check deep body a v e = .ok (r,d) ∧ d.waiting = [] ∧ (∀ k, L k → L' k) ∧
      Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧ e.env.families = c.env.families ∧
      Meets s (θ.act a) (θ.act t) (θ'.act r) := by
  refine comparedAlong D full h still m.toMade g kt ka ty R
    (I := fun M η e => Ready s (· = η) M v e) m clean retry ?_
  intro M η e ready _ sub ext _ _
  refine read.check _ _ ready ⟨ka.mono sub,?_⟩
  rintro ξ ⟨rfl,_⟩
  rw [ext.act ka]
  exact ty

#print axioms comparedReady
#print axioms comparedAlong

/-- Specialization for readers whose successful results and requests leave
    the table empty. Calm supplies both properties when there is no lambda. -/
theorem comparedEmpty (D : Declared s) (full : s.holes = []) {x} (h : everywhere 256 (sameBody p name body a t) v c = .ok x) (still : c.waiting = []) (m : Made L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : Ty s.fams (θ.act a)) (R : Rests s v body a)
    (clean : ∀ e u b ws, e.waiting = [] → check deep body a v e = .error (.open_ u b ws) → ws = [])
    (reading : ∀ {L' e}, (∀ k, L k → L' k) → Made L' v e →
      ValueIs s (Ext L θ) L' v e a (check deep body a)) :
    ∃ e r d L' θ', check deep body a v e = .ok (r,d) ∧ d.waiting = [] ∧ (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧ e.env.families = c.env.families ∧
      Meets s (θ.act a) (θ.act t) (θ'.act r) := by
  refine comparedAlong D full h still m g kt ka ty R (I := fun _ _ _ => True) trivial
    (fun _ st _ _ _ _ q => clean _ _ _ _ st q) (by intros; trivial) ?_
  intro M η e _ _ sub ext me _
  exact (reading sub me).weaken (fun _ _ eq => eq.symm ▸ ext)
    (fun _ _ _ _ k => k) (fun _ _ _ _ _ _ _ _ _ _ j => j)

#print axioms comparedEmpty

#print axioms sameBodyError
#print axioms sameBodyInterprets
#print axioms comparedBranch
end Surface.Reread
