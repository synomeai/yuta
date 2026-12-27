import Yuta.Surface.Typing

/-! **Every function is compared at every argument.** Let `θ` give closed
members of their types to the unknown constants. A comparison that went through
all cases was made in a case that is good for an extension of `θ`, with a source
term of the right type, and the kernel term is equal to it (`compared`). -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)

variable {s : Sig} {L : String → Prop} {θ : SigMap} {v : View} {c d : Case}

/-- Equal members of `A`, functions at every closed argument. -/
inductive Meets (s : Sig) : Expr → Expr → Expr → Prop where
  | same : Ev l r → Meets s A l r
  | each : Ev A (.pi k m X B) → (∀ u, Shut u → El s.fams u X → Meets s (UK2.subst [u] B) (.app l u) (.app r u)) → Meets s A l r

/-- Where no function waits, `equal` is a look at normal forms. -/
theorem equalRun {n l r} (none : c.waiting = []) : equal (n+1) l r v c =
    match look v.bodies v.w.defs c.facts l r with | .ok (yes,_,_) => .ok (yes,c) | .error m => .error (.wrong m) := by
  unfold equal
  change Except.bind ((ofE (look v.bodies v.w.defs c.facts l r) : R _) v c) _ = _
  cases look v.bodies v.w.defs c.facts l r with
  | error => rfl
  | ok r =>
    obtain ⟨_ | _,l,r⟩ := r
    · change (if (l == r || c.waiting.isEmpty) = true then (pure false : R Bool) else _) v c = _
      rw [ite_eq_left (by simp [none])]; rfl
    · rfl
theorem equalLooks {n l r} (none : c.waiting = []) : (∀ {b d}, equal n l r v c = .ok (b,d) → d = c) ∧ ∀ {e}, equal n l r v c = .error e → ∃ m, e = .wrong m := by
  cases n with
  | zero => exact ⟨fun h => (by cases h),fun h => by cases h; exact ⟨_,rfl⟩⟩
  | succ n =>
    rw [equalRun none]
    split
    · exact ⟨fun h => (by cases h; rfl),fun h => by cases h⟩
    · exact ⟨fun h => (by cases h),fun h => by cases h; exact ⟨_,rfl⟩⟩

-- It is a number that no proof should count to.
attribute [local irreducible] deep

/-- A true result means that every case was checked inside `holds`. -/
theorem holdsCovered {x : R Bool} (q : equal.holds x v c = .ok (true,d)) :
    Covered (do unless ← x do throw (.wrong "")) v c := by
  unfold equal.holds at q
  rw [runCatch] at q
  split at q
  · rename_i h
    cases q
    obtain ⟨_,_,p,_⟩ := runBind.mp h
    exact everywhereCovers p
  · cases q

/-- If the comparison cannot request or rule out a case, it succeeded here. -/
theorem holdsQuiet {x : R Bool} (quiet : ∀ {e}, x v c = .error e → ∃ m, e = .wrong m)
    (q : equal.holds x v c = .ok (true,d)) : ∃ e, x v c = .ok (true,e) := by
  cases holdsCovered q with
  | holds p =>
    obtain ⟨b,e,w,r⟩ := runBind.mp p
    cases b
    · cases r
    · exact ⟨e,w⟩
  | never p | opened p =>
    rcases runError p with p | ⟨b,_,_,p⟩
    · obtain ⟨_,h⟩ := quiet p; cases h
    · cases b <;> cases p

theorem equalAtLooks : ∀ {n a l r c}, c.waiting = [] → ∀ {e}, equalAt n a l r v c = .error e → ∃ m, e = .wrong m
  | 0,_,_,_,_,_,_,q => by cases q; exact ⟨_,rfl⟩
  | n+1,a,l,r,c,still,e,q => by
    unfold equalAt at q
    rcases runError q with q | ⟨_,_,_,q⟩
    · exact (equalLooks still).2 q
    split at q
    · cases q
    rcases runError q with q | ⟨_,_,_,q₁⟩
    · exact (Quiet.settle a v _).2 _ q
    split at q₁
    · rcases runError q₁ with q | ⟨_,_,_,q₂⟩
      · cases q
      unfold equal.holds at q₂
      rw [runCatch] at q₂
      split at q₂ <;> cases q₂
    · cases q₁

theorem equalAtSame : ∀ {n a l r c L θ d}, c.waiting = [] → equalAt n a l r v c = .ok (true,d) → Made L v c → Good L θ s v c → In L 0 l → In L 0 r → In L 0 a →
    Ty s.fams (θ.act a) → Meets s (θ.act a) (θ.act l) (θ.act r)
  | 0,_,_,_,_,_,_,_,_,q,_,_,_,_,_,_ => by cases q
  | n+1,a,l,r,c,L,θ,d,still,q,m,g,kl,kr,ka,ty => by
    unfold equalAt at q
    obtain ⟨b,_,p,q⟩ := runBind.mp q
    cases (equalLooks still).1 p
    split at q
    · rename_i e; subst e
      exact .same (equalSame g.fits still p)
    obtain ⟨a',_,p₁,q₁⟩ := runBind.mp q
    have e := g.settles p₁
    obtain ⟨e₀,ka'⟩ := m.settles p₁ ka
    have e₀ := e₀.symm
    subst e₀
    split at q₁
    · rename_i k u x t
      obtain ⟨_,_,p₂,q₂⟩ := runBind.mp q₁
      cases p₂
      obtain ⟨_,q₂⟩ := holdsQuiet (fun q => equalAtLooks (c := c.more x) still q) q₂
      have ty' : Ty s.fams (.pi k u (θ.act x) (θ.act t)) := by have := ty.conv e; rwa [SigMap.act] at this
      refine .each (by have := e; unfold Agree at this; rw [SigMap.act] at this; exact this) fun w sh j => ?_
      have m' := m.more ka'.1
      have g' := g.more m ka'.1 j sh
      have x' := extSet m θ w
      have cl := g'.right.names.closed
      have at_ : (SigMap.set θ (freshName c.next) w).act (.global (freshName c.next)) = w := by rw [SigMap.act,setHere]
      have sub : ∀ k, L k → More L c k := fun _ => .inl
      have eB : (SigMap.set θ (freshName c.next) w).act (UK2.subst [.global (freshName c.next)] t) = UK2.subst [w] (θ.act t) := by
        rw [SigMap.actSub cl,List.map_cons,List.map_nil,at_,x'.act ka'.2]
      have := equalAtSame (θ := SigMap.set θ (freshName c.next) w) (c := c.more x) still q₂ m' g' ⟨kl.mono sub,.inr rfl⟩ ⟨kr.mono sub,.inr rfl⟩
        (liveSub (seen := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩) (by rw [eB]; exact ty'.ofPi.2 _ j)
      rw [eB] at this
      simp only [SigMap.act,setHere] at this
      rwa [x'.act kl,x'.act kr] at this
    · cases q₁

variable {p : Pos} {name : String} {body : Syn} {a t : Expr}

/-- What the comparison of a body rests on: where a case is asked for or left
out, each function that waits then has a value. There is none for a body whose
functions wait for no argument. -/
structure Rests (s : Sig) (v : View) (body : Syn) (a : Expr) : Prop where
  opened : ∀ c u b ws, c.waiting = [] → check deep body a v c = .error (.open_ u b ws) → Filled s ws
  never : ∀ c ws, c.waiting = [] → check deep body a v c = .error (.never ws) → Filled s ws
  done : ∀ c r d, c.waiting = [] → check deep body a v c = .ok (r,d) → d.waiting = []

/-- **Every function is compared at every argument.** -/
theorem compared (D : Declared s) (full : s.holes = []) {x} (h : everywhere 256 (sameBody p name body a t) v c = .ok x) (still : c.waiting = []) (m : Made L v c) (g : Good L θ s v c)
    (kt : In L 0 t) (ka : In L 0 a) (ty : Ty s.fams (θ.act a)) (R : Rests s v body a) :
    ∃ e r d L' θ', check deep body a v e = .ok (r,d) ∧ d.waiting = [] ∧ (∀ k, L k → L' k) ∧ Ext L θ θ' ∧ Made L' v e ∧ Good L' θ' s v e ∧ e.env.families = c.env.families ∧
      Meets s (θ.act a) (θ.act t) (θ'.act r) := by
  -- What the reading says in any case that is reached.
  have reading : ∀ {L' θ' e}, (∀ k, L k → L' k) → Ext L θ θ' → Made L' v e → ValueIs s (Ext L θ) L' v e a (check deep body a) := fun w x m' =>
    (reads D full deep).check _ _ m' ⟨ka.mono w,fun η q => by rw [q.1.act ka]; exact ty⟩
  -- The rest of a comparison only stops with a message.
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
  obtain ⟨e,L',θ',⟨st,fams⟩,w,x,m',g',o⟩ := Covered.good D full (x := sameBody p name body a t) (v := v) still (fun L' θ' e t' b ws st w x m' g' q f => by
      rcases first st q with ⟨_,e⟩ | q
      · cases e
      obtain ⟨_,k₁,k₂,z⟩ := (reading w x m').opened _ _ _ q
      exact ⟨k₁.mono fun _ h => h.1,k₂.mono fun _ h => h.1,z θ' g' x f⟩)
    (fun c u b ws st q => (first st q).elim (fun ⟨_,e⟩ => by cases e) (R.opened c u b ws st)) (everywhereCovers h) m g
  rcases o with ⟨u,o⟩ | ⟨ws,q⟩
  · unfold sameBody at o
    obtain ⟨r,d,q,o⟩ := runBind.mp o
    have still := R.done _ _ _ st q
    obtain ⟨L₂,g₂,m₂,k₂,z⟩ := (reading w x m').ok _ _ q
    -- Where none waits, only `L'` has values.
    obtain rfl : L₂ = L' := funext fun k => propext ⟨fun l => (g₂.new k l).resolve_right (by simp [Waits,still]),g₂.sub k⟩
    refine ⟨e,r,d,L₂,θ',q,still,w,x,m',g',fams,?_⟩
    obtain ⟨yes,_,q',o⟩ := runBind.mp o
    split at o
    · rename_i y; subst y
      have := equalAtSame still q' m₂ (g'.back m' g₂.toLater) (kt.mono w) k₂ (ka.mono w) (by rw [x.act ka]; exact ty)
      rwa [x.act ka,x.act kt] at this
    · exact (((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ => Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).1 _ _ o).2.elim
  · exfalso
    rcases first st q with ⟨_,e⟩ | q'
    · cases e
    exact ((reading w x m').never _ q').2 θ' g' x (R.never _ _ st q')
#print axioms compared
end Surface.Reread
