import Yuta.Surface.Looks

/-! A comparison at an unknown argument finishes inside its own scope.
    The argument is absent from every request seen by the caller. -/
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
  apply equalQuietRun (quietFactsOfEmpty none)
  rw [none]; exact mentionsNone _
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

/-- The action that holds runs in every branch. -/
def requireTrue (x : R Bool) : R Unit := do
  unless ← x do throw (.wrong "")

/-- No error, including a split request, crosses the boundary of holds. -/
theorem holdsRun (x : R Bool) (v : View) (c : Case) :
    equal.holds x v c = .ok ((everywhere 256 (requireTrue x) v c).isOk,c) := by
  unfold equal.holds
  rw [runCatch]
  have run : (everywhere 256 (requireTrue x) >>= fun _ => pure true : R Bool) v c =
      Except.bind (everywhere 256 (requireTrue x) v c) (fun r => Except.ok (true,r.2)) := rfl
  unfold requireTrue at run
  rw [run]
  unfold requireTrue
  cases p : everywhere 256 (do unless ← x do throw (.wrong "")) v c with
  | error => rfl
  | ok r =>
    obtain ⟨u,d⟩ := r
    cases everywhereRestores p
    rfl

theorem holdsCovered {x : R Bool} (q : equal.holds x v c = .ok (true,d)) :
    d = c ∧ Covered (requireTrue x) v c := by
  rw [holdsRun] at q
  cases p : everywhere 256 (requireTrue x) v c with
  | error => rw [p] at q; cases q
  | ok => rw [p] at q; cases q; exact ⟨rfl,everywhereCovers p⟩

theorem holdsQuiet {x : R Bool} (quiet : ∀ {e}, x v c = .error e → ∃ m, e = .wrong m)
    (q : equal.holds x v c = .ok (true,d)) : ∃ e, x v c = .ok (true,e) := by
  have cov := (holdsCovered q).2
  cases cov with
  | holds p =>
    unfold requireTrue at p
    obtain ⟨b,e,w,r⟩ := runBind.mp p
    cases b
    · cases r
    · exact ⟨e,w⟩
  | never p | opened p =>
    unfold requireTrue at p
    rcases runError p with p | ⟨b,_,_,p⟩
    · obtain ⟨_,h⟩ := quiet p; cases h
    · cases b <;> cases p

/-- The first comparison may ask about an outer value. The retry under
    fresh cannot be the source of a request for a split. -/
theorem equalAtError {n a l r e} (q : equalAt n a l r v c = .error e) :
    (∃ m, e = .wrong m) ∨ equal deep l r v c = .error e := by
  cases n with
  | zero => cases q; exact .inl ⟨_,rfl⟩
  | succ n =>
    unfold equalAt at q
    rcases runError q with q | ⟨b,d,_,q⟩
    · exact .inr q
    split at q
    · cases q
    rcases runError q with q | ⟨a',_,_,q⟩
    · exact .inl ((Quiet.settle _ _ _).2 _ q)
    split at q
    · rcases runError q with q | ⟨_,_,_,q⟩
      · cases q
      rw [holdsRun] at q; cases q
    · cases q

theorem equalAtLooks {n a l r} (still : c.waiting = []) {e}
    (q : equalAt n a l r v c = .error e) : ∃ m, e = .wrong m :=
  (equalAtError q).elim id (fun p => (equalLooks still).2 p)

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

#print axioms holdsRun
#print axioms holdsCovered
#print axioms equalAtError
#print axioms equalAtSame
end Surface.Reread
