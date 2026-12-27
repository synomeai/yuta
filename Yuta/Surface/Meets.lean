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

/-- A table-free comparison proof. The binder introduced by eta belongs to
the subderivation only. The natural number is the next binder, not fuel. -/
inductive Comparison (δ : UK3.Names.Bodies) (defs : List (String × Expr))
    (facts : List (Expr × Expr)) : Nat → Expr → Expr → Expr → Prop where
  | direct : look δ defs facts l r = .ok (true,l',r') → Comparison δ defs facts i a l r
  | each : settleIn defs facts a = .ok (.pi k u x t) →
      Comparison δ defs facts (i+1) (UK2.subst [.global (freshName i)] t)
        (.app l (.global (freshName i))) (.app r (.global (freshName i))) →
      Comparison δ defs facts i a l r

/- Waiting entries outside the support of the comparison need no
interpretation. This includes entries inherited from an earlier attempt. -/
section
variable {p : String → Bool}
mutual
private theorem noMention (avoids : ∀ k, L k → p k = false) :
    ∀ {t n}, In L n t → UK3.mentions p t = false
  | .univ _,_,_ | .var _,_,_ => by rw [UK3.mentions]
  | .global _,_,h => by rw [UK3.mentions]; exact avoids _ h
  | .pi ..,_,h | .lam ..,_,h | .sigma ..,_,h | .app ..,_,h => by
    rw [UK3.mentions,noMention avoids h.1,noMention avoids h.2]; rfl
  | .pack ..,_,h | .split ..,_,h => by
    rw [UK3.mentions,noMention avoids h.1,noMention avoids h.2.1,noMention avoids h.2.2]; rfl
  | .fam ..,_,h | .intro ..,_,h => by rw [UK3.mentions]; exact noMentions avoids h
  | .elim ..,_,h => by
    rw [UK3.mentions,noMention avoids h.1,noMentions avoids h.2.1,noMention avoids h.2.2]; rfl
private theorem noMentions (avoids : ∀ k, L k → p k = false) :
    ∀ {xs n}, Ins L n xs → (xs.map (UK3.mentions p)).any id = false
  | [],_,_ => rfl
  | _::_,_,h => Bool.or_eq_false_iff.mpr ⟨noMention avoids h.1,noMentions avoids h.2⟩
end

private theorem openedIn {fs : List (Expr × Expr)}
    (facts : ∀ f ∈ fs, In L 0 f.1 ∧ In L 0 f.2) {r} (h : In L 0 r) (n : Nat) :
    In L 0 (openedAt fs n r) := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih =>
    rw [openedAt]
    dsimp only
    split
    · exact h
    · exact ih (factsIn facts h)
end

inductive Unused (c : Case) (r : Expr) : Prop where
  | empty : c.waiting = [] → Unused c r
  | apart {J : String → Prop} : In J 0 r →
      (∀ f ∈ c.facts, In J 0 f.1 ∧ In J 0 f.2) →
      (∀ k, J k → ¬ Waits c k) → (∀ i, ¬ Waits c (freshName i)) → Unused c r

theorem Unused.more {x r} (h : Unused c r) :
    Unused (c.more x) (.app r (.global (freshName c.next))) := by
  cases h with
  | empty st => exact .empty st
  | @apart J hr fs no fresh =>
    have sub : ∀ k, J k → More J c k := fun _ => .inl
    exact .apart (J := More J c) ⟨hr.mono sub,.inr rfl⟩
      (fun f m => ⟨(fs f m).1.mono sub,(fs f m).2.mono sub⟩)
      (by rintro k (l|rfl); exact no k l; exact fresh _) fresh

theorem Unused.quiet {r} (h : Unused c r) :
    QuietFacts c ∧ UK3.mentions (c.waiting.map (·.name)).contains (opened c r) = false := by
  cases h with
  | empty st => exact ⟨quietFactsOfEmpty st,by rw [st]; exact mentionsNone _⟩
  | @apart J hr fs no fresh =>
    have avoids : ∀ k, J k → (c.waiting.map (·.name)).contains k = false :=
      fun k l => Bool.eq_false_iff.mpr (no k l)
    exact ⟨fun f m => noMention avoids (fs f m).1,
      noMention avoids (openedIn (fun f m => fs f (List.mem_filter.mp m).1) hr 64)⟩

theorem Unused.looks {n l r} (h : Unused c r) :
    (∀ {b d}, equal n l r v c = .ok (b,d) → d = c) ∧
    ∀ {e}, equal n l r v c = .error e → ∃ m, e = .wrong m := by
  cases n with
  | zero => exact ⟨fun q => (by cases q),fun q => by cases q; exact ⟨_,rfl⟩⟩
  | succ n =>
    rw [equalQuietRun h.quiet.1 h.quiet.2]
    split
    · exact ⟨fun q => by cases q; rfl,fun q => by cases q⟩
    · exact ⟨fun q => (by cases q),fun q => by cases q; exact ⟨_,rfl⟩⟩

theorem Unused.looksAt {n a l r e} (still : Unused c r)
    (q : equalAt n a l r v c = .error e) : ∃ m, e = .wrong m :=
  (equalAtError q).elim id (fun p => still.looks.2 p)

theorem Unused.comparison {n a l r} (still : Unused c r)
    (q : equalAt n a l r v c = .ok (true,d)) :
    Comparison v.bodies v.w.defs c.facts c.next a l r := by
  induction n generalizing a l r c d with
  | zero => cases q
  | succ n ih =>
    unfold equalAt at q
    obtain ⟨b,_,p,q⟩ := runBind.mp q
    cases still.looks.1 p
    split at q
    · rename_i e; subst e
      have direct : ∀ {n}, equal n l r v c = .ok (true,c) →
          Comparison v.bodies v.w.defs c.facts c.next a l r := by
        rintro (_|m) ok
        · cases ok
        rw [equalQuietRun still.quiet.1 still.quiet.2] at ok
        split at ok <;> cases ok
        exact .direct ‹_›
      exact direct p
    obtain ⟨a',_,p₁,q₁⟩ := runBind.mp q
    obtain ⟨same,eq⟩ := runSettle p₁
    cases same
    split at q₁
    · rename_i k u x t
      obtain ⟨_,_,p₂,q₂⟩ := runBind.mp q₁
      cases p₂
      obtain ⟨_,q₂⟩ := holdsQuiet (fun q => (still.more (x := x)).looksAt q) q₂
      exact .each eq (ih (c := c.more x) still.more q₂)
    · cases q₁

theorem comparisonOf {n a l r} (still : c.waiting = [])
    (q : equalAt n a l r v c = .ok (true,d)) :
    Comparison v.bodies v.w.defs c.facts c.next a l r :=
  (Unused.empty still).comparison q

theorem Comparison.sound {facts i a l r}
    (h : Comparison v.bodies v.w.defs facts i a l r)
    (hi : i = c.next) (hf : facts = c.facts)
    (m : Made L v c) (g : Good L θ s v c) (kl : In L 0 l) (kr : In L 0 r) (ka : In L 0 a)
    (ty : Ty s.fams (θ.act a)) : Meets s (θ.act a) (θ.act l) (θ.act r) := by
  induction h generalizing c θ L with
  | direct p => subst facts; exact .same (lookSame g.fits p)
  | @each a k u x t i l r p _ ih =>
    subst i facts
    have e := settleSame g.fits.names.closed g.fits.defs g.facts p
    have ka' := settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts p ka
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
    have := ih (c := c.more x) rfl rfl m' g' ⟨kl.mono sub,.inr rfl⟩ ⟨kr.mono sub,.inr rfl⟩
      (liveSub (seen := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩) (by rw [eB]; exact ty'.ofPi.2 _ j)
    rw [eB] at this
    simp only [SigMap.act,setHere] at this
    rwa [x'.act kl,x'.act kr] at this

theorem equalAtSame : ∀ {n a l r c L θ d}, c.waiting = [] → equalAt n a l r v c = .ok (true,d) → Made L v c → Good L θ s v c → In L 0 l → In L 0 r → In L 0 a →
    Ty s.fams (θ.act a) → Meets s (θ.act a) (θ.act l) (θ.act r)
  := fun {_ _ _ _ _ _ _ _} still ok => (comparisonOf still ok).sound rfl rfl

#print axioms Unused.comparison
#print axioms comparisonOf
#print axioms Comparison.sound
#print axioms holdsRun
#print axioms holdsCovered
#print axioms equalAtError
#print axioms equalAtSame
end Surface.Reread
