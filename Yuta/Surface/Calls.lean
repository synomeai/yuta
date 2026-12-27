import Yuta.Surface.Looks

/-! Calling a saved function requires a member of its domain.
    The typing of the result alone does not supply such a member. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig)
open OneContext.Moves (El)

variable {s : Sig} {P : SigMap → Prop} {L : String → Prop} {v : View} {c : Case}

/-- `x` gives a member of `g` and says so. -/
abbrev AsIs (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (g : Expr) (x : R (Expr × Expr)) : Prop :=
  Says s P L v c x (fun L r => In L 0 r.1 ∧ r.2 = g) fun θ r => El s.fams (θ.act r.1) (θ.act g)


theorem IsTy.dom {Q b c a t} (cl : Closes Q) (h : IsTy s Q L (.pi b c a t)) : IsTy s Q L a ∧ ∀ x, Is s Q L x a → IsTy s Q L (UK2.subst [x] t) := by
  have w := fun θ q => by have := h.mean θ q; rw [SigMap.act] at this; exact this.ofPi
  exact ⟨⟨h.live.1,fun θ q => (w θ q).1⟩,fun x j => ⟨liveSub (seen := [x]) h.live.2 ⟨j.live,trivial⟩,fun θ q => by
    rw [SigMap.actSub (cl θ q)]; exact (w θ q).2 _ (j.mean θ q)⟩⟩

theorem oneVar {Q x t a} (h : Is s Q L t a) : Vars s Q L [(x,t,a)] := fun _ i => by cases List.mem_singleton.mp i; exact h

/-- The type in the table is the type of the registered external name. -/
theorem waitingIs {f : Waiting} (m : Made L v c) (i : f ∈ c.waiting) :
    Is s (Now s P L v c) L (.global f.name) f.type := by
  obtain ⟨l,_,_,k,_⟩ := m.scope f i
  refine ⟨l,k,fun θ q => ?_⟩
  rw [SigMap.act]
  exact q.2.typed _ (m.reserved.table f i).2 rfl l

/-- Use the induction hypothesis on the remaining parameters in the
    captured view. No assumption about the caller's local variables is needed. -/
theorem readCalled {n : Nat} {f : Waiting} {x k b a t}
    (read : ∀ {P L v c} p ps body g, Made L v c → IsTy s (Now s P L v c) L g →
      AsIs s P L v c g (lambda n p ps body g))
    (m : Made L v c) (i : f ∈ c.waiting)
    (q : settle f.type v c = .ok (.pi k b a t,c))
    (j : Is s (Now s P L v c) L x a) :
    ValueIs s P L v c (UK2.subst [x] t) (called (n+1) f x) := by
  have ty := (waitingIs (s := s) (P := P) m i).ty
  have pi := ty.conv (m.settles q ty.live).2 fun _ p => p.2.settles q
  have out := (pi.dom Now.closes).2 x j
  obtain ⟨_,w,bodies,_,vars⟩ := m.scope f i
  unfold called
  split
  · rename_i arg ps _
    refine (Quiet.settle _).then_ fun r eq => ?_
    cases (Except.ok.inj (((runSettle q).2).symm.trans eq))
    refine Says.bind (A := fun M r => In M 0 r.1 ∧ r.2 = UK2.subst [x] t)
      (B := fun θ r => El s.fams (θ.act r.1) (θ.act (UK2.subst [x] t))) ?_ ?_
    · refine Says.withView (fun _ => f.view) m w bodies vars
        (fun _ g _ => g.captured f i) fun m' => ?_
      have keep : Stays L (Now s P L v c) L (Now s (Now s P L v c) L f.view c) :=
        .of (fun _ h => h) fun _ p => p.1
      exact (oneVar (x := nameOf arg) (j.on keep)).within m' fun _ m'' st =>
        read _ _ _ _ m'' ((out.on keep).on st)
    · exact fun r _ _ _ md ar => .pure md ar.1 fun _ _ p => p.1
  · exact .stop

/-- The direct call case of goesOn, with the argument typing retained. -/
theorem readGoesOn {n : Nat} {f : Waiting} {key x k b a t}
    (read : ∀ {P L v c} p ps body g, Made L v c → IsTy s (Now s P L v c) L g →
      AsIs s P L v c g (lambda n p ps body g))
    (m : Made L v c) (hit : c.waiting.find? (·.name == key) = some f)
    (q : settle f.type v c = .ok (.pi k b a t,c))
    (j : Is s (Now s P L v c) L x a) :
    Says s P L v c (goesOn (n+2) (.app (.global key) x))
      (fun M r => ∀ u, r = some u → In M 0 u)
      (fun η r => ∀ u, r = some u → El s.fams (η.act u) (η.act (UK2.subst [x] t))) := by
  rw [goesOn]
  refine Quiet.get.then_ fun _ e => ?_
  subst e
  rw [hit]
  refine Says.bind (readCalled read m (List.mem_of_find?_eq_some hit) q j)
    fun r M d _ md ar => ?_
  exact .pure md (fun u e => by cases e; exact ar) fun _ _ p u e => by cases e; exact p.1

#print axioms readGoesOn
#print axioms waitingIs
#print axioms readCalled
end Surface.Reread
