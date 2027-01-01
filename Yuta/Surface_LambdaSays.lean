import Yuta.Surface_LambdaMember

namespace Surface.Reread
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Sig Declared)
open Yuta.Admission.Moves (Ty El Shut Ev)

namespace Hints
variable {v : View} {c : Case} {e : Stop}

private theorem mapError {α β} {xs : List α} {f : α → Except Stop β}
    (q : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e := by
  induction xs with
  | nil => cases q
  | cons x xs ih =>
    rw [List.mapM_cons] at q
    cases h : f x with
    | error z => rw [h] at q; cases q; exact ⟨x,.head _,h⟩
    | ok b =>
      rw [h] at q
      cases h' : xs.mapM f with
      | ok => simp [h',bind,Except.bind,pure,Except.pure] at q
      | error z =>
        simp [h',bind,Except.bind] at q
        subst z
        obtain ⟨y,m,r⟩ := ih h'
        exact ⟨y,.tail _ m,r⟩

theorem leavesError {n x args a} (q : leaves n x args a v c = .error e) : FinalStop e := by
  induction n generalizing c with
  | zero =>
    unfold leaves at q
    cases h : x v c with
    | ok => rw [h] at q; cases q
    | error z =>
      rw [h] at q
      cases z <;> cases q <;> first | exact .inl ⟨_,rfl⟩ | exact .inr rfl
  | succ n ih =>
    unfold leaves at q
    cases h : x v c with
    | ok => rw [h] at q; cases q
    | error z =>
      rw [h] at q
      cases z with
      | never => cases q
      | wrong => cases q; exact .inl ⟨_,rfl⟩
      | impossible => cases q; exact .inr rfl
      | open_ u b =>
        dsimp only at q
        cases p : shapes u b v c with
        | error => rw [p] at q; cases q; exact .inl ((shapesLook _ _ _ _).2 _ p)
        | ok y =>
          obtain ⟨ss,d⟩ := y
          rw [p] at q
          let row := fun (shape : R Unit) => match shape v c with
            | .error .impossible => Except.ok []
            | .error e => Except.error e
            | .ok (_,s) => leaves n x args a v {s with next := c.next}
          change (ss.mapM row >>= fun rs => pure rs.flatten) = .error e at q
          cases j : ss.mapM row with
          | ok => rw [j] at q; cases q
          | error =>
            rw [j] at q; cases q
            obtain ⟨y,i,r⟩ := mapError j
            have no : NoRequest y := shapesSatisfy (P := NoRequest)
              (fun _ _ _ _ => (NoRequest.part _).bind fun _ => (NoRequest.part _).bind fun _ => .learn _ _)
              (fun _ _ _ _ => .shapeOf _ _ _ _ _) p y i
            unfold row at r
            split at r
            · cases r
            · rename_i eq; cases r; exact no _ _ _ eq
            · exact ih r

theorem underError {readBody p ps a args} (q : under readBody p ps a args v c = .error e) :
    FinalStop e := by
  induction ps generalizing v c a args with
  | nil =>
    simp only [under] at q
    cases h : leaves 256 (readBody a) args.reverse a v c <;> rw [h] at q <;> cases q
    exact leavesError h
  | cons x xs ih =>
    rw [under] at q
    rcases runError q with err | ⟨_,_,_,q⟩
    · exact .inl ((Quiet.settle _ _ _).2 _ err)
    split at q
    · rcases runError q with err | ⟨_,_,_,q⟩
      · cases err
      exact ih q
    · cases q; exact .inl ⟨_,rfl⟩

theorem verifyError {ls g h} (q : verify ls g h v c = .error e) : FinalStop e := by
  unfold verify at q
  split at q
  · rename_i err
    cases q
    unfold instantiate at err
    split at err
    · split at err
      · cases err; exact .inl ⟨_,rfl⟩
      · split at err <;> cases err; exact .inl ⟨_,rfl⟩
    · cases err; exact .inl ⟨_,rfl⟩
    · cases err; exact .inl ⟨_,rfl⟩
  · split at q <;> cases q; exact .inl ⟨_,rfl⟩

theorem chooseError {ls g h hs} (q : choose (verify ls g) h hs v c = .error e) : FinalStop e := by
  induction hs generalizing h with
  | nil => exact verifyError q
  | cons k ks ih =>
    simp only [choose] at q
    split at q
    · exact ih q
    · exact verifyError q

theorem checkedError {H readBody p ps body a} (q : checked H p ps body a readBody v c = .error e) :
    FinalStop e := by
  unfold checked at q
  dsimp only at q
  split at q
  · cases q; exact .inl ⟨_,rfl⟩
  · split at q
    · rename_i eq; cases q; exact underError eq
    · exact chooseError q

theorem lambdaError {H readBody p ps body a}
    (q : lambda H p ps body a readBody v c = .error e) :
    FinalStop e ∨ ∃ u b d, e = .open_ u b ∧ direct readBody p ps a v c = .error e ∧
      opens (.global (freshName c.next)) u b v c = .ok (true,d) := by
  have use (h : (checked H p ps body a readBody v c).map (fun (u,d) => ((u,a),d)) = .error e) :
      FinalStop e := by
    cases r : checked H p ps body a readBody v c <;> rw [r] at h <;> cases h
    exact checkedError r
  unfold lambda at q
  dsimp only at q
  split at q
  · cases q
  · rename_i u b err
    split at q
    · rename_i d op; cases q; exact .inr ⟨u,b,d,rfl,err,op⟩
    · exact .inl (use q)
    · rename_i op; cases q; exact .inl (.inl ((Quiet.opens _ _ _ _ _).2 _ op))
  · exact .inl (use q)
  · rename_i z _ _ err
    cases z <;> cases q
    · exact .inl (.inl ⟨_,rfl⟩)
    · grind
    · grind
    · exact .inl (.inr rfl)

end Hints
variable {s : Sig} {P : SigMap → Prop} {L : String → Prop} {v : View} {c : Case}
  {readBody : Expr → R Expr} {a t b : Expr}

/-- A request about an old global cannot have obtained its name from
one of the intervening binders, even if its domain is empty. -/
theorem ChecksBody.old (h : ChecksBody s readBody) {p ps name}
    (m : Made L v c) (ka : In L 0 a)
    (old : ∀ n, name = freshName n → n < c.next)
    (q : Hints.direct readBody p ps a v c = .error (.open_ (.global name) b)) :
    L name := by
  induction ps generalizing a v c L with
  | nil =>
    rw [Hints.direct] at q
    obtain ⟨_,_,gr,_,u,_⟩ :=
      (h (P := fun _ => False) m ⟨ka,fun _ k => k.1.elim⟩).opened _ _ q
    exact gr.back name u
  | cons x xs ih =>
    rw [Hints.direct] at q
    rcases runError q with err | ⟨_,_,ok,q⟩
    · obtain ⟨_,e⟩ := (Quiet.settle _ _ _).2 _ err; cases e
    obtain ⟨state,eq⟩ := runSettle ok
    rw [state] at q
    split at q
    · rename_i k mode dom cod
      rcases runError q with err | ⟨_,_,fr,q⟩
      · cases err
      rw [runFresh] at fr; cases fr
      rcases runError q with err | ⟨_,_,_,q⟩
      · have kp := settleIn' (fun k t j => (m.known.defs k t j).2.mono m.plain) m.prepared.scoped eq ka
        have inc : ∀ y, L y → More L c y := fun _ => .inl
        have more := m.more kp.1
        have view : Made (More L c) {v with vars := (x.name,.global (freshName c.next),dom)::v.vars} (c.more dom) := by
          refine more.view rfl rfl ?_
          intro y i
          cases i with
          | head => exact ⟨.inr rfl,kp.1.mono inc⟩
          | tail _ j => exact more.vars _ j
        have z := ih view (In.subst (xs := [.global (freshName c.next)]) (kp.2.mono inc)
          ⟨.inr rfl,trivial⟩) (fun n e => Nat.lt_succ_of_lt (old n e)) err
        exact z.elim id fun e => (Nat.lt_irrefl _ (old _ e)).elim
      · rcases runError q with err | ⟨_,_,_,q⟩ <;> contradiction
    · cases q

theorem ChecksBody.says (D : Declared s) (full : s.holes = [])
    (h : ChecksBody s readBody) (H : Hints) {p ps body}
    (m : Made L v c) (ka : IsTy s (Now s P L v c) L a) :
    AsIs s P L v c a (Hints.lambda H p ps body a readBody) where
  ok := by
    rintro ⟨r,b⟩ d q
    obtain ⟨rfl,rfl,j⟩ := Hints.lambda_sound H q
    have k : In L 0 r := by
      rcases j with ⟨_,run⟩ | ⟨typed,_⟩
      · exact directLive h.live m ka.live run
      · exact typed.1 _ m
    exact ⟨_,.refl _ _,m,⟨k,rfl⟩,fun θ g u =>
      ⟨θ,.refl _ _,g,(h.lambda D full ⟨m,g⟩ H ka.live (ka.mean θ ⟨u,g⟩) q).2.2.2⟩⟩
  never q := by
    rcases Hints.lambdaError q with (⟨_,e⟩|e) | ⟨_,_,_,e,_⟩ <;> cases e
  opened t b q := by
    rcases Hints.lambdaError q with (⟨_,e⟩|e) | ⟨_,_,_,e,ask,op⟩ <;> cases e
    obtain ⟨entry,mem,rfl,_,src,run⟩ := ((Quiet.opens _ _ _ _ _).1 _ _ op).2 rfl
    have kt := h.old m ka.live (m.below entry mem).1 ask
    have kb := settleIn' (fun k t j => (m.known.defs k t j).2.mono m.plain) m.prepared.scoped run
      (m.typed entry mem src kt)
    refine ⟨L,c,.refl _ _,m,kt,kb,fun θ g _ => ⟨θ,.refl _ _,g,?_⟩⟩
    rw [SigMap.act]
    exact (g.typed entry mem src kt).conv (settleSame g.fits.names.closed g.fits.defs g.facts run)

#print axioms ChecksBody.says
end Surface.Reread
