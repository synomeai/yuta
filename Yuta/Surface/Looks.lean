import Yuta.Surface.Tables

/-! Steps of the second reading that only look: they change nothing, and stop
only with a message. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open YutaUsage (Mode)
open _root_.Param (Sig Declared Decl)

variable {α β : Type} {x : R α}
abbrev Looks (x : R α) : Prop := Quiet x fun _ _ _ => True
theorem Looks.bind {f : α → R β} (h : Looks x) (k : ∀ r, Looks (f r)) : Looks (x >>= f) := Quiet.bind h fun r => (k r).weaken fun _ _ _ _ _ => trivial
theorem Quiet.looks {A} (h : Quiet x A) : Looks x := h.weaken fun _ _ _ _ => trivial
theorem Looks.pure (r : α) : Looks (pure r : R α) := Quiet.pure fun _ _ => trivial
/-- What it gives is what it gives. -/
theorem Looks.run (h : Looks x) : Quiet x fun v c r => x v c = .ok (r,c) :=
  fun v c => ⟨fun r d q => by obtain ⟨rfl,_⟩ := (h v c).1 r d q; exact ⟨rfl,q⟩,(h v c).2⟩

theorem Looks.forIn {f : α → β → R (ForInStep β)} (h : ∀ a b, Looks (f a b)) : ∀ (xs : List α) b, Looks (forIn xs b f)
  | [],b => by rw [List.forIn_nil]; exact .pure _
  | x::xs,b => by
    rw [List.forIn_cons]
    refine (h x b).bind fun r => ?_
    cases r with
    | done => exact .pure _
    | yield => exact Looks.forIn h xs _
theorem Looks.mapM {f : α → R β} (h : ∀ a, Looks (f a)) : ∀ (xs : List α), Looks (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact .pure _
  | x::xs => by rw [List.mapM_cons]; exact (h x).bind fun _ => (Looks.mapM h xs).bind fun _ => .pure _
theorem Looks.map {f : α → β} (h : Looks x) : Looks (f <$> x) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => .pure _

macro "looks" : tactic => `(tactic| repeat first
  | exact .pure _ | exact .wrong | exact .stop | exact .deep | exact Quiet.pure fun _ _ => trivial
  | exact Quiet.looks .read | exact Quiet.looks .get | exact Quiet.looks (.ofE _) | exact Quiet.looks (.settle _) | assumption
  | refine Looks.bind ?_ fun _ => ?_ | refine Looks.map ?_ | split | (intros; assumption))

theorem typeNamedLooks (x) : Looks (typeNamed x) := by
  unfold typeNamed
  refine .bind (Quiet.looks .read) fun v => .bind (.forIn (fun a b => ?_) _ _) fun _ => ?_
  · looks
  · dsimp only; looks
theorem instNamedLooks (p t) : Looks (instNamed p t) := by unfold instNamed; looks
theorem instNamedIn (p t) : Quiet (instNamed p t) fun v _ i => i ∈ v.w.insts := by
  unfold instNamed
  refine Quiet.read.bind fun v => ?_
  split
  · rename_i e; exact .pure fun _ _ q => q ▸ List.mem_of_find?_eq_some e
  · exact .wrong
theorem refIsInfoLooks (p) : ∀ t, Looks (refIsInfo p t)
  | .pair b c x y => by have := refIsInfoLooks p x; have := refIsInfoLooks p y; unfold refIsInfo; looks
  | .fn .. => by unfold refIsInfo; looks
  | .mk .. => by have := instNamedLooks p; unfold refIsInfo; looks
theorem isInfoLooks : ∀ n e, Looks (isInfo n e)
  | 0,_ => .deep
  | n+1,e => by
    have ih := isInfoLooks n
    unfold isInfo
    split
    · looks
    · refine .bind ?_ fun _ => ?_
      · rename_i a _
        cases a.ty with
        | none => exact .pure _
        | some t => exact ih t
      · exact (ih _).bind fun _ => .pure _
    · looks
    · exact ih _
    · refine .bind (Quiet.looks .read) fun v => ?_
      split
      · exact refIsInfoLooks _ _
      · exact (typeNamedLooks _).bind fun _ => .pure _
    · looks
theorem modeOfLooks (u e l) : Looks (modeOf u e l) := by
  have := isInfoLooks deep e
  unfold modeOf; looks
theorem refOfLooks : ∀ n e, Looks (refOf n e)
  | 0,_ => .deep
  | n+1,e => by
    have ih := refOfLooks n
    have given : ∀ t : Syn, Looks (do
        let some r ← refOf n t | Reread.wrong t.pos "expected a type"
        return r) := fun t => by
      refine .bind (ih t) fun _ => ?_
      looks
    have one : ∀ (a : Param) (rest : Syn), Looks (do
        let given := fun (t : Syn) => do
          let some r ← refOf n t | Reread.wrong t.pos "expected a type"
          return r
        let some t := a.ty | Reread.wrong a.pos "missing type"
        if rest.dependsOn a.name then Reread.wrong a.pos "a type argument depends on a value"
        return (← modeOf a.usage t false,← given t)) := fun a rest => by
      have := modeOfLooks a.usage
      dsimp only
      split
      · split
        · exact .bind .wrong fun _ => (this _ _).bind fun _ => (given _).bind fun _ => .pure _
        · exact (this _ _).bind fun _ => (given _).bind fun _ => .pure _
      · exact .wrong
    unfold refOf
    dsimp only
    split
    · refine .bind (Quiet.looks .read) fun v => ?_
      split
      · looks
      · refine .bind (typeNamedLooks _) fun _ => ?_
        split
        · exact .bind (.mapM given _) fun _ => .pure _
        · looks
    · exact .bind (one _ _) fun _ => .bind (modeOfLooks _ _ _) fun _ => .bind (given _) fun _ => .pure _
    · exact .bind (one _ _) fun _ => .bind (given _) fun _ => .pure _
    · looks
theorem rowOfLooks (a) : Looks (rowOf a) := by unfold rowOf; looks
theorem withinLooks {vars} (h : Looks x) : Looks (Reread.within vars x) := fun v c => h {v with vars := vars ++ v.vars} c
theorem equalityLooks (p a) : Looks (equalityAt p a) := by
  have := rowOfLooks a
  unfold equalityAt; looks
theorem equationLooks (p m a) : Looks (equation p m a) := by unfold equation; looks
theorem anyLooks {α : Type} {f : α → R Bool} (h : ∀ a, Looks (f a)) : ∀ xs : List α, Looks (xs.anyM f)
  | [] => .pure _
  | x::xs => by
    rw [List.anyM]
    refine (h x).bind fun b => ?_
    cases b
    · exact anyLooks h xs
    · exact .pure _
theorem distinctIn : ∀ xs seen, Quiet (distinct xs seen) fun _ _ r => ∀ y ∈ r, y ∈ xs ∨ y ∈ seen
  | [],seen => by unfold distinct; exact .pure fun _ _ _ i => .inr i
  | (t,a)::rest,seen => by
    unfold distinct
    refine Quiet.bind (anyLooks (fun u => ?_) _) fun b => (distinctIn rest _).weaken fun _ _ r w _ y i => ?_
    · exact (Quiet.looks (.settle _)).bind fun _ => (Quiet.looks (.settle _)).bind fun _ => .pure _
    · rcases w y i with i | i
      · exact .inl (.tail _ i)
      · split at i
        · exact .inr i
        · rcases List.mem_append.mp i with i | i
          · exact .inr i
          · cases List.mem_singleton.mp i; exact .inl (.head _)

theorem Looks.allM {f : α → R Bool} (h : ∀ a, Looks (f a)) : ∀ xs : List α, Looks (xs.allM f)
  | [] => .pure _
  | x::xs => by
    rw [List.allM]
    refine (h x).bind fun b => ?_
    cases b
    · exact .pure _
    · exact Looks.allM h xs
theorem Looks.findM? {f : α → R Bool} (h : ∀ a, Looks (f a)) : ∀ xs : List α, Looks (xs.findM? f)
  | [] => .pure _
  | x::xs => by
    rw [List.findM?]
    refine (h x).bind fun b => ?_
    cases b
    · exact Looks.findM? h xs
    · exact .pure _

theorem sameWaitingLooks (p ps b a f) : Looks (sameWaiting p ps b a f) := by
  unfold sameWaiting
  looks
  refine Looks.allM (fun x => ?_) _
  looks

theorem laterError {p ps b a v c e} (q : later p ps b a v c = .error e) :
    ∃ m, e = .wrong m := by
  unfold later at q
  rcases runError q with q | ⟨_,_,r,q⟩
  · cases q
  cases r
  rcases runError q with q | ⟨r,_,_,q⟩
  · exact (Looks.findM? (sameWaitingLooks p ps b a) _ v c).2 _ q
  cases r <;> cases q

open OneContext.Moves (El Shut)
theorem Says.later {s : Sig} {P : SigMap → Prop} {L v c p ps b a}
    (m : Made L v c) (ka : In L 0 a)
    (value : ∀ θ, Good L θ s v c → P θ → ∃ u, Shut u ∧ El s.fams u (θ.act a)) :
    Says s P L v c (Reread.later p ps b a) (fun L r => In L 0 r.1 ∧ r.2 = a)
      fun θ r => El s.fams (θ.act r.1) (θ.act a) where
  ok r d q := by
    rcases laterRun q with ⟨rfl,f,i,hit,rfl⟩ | ⟨rfl,rfl⟩
    · have live := (m.scope f i).1
      refine ⟨L,.refl _ _,m,⟨live,rfl⟩,fun θ g _ => ⟨θ,.refl _ _,g,?_⟩⟩
      have j := g.typed _ (m.reserved.table f i).2 rfl live
      change El _ (θ.act (.global f.name)) (θ.act a)
      rw [SigMap.act]
      exact j.conv (((WaitingProof.sameWaitingSpec hit).2 rfl).type.agree g.fits)
    · obtain ⟨gr,md⟩ := m.register (p := p) (ps := ps) (b := b) ka
      refine ⟨_,gr,md,⟨.inr rfl,rfl⟩,fun θ g h => ?_⟩
      obtain ⟨u,sh,j⟩ := value θ g h
      obtain ⟨η,e,gd,_,i⟩ := g.register (p := p) (ps := ps) (b := b) m ka sh j
      exact ⟨η,e,gd,i⟩
  opened _ _ _ q := by obtain ⟨_,e⟩ := laterError q; cases e
  never _ q := by obtain ⟨_,e⟩ := laterError q; cases e

#print axioms sameWaitingLooks
#print axioms Says.later

/- A shape either succeeds, fails, or is impossible. Only the action
   inside everywhere may ask to open a value or report an absurd branch. -/
private def FinalStop (e : Stop) : Prop := (∃ m, e = .wrong m) ∨ e = .impossible
private def NoRequest (x : R α) : Prop := ∀ v c e, x v c = .error e → FinalStop e

private theorem NoRequest.pure (r : α) : NoRequest (pure r : R α) := fun _ _ _ q => by cases q
private theorem NoRequest.bind {f : α → R β} (h : NoRequest x) (k : ∀ a, NoRequest (f a)) :
    NoRequest (x >>= f) := fun v c e q => by
  rcases runError q with q | ⟨a,d,_,q⟩
  · exact h v c e q
  · exact k a v d e q
private theorem NoRequest.stop : NoRequest (throw .impossible : R α) := fun _ _ _ q => by cases q; exact .inr rfl
private theorem NoRequest.settle (t) : NoRequest (settle t) := fun v c _ q => .inl ((Quiet.settle _ v c).2 _ q)
private theorem NoRequest.learn (a b) : NoRequest (learn a b) := fun _ _ _ q => by cases q
private theorem NoRequest.part (a) : NoRequest (part a) := fun _ _ _ q => by cases q
private theorem NoRequest.allM {α} {f : α → R Bool} (h : ∀ x, NoRequest (f x)) : ∀ xs : List α, NoRequest (xs.allM f)
  | [] => .pure _
  | x::xs => by rw [List.allM]; exact (h x).bind fun b => by cases b; exact .pure _; exact NoRequest.allM h xs
private theorem NoRequest.agree : ∀ n a b, NoRequest (agree n a b)
  | 0,_,_ => fun _ _ _ q => by cases q; exact .inl ⟨_,rfl⟩
  | n+1,a,b => by
    unfold Reread.agree
    refine (NoRequest.settle _).bind fun a => (NoRequest.settle _).bind fun b => ?_
    split
    · exact .pure _
    · split
      · split
        · exact .pure _
        · exact .allM (fun x => NoRequest.agree n _ _) _
      · exact NoRequest.bind (.learn _ _) fun _ => .pure _
      · exact NoRequest.bind (.learn _ _) fun _ => .pure _
private theorem NoRequest.partsOf (k) : ∀ fs seen, NoRequest (partsOf k fs seen)
  | [],_ => .pure _
  | _::fs,_ => (NoRequest.part _).bind fun _ => NoRequest.partsOf k fs _
private theorem NoRequest.shapeOf (t k ix row j) : NoRequest (shapeOf t k ix row j) := (NoRequest.partsOf _ _ _).bind fun _ => (NoRequest.allM (fun _ => .agree _ _ _) _).bind fun b => by
  split
  · exact .learn _ _
  · exact .stop

private theorem shapesLook (t a) : Looks (shapes t a) := by
  unfold shapes
  looks

private theorem allFinal {f : α → Except Stop Unit} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∀ e, f x = .error e → FinalStop e) →
      ∀ e, xs.forM f = .error e → FinalStop e
  | [],_,_,q => by cases q
  | x::xs,h,e,q => by
    change (f x >>= fun _ => xs.forM f) = _ at q
    cases p : f x with
    | error e' => rw [p] at q; cases q; exact h x (.head _) _ p
    | ok r => rw [p] at q; exact allFinal (xs := xs) (fun y i => h y (.tail _ i)) e q

private theorem everywhereFinal (x : R Unit) : ∀ n, NoRequest (everywhere n x) := by
  intro n
  induction n with
  | zero =>
    intro v c e q
    unfold everywhere at q
    split at q <;> cases q <;> first | exact .inl ⟨_,rfl⟩ | exact .inr rfl
  | succ n ih =>
    intro v c e q
    unfold everywhere at q
    split at q
    · cases q
    · cases q
    · cases q; exact .inl ⟨_,rfl⟩
    · cases q; exact .inr rfl
    rename_i t a ws _
    dsimp only at q
    cases p : shapes t a v (c.keep ws) with
    | error e' =>
      rw [p] at q; cases q
      exact .inl ((shapesLook _ _ _ _).2 _ p)
    | ok y =>
      obtain ⟨ss,d⟩ := y
      rw [p] at q
      let f := fun (shape : R Unit) => (match shape v (c.keep ws) with
        | .error .impossible => return
        | .error s => throw s
        | .ok (_,s) => do let _ ← everywhere n x v {s with next := c.next} : Except Stop Unit)
      change (ss.forM f >>= fun _ => pure ((),c)) = .error e at q
      cases r : ss.forM f with
      | ok => rw [r] at q; cases q
      | error e' =>
        rw [r] at q; cases q
        refine allFinal ?_ _ r
        intro y i e q
        have no : NoRequest y := shapesSatisfy (P := NoRequest)
          (fun _ _ _ _ => (NoRequest.part _).bind fun _ => (NoRequest.part _).bind fun _ => .learn _ _)
          (fun _ _ _ _ => .shapeOf _ _ _ _ _) p y i
        unfold f at q
        split at q
        · cases q
        · rename_i stop _ eq; cases q; exact no _ _ _ eq
        · rename_i s _
          cases a : everywhere n x v {s with next := c.next} with
          | ok => rw [a] at q; cases q
          | error => rw [a] at q; cases q; exact ih _ _ _ a

theorem everywhereError {x : R Unit} {n v c e} (q : everywhere n x v c = .error e) :
    (∃ m, e = .wrong m) ∨ e = .impossible :=
  everywhereFinal x n v c e q

private theorem finalState {x : Except Stop Unit} {r : Unit} {c d : Case}
    (q : (x >>= fun _ => pure ((),c)) = .ok (r,d)) : d = c := by
  cases x <;> cases q
  rfl
theorem everywhereRestores {x : R Unit} {n v c r d} (q : everywhere n x v c = .ok (r,d)) : d = c := by
  unfold everywhere at q
  split at q
  · cases q; rfl
  · cases q; rfl
  · cases q
  · cases q
  · rename_i t a ws _
    cases n with
    | zero => cases q
    | succ n =>
      dsimp only at q
      cases p : shapes t a v (c.keep ws) with
      | error e => rw [p] at q; cases q
      | ok y =>
        obtain ⟨ss,e⟩ := y
        rw [p] at q
        exact finalState (x := ss.forM (m := Except Stop) (fun shape => match shape v (c.keep ws) with
          | .error .impossible => return
          | .error s => throw s
          | .ok (_,s) => do let _ ← everywhere n x v {s with next := c.next})) q

theorem Says.everywhere {s : Sig} {P : SigMap → Prop} {L v c n} {x : R Unit} {y : R α} {A B}
    (h : Covered x v c → Says s P L v c y A B) :
    Says s P L v c (do everywhere n x; y) A B where
  ok _ _ q := by
    obtain ⟨_,_,p,q⟩ := runBind.mp q
    cases everywhereRestores p
    exact (h (everywhereCovers p)).ok _ _ q
  opened _ _ _ q := by
    rcases runError q with q | ⟨_,_,p,q⟩
    · rcases everywhereFinal x n v c _ q with ⟨_,e⟩|e <;> cases e
    cases everywhereRestores p
    exact (h (everywhereCovers p)).opened _ _ _ q
  never _ q := by
    rcases runError q with q | ⟨_,_,p,q⟩
    · rcases everywhereFinal x n v c _ q with ⟨_,e⟩|e <;> cases e
    cases everywhereRestores p
    exact (h (everywhereCovers p)).never _ q

#print axioms Says.everywhere

/-- A branch for the supplied interpretation, including its retained table.
    The impossible alternative in Covered.withTable is ruled out by Says. -/
theorem Covered.says {s : Sig} {L : String → Prop} {θ : SigMap} {v : View} {c : Case}
    {x : R Unit} {A : (String → Prop) → Unit → Prop} {B : SigMap → Unit → Prop}
    {T : List Waiting → Prop} (D : Declared s) (full : s.holes = [])
    (cover : Covered x v c) (m : Made L v c) (g : Good L θ s v c) (start : T c.waiting)
    (steps : ∀ {M e}, T e.waiting → (∀ k, L k → M k) → Made M v e →
      Says s (Ext L θ) M v e x A B)
    (stable : ∀ {e d}, T e.waiting → Later e d → T d.waiting) :
    ∃ e d M η, T e.waiting ∧ T d.waiting ∧ e.env.families = c.env.families ∧
      x v e = .ok ((),d) ∧ (∀ k, L k → M k) ∧ Ext L θ η ∧
      Made M v d ∧ Good M η s v d ∧ A M () ∧ B η () := by
  obtain ⟨e,L',θ',⟨tab,fams⟩,sub,ext,me,ge,out⟩ :=
    cover.withTable D full start (Says.interpretsOpen steps stable) m g
  have h := steps tab sub me
  rcases out with ⟨⟨u,d⟩,q⟩ | ⟨ws,q⟩
  · obtain ⟨M,gr,md,ar,run⟩ := h.ok u d q
    obtain ⟨η,ex,gd,b⟩ := run θ' ge ext
    exact ⟨e,d,M,η,tab,stable tab gr.toLater,fams,q,fun k i => gr.sub k (sub k i),
      ext.trans ex sub,md,gd,ar,b⟩
  · exact (h.never _ q θ' ge ext).elim

#print axioms Covered.says
end Surface.Reread
