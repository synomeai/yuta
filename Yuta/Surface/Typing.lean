import Yuta.Surface.Reads

/-! **The second reading gives members of types.** Whatever closed members of
their types the unknown constants are, a type that is read has a meaning, and a
term that is read is a member of the type that is read with it. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open YutaUsage (Mode)
open _root_.Param (Sig Declared Decl)
open OneContext.Many (erase)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)

variable {s : Sig} {P : SigMap → Prop} {L : String → Prop} {v : View} {c : Case}

variable (D : Declared s) (full : s.holes = []) {n : Nat} (h : Unrestricted s n)

theorem Stays.refl (L Q) : Stays L Q L Q := .of (fun _ h => h) fun _ h => h

/-- A body below a binder: its constant is a member of `a`. -/
theorem freshIs {a : Expr} (m : Made L v c) (k : IsTy s (Now s P L v c) L a) :
    Stays L (Now s P L v c) (More L c) (Now s (Bound s P L v c a) (More L c) v (c.more a)) ∧
      Is s (Now s (Bound s P L v c a) (More L c) v (c.more a)) (More L c) (.global (freshName c.next)) a := by
  refine ⟨⟨fun _ => .inl,?_⟩,.inr rfl,k.live.mono fun _ => .inl,?_⟩
  · rintro _ ⟨⟨θ,u,p,g,_,_,rfl⟩,_⟩; exact ⟨θ,⟨p,g⟩,extSet m θ u⟩
  · rintro _ ⟨⟨θ,u,p,g,_,j,rfl⟩,_⟩
    rw [(extSet m θ u).act k.live,SigMap.act,setHere]; exact j

theorem readCheck {e a} (h : Reads s n) (m : Ready s P L v c) (k : IsTy s (Now s P L v c) L a) : ValueIs s P L v c a (check (n+1) e a) := by
  unfold check
  refine TermIs.next (h.term e _ m k.want) fun t b L' P' d m' g j => ?_
  dsimp only
  split
  · rename_i e; cases eq_of_beq e; exact j.value m'
  · refine sameSettled m' j.type (k.live.mono g.sub) fun e => ?_
    exact (j.conv (k.live.mono g.sub) e).value m'

include h in
theorem readIndices {p} : ∀ {as xs done P L v c}, Made L v c → IsTele s (Now s P L v c) L done.reverse (as.map Binder.index) →
    Says s P L v c (indices (n+1) p as xs done) (fun L r => Ins L 0 r)
      fun θ r => ∃ more : List Expr, r = done ++ more ∧ Vals s.fams (done.reverse.map θ.act) ((as.map Binder.index).map θ.binder) (more.map θ.act) := by
  intro as xs done P L v c m t
  unfold indices
  split
  · exact .pure m (by simpa using t.live.reverse) fun _ _ _ => ⟨[],by simp,trivial⟩
  · rename_i a as x xs
    have k := t.head Now.closes
    refine ValueIs.next (h.check x _ m k) k.live fun r L' P' d m' g j => ?_
    have t' := t.on g
    have t' := t'.tail Now.closes j
    refine (h.indices p as xs (done ++ [r]) m' trivial (by simpa using t')).weaken (fun _ _ p => p) (fun _ _ _ _ a => a) ?_
    rintro L₂ d₂ θ θ' r' g₂ p₂ ext g₃ _ ⟨more,rfl,w⟩
    refine ⟨r::more,by simp,?_,by simpa using w⟩
    have := j.mean θ ⟨p₂,g₂⟩
    rw [SigMap.actSub (Now.closes θ ⟨p₂,g₂⟩),← ext.act j.live] at this
    rw [ext.acts t'.live.2]
    have e := ext.tele ((t.on g).tele)
    simp only [List.map_cons,List.cons.injEq] at e
    rw [e.1]; exact this
  · exact .wrong
  · exact .wrong

theorem readType {e} (h : Reads s n) (m : Ready s P L v c) : TypeIs s P L v c (type (n+1) e) := by
  have h := h.written (P := P) e m
  unfold type
  refine ⟨fun r d q => ?_,fun t a ws q => ?_,fun ws q => ?_⟩
  all_goals rw [runCatch] at q
  · split at q
    · rename_i r' q'; cases q; exact h.ok _ _ q'
    · split at q <;> cases q
  · split at q
    · cases q
    · rename_i e q'
      split at q
      · cases q
      · cases q; exact h.opened _ _ _ q'
  · split at q
    · cases q
    · rename_i e q'
      split at q
      · cases q
      · rename_i ne; cases q; exact (ne _ rfl).elim

section
variable {a r : Expr} {d : Case} {L' : String → Prop} (ka : IsTy s (Now s P L v c) L a) (hL : ∀ k, L' k → More L c k ∨ Waits d k) (kr : In L' 0 r)
  (w : UK3.mentions (fun k => (d.waiting.map (·.name)).contains k) r = false)
/-- The body of a binder, as a term below it. -/
abbrev under (c : Case) (r : Expr) : Expr := replace (.global (freshName c.next)) (.var 0) 0 (UK2.lift 1 r)
abbrev Below (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (a : Expr) (B : SigMap → Prop) (θ : SigMap) : Prop :=
  P θ ∧ Good L θ s v c ∧ Body s L c a B θ
theorem Below.stays {B : SigMap → Prop} : Stays L (Now s P L v c) L (Now s (Below s P L v c a B) L v d) := .of (fun _ h => h) fun _ q => ⟨q.1.1,q.1.2.1⟩
include ka hL kr w
theorem boundPiAt {out : Case} {k b} : IsTy s (Now s (Below s P L v c a fun θ' => Ty s.fams (θ'.act r)) L v out) L (.pi k b a (under c r)) :=
  have ⟨_,l,e⟩ := boundTerm hL kr w
  ⟨⟨ka.live,l⟩,fun θ ⟨⟨p,g,body⟩,_⟩ => by
    rw [SigMap.act]
    refine Ty.pi (ka.mean θ ⟨p,g⟩) fun u sh j => ?_
    obtain ⟨θ',x,_,t⟩ := body u sh j
    rw [e θ θ' u g.right.names.closed sh x]; exact t⟩
theorem boundPi {k b} : IsTy s (Now s (Below s P L v c a fun θ' => Ty s.fams (θ'.act r)) L v d) L (.pi k b a (under c r)) := boundPiAt ka hL kr w
theorem boundSigmaAt {out : Case} {k b} : IsTy s (Now s (Below s P L v c a fun θ' => Ty s.fams (θ'.act r)) L v out) L (.sigma k b a (under c r)) :=
  have ⟨_,l,e⟩ := boundTerm hL kr w
  ⟨⟨ka.live,l⟩,fun θ ⟨⟨p,g,body⟩,_⟩ => by
    rw [SigMap.act]
    refine Ty.sigma (ka.mean θ ⟨p,g⟩) fun u sh j => ?_
    obtain ⟨θ',x,_,t⟩ := body u sh j
    rw [e θ θ' u g.right.names.closed sh x]; exact t⟩
theorem boundSigma {k b} : IsTy s (Now s (Below s P L v c a fun θ' => Ty s.fams (θ'.act r)) L v d) L (.sigma k b a (under c r)) := boundSigmaAt ka hL kr w
end


include h in
theorem readParams {ps law once seen} {out : List Expr → R Expr} (m : Made L v c) (ho : ∀ {P L v c} seen, Made L v c → TypeIs s P L v c (out seen)) :
    TypeIs s P L v c (params (n+1) ps law once out seen) := by
  unfold params
  split
  · exact ho seen m
  · rename_i a ps
    split
    · rename_i t _
      refine TypeIs.next (h.type t m) fun x L₁ P₁ d₁ m g k => ?_
      refine Quiet.then_ (modeOfLooks _ _ _) fun mode _ => ?_
      refine Says.below (A := fun L r => In L 0 r) (B := fun θ r => Ty s.fams (θ.act r)) m k.live (fun m₂ => ?_) fun r L' d md hL kr clear => ?_
      · exact (oneVar (freshIs m k).2).within m₂ fun P₃ m₃ _ => h.params _ _ _ _ _ m₃ ho
      · exact (Quiet.bindIn _ r).then_ fun t' ⟨_,e⟩ => by subst e; exact (boundPiAt k hL kr clear).done md
    · exact .wrong

theorem plugLift (x t : Expr) : UK2.subst [x] (UK2.lift 1 t) = t := by
  have := snocLift (plug []) x t
  rwa [plugSnoc,runPlug,runPlug,runEmpty] at this
theorem flatPi {Q a b k m} (cl : Closes Q) (ka : IsTy s Q L a) (kb : IsTy s Q L b) : IsTy s Q L (.pi k m a (UK2.lift 1 b)) :=
  ⟨⟨ka.live,by simpa using kb.live.lift 1⟩,fun θ q => by
    rw [SigMap.act]
    exact Ty.pi (ka.mean θ q) fun u _ _ => by rw [SigMap.actLift (cl θ q),plugLift]; exact kb.mean θ q⟩
theorem flatSigma {Q a b k m} (cl : Closes Q) (ka : IsTy s Q L a) (kb : IsTy s Q L b) : IsTy s Q L (.sigma k m a (UK2.lift 1 b)) :=
  ⟨⟨ka.live,by simpa using kb.live.lift 1⟩,fun θ q => by
    rw [SigMap.act]
    exact Ty.sigma (ka.mean θ q) fun u _ _ => by rw [SigMap.actLift (cl θ q),plugLift]; exact kb.mean θ q⟩

include D full h in
theorem readFamily {p r xs} (m : Made L v c) : TypeIs s P L v c (family_ (n+1) p r xs) := by
  unfold family_
  split
  · exact .wrong
  split
  · exact TypeIs.next (h.family_ _ _ _ m) fun a L₁ P₁ d₁ m₁ g₁ ka => TypeIs.next (h.family_ _ _ _ m₁) fun b L₂ P₂ d₂ m₂ g₂ kb =>
      (flatSigma Now.closes (ka.on g₂) kb).done m₂
  · exact TypeIs.next (h.family_ _ _ _ m) fun a L₁ P₁ d₁ m₁ g₁ ka => TypeIs.next (h.family_ _ _ _ m₁) fun b L₂ P₂ d₂ m₂ g₂ kb =>
      (flatPi Now.closes (ka.on g₂) kb).done m₂
  · refine Quiet.then_ (instNamedIn _ _) fun i mi => ?_
    refine Quiet.then_ .get fun c' e => ?_
    subst e
    refine Quiet.then_ (.ofE _) fun f qf => ?_
    obtain ⟨b,at_⟩ := familyOf qf
    obtain ⟨vals,tele⟩ := instVals D full (P := P) m mi at_
    refine Says.bind (h.indices p _ xs _ m trivial tele) fun r L' d g m' kr => ?_
    refine Says.pure m' kr fun θ g' ⟨⟨more,e,w⟩,θ₀,p₀,g₀,ext⟩ => ?_
    subst e
    -- The indices are values where they were read.
    have q : Now s P L v c' θ₀ := ⟨p₀,g₀⟩
    obtain ⟨G,S⟩ := g₀.right.tables i.family b f at_
    rw [actFam,ext.fam]
    refine Ty.famFrom D full S.found S.front (Vals.retype ?_ S.indices.symm)
    have a := vals.mean θ₀ q
    rw [← List.take_append_drop i.sort.length f.indices,List.map_append,List.map_append,List.map_append,ext.acts vals.live]
    refine a.append ?_
    have e := ext.tele tele.tele
    rw [e,ext.acts tele.live] at w
    simpa using w

/-- Two values of one type. -/
abbrev PairIs (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R (Expr × Expr × Expr)) : Prop :=
  Says s P L v c x (fun L r => In L 0 r.1 ∧ In L 0 r.2.1 ∧ In L 0 r.2.2) fun θ r => El s.fams (θ.act r.1) (θ.act r.2.2) ∧ El s.fams (θ.act r.2.1) (θ.act r.2.2)

theorem Says.orElse {α} {x y : R α} {A : (String → Prop) → α → Prop} {B : SigMap → α → Prop} (h : Says s P L v c x A B) (k : Says s P L v c y A B) :
    Says s P L v c (Reread.orElse x y) A B := by
  have run : Reread.orElse x y v c = match x v c with | .error (.wrong _) => y v c | r => r := by
    unfold Reread.orElse
    rw [runCatch]
    rcases x v c with (_ | _ | _ | _) | _ <;> rfl
  refine ⟨fun r d q => ?_,fun t a ws q => ?_,fun ws q => ?_⟩
  all_goals
    rw [run] at q
    split at q
  · exact k.ok _ _ q
  · exact h.ok _ _ q
  · exact k.opened _ _ _ q
  · exact h.opened _ _ _ q
  · exact k.never _ q
  · exact h.never _ q

include D full h in
theorem readWritten {e} (m : Made L v c) : TypeIs s P L v c (written (n+1) e) := by
  unfold written
  split
  · rename_i p a b
    have one : ∀ {a b} (f : Expr → Expr → Expr → Expr × Expr × Expr), (∀ x y t, f x y t = (x,y,t) ∨ f x y t = (y,x,t)) →
        PairIs s P L v c (term n a none >>= fun (x,t) => check n b t >>= fun y => pure (f x y t)) := fun {a b} f hf =>
      TermIs.next (h.term a none m .none) fun x t L₁ P₁ d₁ m₁ g₁ j => ValueIs.next (h.check b t m₁ j.ty) j.type fun y L₂ P₂ d₂ m₂ g₂ k => by
        have j := j.on g₂
        rcases hf x y t with e | e <;> rw [e]
        · exact .pure m₂ ⟨j.live,k.live,j.type⟩ fun θ g p => ⟨j.mean θ ⟨p,g⟩,k.mean θ ⟨p,g⟩⟩
        · exact .pure m₂ ⟨k.live,j.live,j.type⟩ fun θ g p => ⟨k.mean θ ⟨p,g⟩,j.mean θ ⟨p,g⟩⟩
    refine Says.next ((one (a := a) (b := b) (fun x y t => (x,y,t)) fun _ _ _ => .inl rfl).orElse (one (a := b) (b := a) (fun x y t => (y,x,t)) fun _ _ _ => .inr rfl))
      fun ⟨x,y,t⟩ L₁ P₁ d₁ m₁ g₁ a b => ?_
    have jx : Is s (Now s P₁ L₁ v d₁) L₁ x t := ⟨a.1,a.2.2,fun θ q => (b θ q).1⟩
    have jy : Is s (Now s P₁ L₁ v d₁) L₁ y t := ⟨a.2.1,a.2.2,fun θ q => (b θ q).2⟩
    refine jx.ty.settle m₁ fun t' kt e => ?_
    refine Quiet.then_ (equalityLooks _ _).run fun ⟨k,ix⟩ q => ?_
    obtain ⟨_,_,_,w⟩ := equalityIs D full m₁ kt q
    exact (w x y (jx.conv kt.live e) (jy.conv kt.live e)).done m₁
  · refine Quiet.then_ .read fun v' e => ?_
    exact h.params _ _ _ _ _ m fun _ m => h.type _ m
  · rename_i p a t
    split
    · rename_i b _
      refine TypeIs.next (h.type b m) fun x L₁ P₁ d₁ m₁ g k => ?_
      refine Quiet.then_ (modeOfLooks _ _ _) fun mode _ => ?_
      refine Says.below (A := fun L r => In L 0 r) (B := fun θ r => Ty s.fams (θ.act r)) m₁ k.live (fun m₂ => ?_) fun r L' d md hL kr clear => ?_
      · exact (oneVar (freshIs m₁ k).2).within m₂ fun P₃ m₃ _ => h.type _ m₃
      · refine (withinLooks (modeOfLooks _ _ _)).then_ fun mode' _ => ?_
        exact (Quiet.bindIn _ r).then_ fun t' ⟨_,e⟩ => by subst e; exact (boundSigmaAt k hL kr clear).done md
    · exact .wrong
  · refine Quiet.then_ (refOfLooks _ _) fun r _ => ?_
    split
    · exact h.family_ _ _ _ m
    · exact .wrong
  · refine Quiet.then_ (refOfLooks _ _) fun r _ => ?_
    split
    · exact h.family_ _ _ _ m
    · exact .wrong
  · exact .wrong

/-! ### Values -/

theorem Is.parts {Q S x y b c a t} (cl : Closes Q) (h : Is s Q L (.pack S x y) (.sigma b c a t)) : Is s Q L x a ∧ Is s Q L y (UK2.subst [x] t) := by
  have w := fun θ q => by have := h.mean θ q; rw [SigMap.act,SigMap.act] at this; exact this.parts
  exact ⟨⟨h.live.2.1,h.type.1,fun θ q => (w θ q).1⟩,⟨h.live.2.2,liveSub (seen := [x]) h.type.2 ⟨h.live.2.1,trivial⟩,fun θ q => by
    rw [SigMap.actSub (cl θ q)]; exact (w θ q).2⟩⟩
theorem Is.pack {Q S x y b c a t} (cl : Closes Q) (g : IsTy s Q L (.sigma b c a t)) (kS : In L 0 S) (h : Is s Q L x a) (k : Is s Q L y (UK2.subst [x] t)) :
    Is s Q L (.pack S x y) (.sigma b c a t) :=
  ⟨⟨kS,h.live,k.live⟩,g.live,fun θ q => by
    have := g.mean θ q
    rw [SigMap.act] at this
    have k := k.mean θ q
    rw [SigMap.actSub (cl θ q)] at k
    rw [SigMap.act,SigMap.act]; exact El.pack this (h.mean θ q) k⟩
theorem IsTy.parts {Q b c a t} (cl : Closes Q) (h : IsTy s Q L (.sigma b c a t)) : IsTy s Q L a ∧ ∀ x, Is s Q L x a → IsTy s Q L (UK2.subst [x] t) := by
  have w := fun θ q => by have := h.mean θ q; rw [SigMap.act] at this; exact this.ofSigma
  exact ⟨⟨h.live.1,fun θ q => (w θ q).1⟩,fun x j => ⟨liveSub (seen := [x]) h.live.2 ⟨j.live,trivial⟩,fun θ q => by
    rw [SigMap.actSub (cl θ q)]; exact (w θ q).2 _ (j.mean θ q)⟩⟩

include h in
theorem readFields {k fs xs seen} (m : Made L v c) (len : fs.length = xs.length) (t : IsTele s (Now s P L v c) L seen (fs.map (Field.binding k))) :
    Says s P L v c (fields (n+1) k fs xs seen) (fun L r => Ins L 0 r ∧ r.length = seen.length+fs.length)
      fun θ r => ∃ more : List Expr, r = more.reverse ++ seen ∧ Vals s.fams (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map θ.act) := by
  unfold fields
  split
  · rename_i f fs x xs
    have kt := t.head Now.closes
    refine ValueIs.next (h.check x _ m kt) kt.live fun r L' P' d m' g j => ?_
    have t' := (t.on g).tail Now.closes j
    refine (h.fields k fs xs (r::seen) m' trivial (by simpa using len) t').weaken (fun _ _ p => p) (fun _ _ _ _ a => ⟨a.1,by have := a.2; simp only [List.length_cons] at this ⊢; omega⟩) ?_
    rintro L₂ d₂ θ θ' r' g₂ p₂ ext g₃ _ ⟨more,rfl,w⟩
    refine ⟨r::more,by simp,?_,by simpa using w⟩
    have := j.mean θ ⟨p₂,g₂⟩
    rw [SigMap.actSub (Now.closes θ ⟨p₂,g₂⟩),← ext.act j.live] at this
    rw [ext.acts t'.live.2]
    have e := ext.tele ((t.on g).tele)
    simp only [List.map_cons,List.cons.injEq] at e
    rw [e.1]; exact this
  · rename_i no
    cases fs with
    | nil => exact .pure m ⟨t.live,rfl⟩ fun _ _ _ => ⟨[],by simp,trivial⟩
    | cons f fs => cases xs with
      | nil => cases len
      | cons x xs => exact (no _ _ _ _ rfl rfl).elim

theorem instAt {v : View} {k ix i} (h : v.w.instOf k ix = some i) : i ∈ v.w.insts ∧ i.family = k := by
  have mem := List.mem_of_find?_eq_some h
  have here := List.find?_some h
  simp only [Bool.and_eq_true,beq_iff_eq] at here
  exact ⟨mem,here.1⟩
theorem tagShown (m : Made L v c) {i : Inst} (mi : i ∈ v.w.insts) {p r} (h : i.ctors.find? p = some r) : ¬ Hidden v i.family :=
  instShown m mi fun e => by rw [e] at h; cases h

theorem varsPure {vars} (m : Made L v c) (h : Vars s (Now s P L v c) L vars) : VarsIs s P L v c (pure (some vars)) :=
  Says.pure m (fun _ e => by cases e; exact fun x i => ⟨(h x i).live,(h x i).type⟩) fun θ g p _ e => by cases e; exact fun x i => (h x i).mean θ ⟨p,g⟩
theorem varsNone (m : Made L v c) : VarsIs s P L v c (pure Option.none) :=
  Says.pure m (fun _ e => by cases e) fun _ _ _ _ e => by cases e
theorem VarsIs.next {β : Type} {x : R (Option (List (String × Expr × Expr)))} {f : Option (List (String × Expr × Expr)) → R β} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
    (h : VarsIs s P L v c x)
    (none_ : ∀ L' P' d, Made L' v d → Stays L (Now s P L v c) L' (Now s P' L' v d) → Says s P' L' v d (f Option.none) A' B')
    (some_ : ∀ vars L' P' d, Made L' v d → Stays L (Now s P L v c) L' (Now s P' L' v d) → Vars s (Now s P' L' v d) L' vars → Says s P' L' v d (f (some vars)) A' B') :
    Says s P L v c (x >>= f) A' B' :=
  Says.next h fun r L' P' d m g a b => by
    cases r with
    | none => exact none_ L' P' d m g
    | some vars => exact some_ vars L' P' d m g fun x i => ⟨(a _ rfl x i).1,(a _ rfl x i).2,fun θ q => b θ q _ rfl x i⟩
theorem Vars.append {Q xs ys} (h : Vars s Q L xs) (k : Vars s Q L ys) : Vars s Q L (xs ++ ys) := fun x i => (List.mem_append.mp i).elim (h x) (k x)

theorem ValueIs.after {β : Type} {a} {x : R Expr} {f : Expr → R β}
    {A : (String → Prop) → β → Prop} {B : SigMap → β → Prop}
    (h : ValueIs s P L v c a x) (ka : In L 0 a)
    (k : ∀ r M Q d, Following s P L v c x r Q M d → Is s (Now s Q M v d) M r a →
      Says s Q M v d (f r) A B) : Says s P L v c (x >>= f) A B :=
  h.bindRun fun r M d run gr md l =>
    k r M _ d ⟨run,md,gr.sub,fun _ ⟨⟨_,θ,p,g,e⟩,_⟩ => ⟨θ,⟨p,g⟩,e⟩⟩
      ⟨l,ka.mono gr.sub,fun _ q => q.1.1⟩

theorem VarsIs.after {β : Type} {x : R (Option (List (String × Expr × Expr)))}
    {f : Option (List (String × Expr × Expr)) → R β}
    {A : (String → Prop) → β → Prop} {B : SigMap → β → Prop}
    (h : VarsIs s P L v c x)
    (none_ : ∀ M Q d, Following s P L v c x none Q M d → Says s Q M v d (f none) A B)
    (some_ : ∀ vars M Q d, Following s P L v c x (some vars) Q M d →
      Vars s (Now s Q M v d) M vars → Says s Q M v d (f (some vars)) A B) :
    Says s P L v c (x >>= f) A B := by
  refine h.bindRun fun r M d run gr md l => ?_
  cases r with
  | none => exact none_ M _ d ⟨run,md,gr.sub,fun _ ⟨⟨_,θ,p,g,e⟩,_⟩ => ⟨θ,⟨p,g⟩,e⟩⟩
  | some vars =>
    exact some_ vars M _ d ⟨run,md,gr.sub,fun _ ⟨⟨_,θ,p,g,e⟩,_⟩ => ⟨θ,⟨p,g⟩,e⟩⟩
      fun y i => ⟨(l _ rfl y i).1,(l _ rfl y i).2,fun _ q => q.1.1 _ rfl y i⟩

structure PatternReads (s : Sig) (n : Nat) : Prop where
  one : ∀ {P L v c q x a}, Made L v c → Is s (Now s P L v c) L x a →
    PatPath s v n P L c q x → VarsIs s P L v c (bindPat n q x a)
  many : ∀ {P L v c k qs xs fs seen}, Made L v c →
    IsTele s (Now s P L v c) L seen (fs.map (Field.binding k)) →
    AreVals s (Now s P L v c) L seen (fs.map (Field.binding k)) xs →
    AllPaths s v n P L c qs xs → VarsIs s P L v c (bindAll n k qs xs fs seen)

theorem readBindAll (ih : PatternReads s n) {k qs xs fs seen} (m : Made L v c) (t : IsTele s (Now s P L v c) L seen (fs.map (Field.binding k)))
    (a : AreVals s (Now s P L v c) L seen (fs.map (Field.binding k)) xs)
    (path : AllPaths s v (n+1) P L c qs xs) : VarsIs s P L v c (bindAll (n+1) k qs xs fs seen) := by
  unfold bindAll
  split
  · rename_i q qs x xs f fs
    have j := a.head Now.closes t
    have t' := t.tail Now.closes j
    refine VarsIs.after (ih.one m j path.1) (fun _ _ _ e => varsNone e.2.1) fun here L₁ P₁ d₁ e i₁ => ?_
    obtain ⟨m₁,g₁⟩ := e.2
    refine VarsIs.next (ih.many m₁ (t'.on g₁) (a.tail.on t' g₁) (path.2 _ _ _ _ _ e)) (fun L' P' d m g => varsNone m) fun more L₂ P₂ d₂ m₂ g₂ i₂ => ?_
    exact varsPure m₂ (i₂.append (i₁.on g₂))
  · exact varsPure m fun _ i => by cases i

include D full in
theorem readBindPat (ih : PatternReads s n) {q x a} (m : Made L v c) (j : Is s (Now s P L v c) L x a)
    (path : PatPath s v (n+1) P L c q x) : VarsIs s P L v c (bindPat (n+1) q x a) := by
  unfold bindPat
  split
  · exact varsPure m fun _ i => by cases i
  · exact varsPure m (oneVar j)
  · refine j.ty.settle m fun a' ka ea => ?_
    have j' := j.conv ka.live ea
    split
    · refine ValueIs.after (reachedChecked m j' path.1) j'.type fun x' L₀ P₀ d₀ run jx => ?_
      obtain ⟨m₀,g₀⟩ := run.2
      split
      · obtain ⟨j₁,j₂⟩ := jx.parts Now.closes
        obtain ⟨left,right⟩ := path.2 _ _ _ _ _ _ run
        refine VarsIs.after (ih.one m₀ j₁ left) (fun _ _ _ e => varsNone e.2.1) fun xs L₁ P₁ d₁ e i₁ => ?_
        obtain ⟨m₁,g₁⟩ := e.2
        refine VarsIs.next (ih.one m₁ (j₂.on g₁) (right _ _ _ _ _ e)) (fun L' P' d m g => varsNone m) fun ys L₂ P₂ d₂ m₂ g₂ i₂ => ?_
        exact varsPure m₂ (i₂.append (i₁.on g₂))
      · refine (j.on g₀).ty.settle m₀ fun a'' ka' ea' => ?_
        have jb := jx.conv (j.on g₀).type fun θ q => by
          obtain ⟨θ₀,p,e⟩ := g₀.back θ q
          exact (e.agree ka.live j.type).mpr (ea θ₀ p).symm
        exact (jb.conv ka'.live ea').openUp m₀
    · exact .wrong
  · refine j.ty.settle m fun a' ka ea => ?_
    have j' := j.conv ka.live ea
    split
    · refine Quiet.then_ .read fun v' e => ?_
      subst e
      split
      · rename_i k ix _ inst hi
        obtain ⟨mi,rfl⟩ := instAt hi
        split
        · rename_i tag
          refine ValueIs.after (reachedChecked m j' path.1) j'.type fun x' L₀ P₀ d₀ run jx => ?_
          obtain ⟨m₀,g₀⟩ := run.2
          split
          · split
            · exact varsNone m₀
            · rename_i ne
              simp only [bne_iff_ne,ne_eq,Decidable.not_not] at ne
              subst ne
              refine Quiet.then_ .get fun c' e => ?_
              subst e
              refine Quiet.then_ (.ofE _) fun f qf => ?_
              obtain ⟨b,at_⟩ := familyOf qf
              split
              · rename_i row hr
                dsimp only
                split
                · exact ih.many m₀ (rowTele D full m₀ at_ (tagShown m₀ mi tag) hr) (fieldsOf D full at_ (tagShown m₀ mi tag) hr jx) (path.2 _ _ _ _ _ _ run)
                · exact Says.bind .wrong (A := fun _ _ => False) (B := fun _ _ => False) fun _ _ _ _ _ h => h.elim
              · exact .wrong
          · exact jx.openUp m₀
        · exact .wrong
      · exact .wrong
    · exact .wrong

include D full in
theorem readPatterns : ∀ n, PatternReads s n
  | 0 => ⟨fun _ _ _ => .deep,fun _ _ _ _ => .deep⟩
  | n+1 => ⟨readBindPat D full (readPatterns n),readBindAll (readPatterns n)⟩

#print axioms readPatterns

theorem Says.nextIn {α β : Type} {x : R α} {A : (String → Prop) → α → Prop} {B : SigMap → α → Prop} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop}
    {f : α → R β} (h : Says s P L v c x A B)
    (k : ∀ r L' P' d, Made L' v d → d.env.families = c.env.families → A L' r → (∀ θ, Now s P' L' v d θ → B θ r) → Says s P' L' v d (f r) A' B') :
    Says s P L v c (x >>= f) A' B' :=
  h.bind fun r L' d g m a => k r L' _ d m g.fams a fun _ q => q.1.1

include D full in
theorem readBuildIn {p k xs inst} (h : Reads s n) (m : Ready s P L v c) (mi : inst ∈ v.w.insts) : TermIs s P L v c (buildIn (n+1) p k xs inst) := by
  unfold buildIn
  split
  · rename_i tag
    refine Quiet.then_ .get fun c' e => ?_
    subst e
    refine Quiet.then_ (.ofE _) fun f qf => ?_
    obtain ⟨b,at_⟩ := familyOf qf
    split
    · rename_i row hr
      dsimp only
      split
      · rename_i len
        have shown := tagShown m.toMade mi tag
        refine Says.nextIn (h.fields _ _ _ [] m (fun _ i => by cases i) (eq_of_beq len) (rowTele D full m.toMade at_ shown hr)) fun r L' P' d m' e a w => ?_
        have at_' : d.env.families.lookup inst.family = some (b,f) := e ▸ at_
        have vals : AreVals s (Now s P' L' v d) L' [] (row.fields.map (Field.binding inst.family)) r.reverse := ⟨a.1.reverse,fun θ q => by
          obtain ⟨more,e,w⟩ := w θ q
          simp only [List.append_nil] at e
          rw [e,List.reverse_reverse]; exact w⟩
        have j := rowIs D full m' at_' shown hr vals (by simpa using a.2)
        rw [List.reverse_reverse] at j
        exact j.done m'
      · exact Says.bind .wrong (A := fun _ _ => False) (B := fun _ _ => False) fun _ _ _ _ _ h => h.elim
    · exact .wrong
  · exact .wrong

abbrev TermsAre (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (x : R (List (Expr × Expr))) : Prop :=
  Says s P L v c x (fun L r => ∀ y ∈ r, In L 0 y.1 ∧ In L 0 y.2) fun θ r => ∀ y ∈ r, El s.fams (θ.act y.1) (θ.act y.2)

theorem fittingAre {α : Type} {f : α → R (Expr × Expr)} : ∀ {xs : List α} {P L c}, Made L v c →
    (∀ x ∈ xs, ∀ {P' L' d}, Made L' v d → Stays L (Now s P L v c) L' (Now s P' L' v d) → TermIs s P' L' v d (f x)) → TermsAre s P L v c (fitting xs f)
  | [],P,L,c,m,_ => by unfold fitting; exact .pure m (fun _ i => by cases i) fun _ _ _ _ i => by cases i
  | x::xs,P,L,c,m,w => by
    unfold fitting
    refine Says.next ((w x (.head _) m (.refl _ _)).attempt m) fun r L₁ P₁ d₁ m₁ g₁ a₁ b₁ => ?_
    refine Says.next (fittingAre m₁ fun y i P' L' d m' g => w y (.tail _ i) m' (g₁.trans g)) fun rs L₂ P₂ d₂ m₂ g₂ a₂ b₂ => ?_
    have one : ∀ y ∈ r.toList, Is s (Now s P₂ L₂ v d₂) L₂ y.1 y.2 := fun y i => by
      have e : r = some y := by simpa using i
      exact Is.on ⟨(a₁ y e).1,(a₁ y e).2,fun θ q => b₁ θ q y e⟩ g₂
    exact .pure m₂ (fun y i => (List.mem_append.mp i).elim (fun i => ⟨(one y i).live,(one y i).type⟩) (a₂ y))
      fun θ g p y i => (List.mem_append.mp i).elim (fun i => (one y i).mean θ ⟨p,g⟩) (b₂ θ ⟨p,g⟩ y)

/-- The only one of some terms. -/
theorem theOnly {p : Pos} {m₁ m₂ : String} (m : Made L v c) (rs : List (Expr × Expr)) : (∀ y ∈ rs, Is s (Now s P L v c) L y.1 y.2) →
    TermIs s P L v c (match rs with | [r] => pure r | [] => Reread.wrong p m₁ | _ => Reread.wrong p m₂) := by
  intro h
  split
  · exact (h _ (.head _)).done m
  · exact .wrong
  · exact .wrong

include h in
theorem readBuild {p k xs want} (m : Made L v c) (w : Wants s (Now s P L v c) L want) : TermIs s P L v c (build (n+1) p k xs want) := by
  unfold build
  refine Quiet.then_ .read fun v' e => ?_
  subst e
  split
  · rename_i g
    refine (w g rfl).settle m fun g' kg eg => ?_
    split
    · split
      · rename_i hi; exact h.buildIn _ _ _ _ m (instAt hi).1
      · exact .wrong
    · exact .wrong
  · split
    · refine Says.next (fittingAre m fun i mi P' L' d m' _ => h.buildIn _ _ _ _ m' (List.mem_filter.mp mi).1) fun rs L₁ P₁ d₁ m₁ g₁ a b => ?_
      exact theOnly m₁ rs fun y i => ⟨(a y i).1,(a y i).2,fun θ q => b θ q y i⟩
    · exact .wrong

/-- On success choose a predicate for the new interpretation. Its inhabitants
    must extend the old ones, and every old interpretation must lift. -/
structure Advance (s : Sig) (v : View) (P : SigMap → Prop) (L : String → Prop) (c : Case)
    (Q : SigMap → Prop) (M : String → Prop) (d : Case) : Prop where
  grow : Grow L c M d
  ready : Ready s Q M v d
  stays : Stays L (Now s P L v c) M (Now s Q M v d)
  forward : ∀ θ, Good L θ s v c → P θ → ∃ η, Ext L θ η ∧ Good M η s v d ∧ Q η

/-- What must survive the reading of a single actual argument. -/
def ApplyStep (s : Sig) (n : Nat) (P : SigMap → Prop) (L : String → Prop)
    (v : View) (c : Case) (f a : Expr) (xs : List Syn) : Prop :=
  match xs with
  | [] => True
  | x::_ =>
    ∀ k b A B, settleIn v.w.defs c.facts a = .ok (.pi k b A B) →
      ∀ u t d, term n x (some A) v c = .ok ((u,t),d) →
        ∃ Q M, Advance s v P L c Q M d ∧
          InCase s Q M v d f (.pi k b A B) ∧ InCase s Q M v d u t ∧
          (WaitingProof.Common v d t A → Domains s Q M v d (.app f u))

theorem readApply {p f a xs} (h : Reads s n) (m : Ready s P L v c)
    (j : ReadyValue s P L v c f a) (step : ApplyStep s n P L v c f a xs) :
    TermIs s P L v c (apply (n+1) p f a xs) := by
  unfold apply
  split
  · exact j.typed.toIs.done m.toMade
  · refine (Quiet.settle _).then_ fun r eq => ?_
    split
    · have ka := j.typed.toIs.ty
      have pi := ka.conv (settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts eq ka.live)
        fun _ g => settleSame g.2.right.names.closed g.2.right.defs g.2.facts eq
      have kd := (pi.dom Now.closes).1
      refine (h.term _ _ m kd.want).bindWith fun ⟨u,t⟩ d run => ?_
      obtain ⟨Q,M,adv,fn,arg,dom⟩ := step _ _ _ _ eq u t d run
      refine ⟨M,Q,adv.grow,adv.forward,?_⟩
      dsimp only
      refine (Quiet.settle _).then_ fun a' qa => (Quiet.settle _).then_ fun b' qb => ?_
      split
      · rename_i equal
        cases eq_of_beq equal
        have same : WaitingProof.Common v d t _ := ⟨_,qa,qb⟩
        exact h.apply _ _ _ _ adv.ready
          ⟨.app fn (.conv arg (kd.live.mono adv.grow.sub) same),dom same⟩
      · exact .wrong
    · exact .wrong

#print axioms readApply

theorem Is.lamAt {out : Case} (m : Made L v c) {a r B : Expr} {d : Case} {L' : String → Prop} {k b k' b'} (g : IsTy s (Now s P L v c) L (.pi k b a B)) (hL : ∀ k, L' k → More L c k ∨ Waits d k) (kr : In L' 0 r)
    (w : UK3.mentions (fun k => (d.waiting.map (·.name)).contains k) r = false) :
    Is s (Now s (Below s P L v c a fun θ' => El s.fams (θ'.act r) (θ'.act (UK2.subst [.global (freshName c.next)] B))) L v out) L (.lam k' b' a (under c r)) (.pi k b a B) :=
  have ⟨_,l,e⟩ := boundTerm hL kr w
  ⟨⟨g.live.1,l⟩,g.live,fun θ ⟨⟨p,y,body⟩,_⟩ => by
    have t := g.mean θ ⟨p,y⟩
    rw [SigMap.act] at t
    rw [SigMap.act,SigMap.act]
    refine El.lam t fun u sh j => ?_
    obtain ⟨θ',x,cl,t⟩ := body u sh j
    have x' := (extSet m θ u).trans x fun _ => .inl
    rw [SigMap.actSub cl,x'.act g.live.2] at t
    rw [e θ θ' u y.right.names.closed sh x]
    have at_ : θ'.act (.global (freshName c.next)) = u := by rw [SigMap.act,x.glob _ (.inr rfl),setHere]
    rwa [List.map_cons,List.map_nil,at_] at t⟩
theorem Is.lam (m : Made L v c) {a r B : Expr} {d : Case} {L' : String → Prop} {k b k' b'} (g : IsTy s (Now s P L v c) L (.pi k b a B)) (hL : ∀ k, L' k → More L c k ∨ Waits d k) (kr : In L' 0 r)
    (w : UK3.mentions (fun k => (d.waiting.map (·.name)).contains k) r = false) :
    Is s (Now s (Below s P L v c a fun θ' => El s.fams (θ'.act r) (θ'.act (UK2.subst [.global (freshName c.next)] B))) L v d) L (.lam k' b' a (under c r)) (.pi k b a B) := Is.lamAt m g hL kr w

theorem Is.asIs {t g} (m : Made L v c) (h : Is s (Now s P L v c) L t g) : AsIs s P L v c g (pure (t,g)) := .pure m ⟨h.live,rfl⟩ fun θ g p => h.mean θ ⟨p,g⟩

/-- One expression for all arguments, even when the reader splits.
    Choosing a separate result for each argument would not give an Expr. -/
def Realizer (s : Sig) (θ : SigMap) (k : YutaUsage.Calls) (b : Mode) (a t : Expr) :=
  ∃ r, Shut (.lam k b (θ.act a) r) ∧ ∀ x, Shut x → El s.fams x (θ.act a) →
    El s.fams (UK2.subst [x] r) (UK2.subst [x] (θ.act t))

def LambdaStep (s : Sig) (n : Nat) (P : SigMap → Prop) (L : String → Prop)
    (v : View) (c : Case) (p : Pos) (ps : List Param) (body : Syn) (g : Expr) : Prop :=
  match ps with
  | [] => ValueIs s P L v c g (check n body g)
  | arg::rest =>
    ∀ k b a t, settleIn v.w.defs c.facts g = .ok (.pi k b a t) →
      let x := global (freshName c.next)
      let run := Reread.within [(nameOf arg,x,a)] (lambda n p rest body (UK2.subst [x] t))
      AsIs s (Bound s P L v c a) (More L c) v (c.more a) (UK2.subst [x] t) run ∧
      (Covered (discard run) v (c.more a) → ∀ θ, Now s P L v c θ → Realizer s θ k b a t)

theorem readLambda {p ps body g} (m : Made L v c) (k : IsTy s (Now s P L v c) L g)
    (step : LambdaStep s n P L v c p ps body g) : AsIs s P L v c g (lambda (n+1) p ps body g) := by
  unfold lambda
  split
  · refine ValueIs.next step k.live fun r L₁ P₁ d₁ m₁ g₁ j => ?_
    exact .pure m₁ ⟨j.live,rfl⟩ fun θ g p => j.mean θ ⟨p,g⟩
  · refine (Quiet.settle g).then_ fun g' eq => ?_
    have eg : ∀ θ, Now s P L v c θ → Agree θ g g' :=
      fun θ q => settleSame q.2.right.names.closed q.2.right.defs q.2.facts eq
    have kg := k.conv (settleIn' (fun k t e => (m.known.defs k t e).2.mono m.plain) m.facts eq k.live) eg
    split
    · rename_i a t
      obtain ⟨inner,realize⟩ := step _ _ _ _ eq
      obtain ⟨ka,_⟩ := kg.dom Now.closes
      refine Says.outside (A := fun L' r => In L' 0 r.1 ∧ r.2 = UK2.subst [.global (freshName c.next)] t)
        (B := fun θ' r => El s.fams (θ'.act r.1) (θ'.act (UK2.subst [.global (freshName c.next)] t))) m ka.live (fun _ => inner) ?_ fun b _ L' d md hL kr clear => ?_
      · refine Says.everywhere fun covered => ?_
        refine Says.later (m.back (laterMore c a) rfl) k.live fun θ _ q => ?_
        obtain ⟨r,sh,j⟩ := realize covered θ q
        have pi := kg.mean θ q
        rw [SigMap.act] at pi
        exact ⟨_,sh,(El.lam pi j).conv (by have h := (eg θ q).symm; unfold Agree at h; rw [SigMap.act] at h; exact h)⟩
      · refine (Quiet.bindIn _ b).then_ fun t' ⟨_,e⟩ => ?_
        subst e
        exact Is.asIs md ((Is.lamAt m kg hL kr.1 clear).conv k.live fun θ q => (eg θ ⟨q.1.1,q.1.2.1⟩).symm)
    · exact .wrong

theorem lookupMem {α : Type} {k : String} {x : α} : ∀ {xs : List (String × α)}, xs.lookup k = some x → (k,x) ∈ xs
  | [],h => by cases h
  | (j,y)::xs,h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; cases eq_of_beq e; exact .head _
    · exact .tail _ (lookupMem h)

theorem Says.cut {α β : Type} {x : R α} {f : α → R β} {A' : (String → Prop) → β → Prop} {B' : SigMap → β → Prop} (h : Says s P L v c x (fun _ _ => False) fun _ _ => False) :
    Says s P L v c (x >>= f) A' B' := h.bind fun _ _ _ _ _ h => h.elim

omit h in
include D full in
/-- A type without constructors has no closed member. -/
theorem emptyType (m : Made L v c) {x k ix i b f} (j : Is s (Now s P L v c) L x (.fam k ix)) (hi : v.w.instOf k ix = some i) (o : i.opaque_ = false)
    (at_ : c.env.families.lookup k = some (b,f)) (e : f.rows.isEmpty = true) : ∀ θ, Good L θ s v c → P θ → False := fun θ g p => by
  obtain ⟨mi,rfl⟩ := instAt hi
  have shown : ¬ Hidden v i.family := by
    rintro ⟨i',mi',e',o'⟩
    rw [(m.known.hidden i' mi' o').2 i mi e'.symm] at o; cases o
  obtain ⟨G,S⟩ := g.right.tables _ b f at_
  have w := j.mean θ ⟨p,g⟩
  rw [actFam] at w
  obtain ⟨_,_,_,tag,_⟩ := w.dataAt D full S.found (S.first shown) (g.shut j.live) fun y i => by
    obtain ⟨y,i',rfl⟩ := List.mem_map.mp i; exact g.shut (Ins.mem j.type i')
  obtain ⟨_,tag,_⟩ := S.row shown tag
  rw [List.isEmpty_iff.mp e] at tag
  cases tag

def ArmStep (s : Sig) (n : Nat) (P : SigMap → Prop) (L : String → Prop) (v : View)
    (c : Case) (p : Pos) (same : List (String × Expr × Expr)) (x a : Expr) (split : Bool)
    (want : Option Expr) (arms : List (Pat × Syn)) : Prop :=
  match arms with
  | [] => True
  | (q,b)::rest =>
    PatPath s v n P L c q x ∧
    (∀ M Q d, Following s P L v c (bindPat n q x a) none Q M d →
      TermIs s Q M v d (armsOf n p same x a split want rest)) ∧
    (∀ vars M Q d, Following s P L v c (bindPat n q x a) (some vars) Q M d →
      Vars s (Now s Q M v d) M vars →
      CheckedPath s v n Q M d x ∧
      TermIs s Q M v d (Reread.within (vars ++ same) (term n b want)) ∧
      ∀ r K R e, Following s Q M v d (reached n x) r R K e →
        TermIs s R K v e (Reread.within (vars ++ same) (term n b want)))

include D full in
theorem readArms {p same x a split want arms} (m : Made L v c) (j : Is s (Now s P L v c) L x a)
    (step : ArmStep s n P L v c p same x a split want arms) :
    TermIs s P L v c (armsOf (n+1) p same x a split want arms) := by
  unfold armsOf
  dsimp only
  split
  · rename_i q b arms
    obtain ⟨path,next,body⟩ := step
    refine VarsIs.after ((readPatterns D full n).one m j path) next fun vars L₁ P₁ d₁ run i => ?_
    obtain ⟨path',go,nextBody⟩ := body _ _ _ _ run i
    obtain ⟨m₁,g₁⟩ := run.2
    dsimp only
    split <;> split <;> first
      | exact go
      | refine (j.on g₁).ty.settle m₁ fun a' ka ea => ?_
        split
        · have jt := (j.on g₁).conv ka.live ea
          refine ValueIs.after (reachedChecked m₁ jt path') jt.type fun x' L₂ P₂ d₂ run' jx => ?_
          split <;> split <;> first
            | exact nextBody _ _ _ _ run'
            | exact .cut (jx.openUp run'.2.1)
        · exact go
  · refine j.ty.settle m fun a' ka ea => ?_
    split
    · refine Quiet.then_ .read fun v' e => ?_
      subst e
      split
      · rename_i i hi
        refine Quiet.then_ .get fun c' e => ?_
        subst e
        refine Quiet.then_ (.ofE _) fun f qf => ?_
        obtain ⟨b,at_⟩ := familyOf qf
        split
        · rename_i e
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at e
          exact .cut (.absurd (emptyType D full m (j.conv ka.live ea) hi e.1 at_ e.2))
        · exact .wrong
      · exact .wrong
    · exact .wrong

#print axioms readArms
#print axioms readLambda

theorem doneIn {v : View} {key : String} {f : FnInfo} (q : doneOf v key = some f) : ∃ k e, k = key ∧ (k,e) ∈ v.w.fns ∧ e.state = .done f := by
  unfold doneOf at q
  split at q
  · rename_i hl; cases q; exact ⟨_,_,rfl,lookupMem hl,rfl⟩
  · cases q

include h in
theorem readFunction {p x ts xs want} (m : Made L v c) (w : Wants s (Now s P L v c) L want) : TermIs s P L v c (function (n+1) p x ts xs want) := by
  unfold function
  split
  · exact .wrong
  refine Quiet.then_ .read fun v' e => ?_
  subst e
  have call : ∀ {f : FnInfo}, (∃ k e, (k,e) ∈ v'.w.fns ∧ e.state = .done f) → ∀ {P' L' d}, Made L' v' d → TermIs s P' L' v' d (apply n p (.global f.key) f.ty xs) :=
    fun {f} ⟨k,e,mi,he⟩ {P' L' d} m' => by
      obtain ⟨a,b⟩ := m'.known.fns k e f mi he
      exact h.apply _ _ _ _ m' ⟨m'.plain _ a,b.mono m'.plain,fun θ q => by rw [SigMap.act]; exact q.2.right.fns k e f mi he⟩
  have known : ∀ {key : String} {f : FnInfo}, doneOf v' key = some f → ∃ k e, (k,e) ∈ v'.w.fns ∧ e.state = .done f := fun q => (doneIn q).imp fun _ q => q.imp fun _ q => q.2
  dsimp only
  split
  · split
    · split
      · rename_i hk; exact call (known hk) m
      · exact .cut .wrong
    · refine Quiet.then_ (Looks.mapM (fun t => (refOfLooks _ _).bind fun _ => ?_) _) fun given _ => ?_
      · split
        · exact .pure _
        · exact .wrong
      refine Says.next (fittingAre m fun f mi P' L' d m' g' => ?_) fun fits L₁ P₁ d₁ m₁ g₁ a b => ?_
      · obtain ⟨key,_,hk⟩ := List.mem_filterMap.mp mi
        refine TermIs.next (call (known hk) m') fun t a L₁ P₁ d₁ m₁ g₁ j => ?_
        split
        · refine Quiet.then_ (.settle _) fun _ _ => Quiet.then_ (.settle _) fun _ _ => ?_
          split
          · exact j.done m₁
          · exact .cut .wrong
        · exact j.done m₁
      · refine Quiet.then_ (distinctIn _ _) fun rs w => ?_
        exact theOnly m₁ rs fun y i => by
          have i := (w y i).resolve_right (by simp)
          exact ⟨(a y i).1,(a y i).2,fun θ q => b θ q y i⟩
  · exact .wrong

/-- What `equation` finds of a type. -/
theorem equationIs {p : Pos} {msg : String} {a : Expr} (m : Made L v c) (h : IsTy s (Now s P L v c) L a) : ∀ {r d}, equation p msg a v c = .ok (r,d) →
    isEq r.1 = true ∧ (∃ p, c.env.families.lookup r.1 = some p) ∧ IsTy s (Now s P L v c) L (.fam r.1 (r.2.1 ++ [r.2.2.1,r.2.2.2])) ∧
      ∀ θ, Now s P L v c θ → Agree θ a (.fam r.1 (r.2.1 ++ [r.2.2.1,r.2.2.2])) := by
  intro r d q
  unfold equation at q
  obtain ⟨a',c',q₁,q₂⟩ := runBind.mp q
  obtain ⟨rfl,l⟩ := m.settles q₁ h.live
  have e : ∀ θ, Now s P L v c' θ → Agree θ a a' := fun θ g => g.2.settles q₁
  split at q₂
  · rename_i k all
    rcases hr : (isEq k,all.reverse) with ⟨_ | _,_ | ⟨y,_ | ⟨x,ix⟩⟩⟩ <;> rw [hr] at q₂ <;> try (cases q₂; done)
    · skip
      obtain ⟨_,_,q₃,q₄⟩ := runBind.mp q₂; cases q₃
      obtain ⟨f,_,q₅,q₆⟩ := runBind.mp q₄
      obtain ⟨q₅,rfl⟩ := runOfE q₅
      cases q₆
      obtain ⟨b,at_⟩ := familyOf q₅
      simp only [Prod.mk.injEq] at hr
      have all_ : all = ix.reverse ++ [x,y] := by
        have := congrArg List.reverse hr.2
        simpa using this
      subst all_
      exact ⟨hr.1,⟨_,at_⟩,h.conv l e,e⟩
  · cases q₂

include D full h in
theorem readTerm {e want} (m : Made L v c) (w : Wants s (Now s P L v c) L want) : TermIs s P L v c (term (n+1) e want) := by
  unfold term
  split
  · rename_i p x ts
    have rest : TermIs s P L v c (if isUpper x = true then build n p x [] want else function n p x ts [] want) := by
      split
      · exact h.build _ _ _ _ m w
      · exact h.function _ _ _ _ _ m w
    have here : TermIs s P L v c (if (x == "refl" && ts.isEmpty) = true then (match (generalizing := false) want with
        | some g => do
          let (k,ix,x,y) ← equation p "refl" g
          unless x == y do Reread.wrong p "refl between different values"
          return (.intro k 0 (ix ++ [x]),g)
        | _ => do
          Reread.wrong p "refl"
          if isUpper x = true then build n p x [] want else function n p x ts [] want)
        else if isUpper x = true then build n p x [] want else function n p x ts [] want) := by
      split
      · split
        · rename_i g
          refine Quiet.then_ (equationLooks _ _ _).run fun ⟨k,ix,x,y⟩ q => ?_
          obtain ⟨ek,⟨⟨b,f⟩,at_⟩,k',e⟩ := equationIs m (w g rfl) q
          dsimp only at ek at_ k' e ⊢
          split
          · rename_i e'; cases eq_of_beq e'
            exact ((eqRefl D full m at_ ek k').conv (w g rfl).live fun θ q => (e θ q).symm).done m
          · exact .cut .wrong
        · exact .cut .wrong
      · exact rest
    dsimp only
    refine Quiet.then_ .read fun v' e => ?_
    subst e
    split
    · rename_i r hl
      unfold local_ at hl
      split at hl
      · exact (varIs m hl).done m
      · cases hl
    · exact here
  · rename_i p q x ts xs
    have rest : TermIs s P L v c (if isUpper x = true then build n q x xs want else function n q x ts xs want) := by
      split
      · exact h.build _ _ _ _ m w
      · exact h.function _ _ _ _ _ m w
    dsimp only
    refine Quiet.then_ .read fun v' e => ?_
    subst e
    split
    · rename_i f a hl
      unfold local_ at hl
      split at hl
      · exact h.apply _ _ _ _ m (varIs m hl)
      · cases hl
    all_goals
      try dsimp only
      split
      · split
        · refine TermIs.next (h.term _ _ m .none) fun t a L₁ P₁ d₁ m₁ g₁ j => ?_
          refine Quiet.then_ (equationLooks _ _ _).run fun ⟨k,ix,x,y⟩ q => ?_
          obtain ⟨ek,⟨⟨b,f⟩,at_⟩,k',e⟩ := equationIs m₁ j.ty q
          dsimp only at ek at_ k' e ⊢
          split
          · rename_i l i _ l' j' _ hr
            have says := eqSays D full m₁ at_ ek (j.conv k'.live e)
            split
            · exact .cut .wrong
            · rename_i ne
              refine (.absurd fun θ g p => ?_)
              have := says θ ⟨p,g⟩
              simp only [Prod.mk.injEq] at hr
              rw [hr.2.2.1,hr.2.2.2] at this
              simp only [Agree,SigMap.act,erase] at this
              exact ne (by simpa using (OneContext.Moves.Even.ofIntro this).2.1)
          · exact .cut .wrong
        · exact .cut .wrong
      · exact rest
  · exact TermIs.next (h.term _ _ m .none) fun f a L₁ P₁ d₁ m₁ g₁ j => h.apply _ _ _ _ m₁ j
  · rename_i q t x b
    have rest : ∀ {t a P' L' d}, Made L' v d → Stays L (Now s P L v c) L' (Now s P' L' v d) → Is s (Now s P' L' v d) L' t a →
        TermIs s P' L' v d (do
          let some vars ← bindPat n q t a | Reread.wrong q.pos "the pattern does not fit"
          Reread.within vars (term n b want)) := fun m₁ g₁ j =>
      VarsIs.next (h.bindPat _ _ _ m₁ j) (fun _ _ _ _ _ => .wrong) fun vars L₂ P₂ d₂ m₂ g₂ i =>
        i.within m₂ fun P₃ m₃ g₃ => h.term _ _ m₃ (((w.on g₁).on g₂).on g₃)
    dsimp only
    split
    · refine TypeIs.next (h.type _ m) fun a L₁ P₁ d₁ m₁ g₁ k => ValueIs.next (h.check _ _ m₁ k) k.live fun t L₂ P₂ d₂ m₂ g₂ j => ?_
      exact rest m₂ (g₁.trans g₂) j
    · exact TermIs.next (h.term _ _ m .none) fun t a L₁ P₁ d₁ m₁ g₁ j => rest m₁ g₁ j
  · refine TermIs.next (h.term _ _ m .none) fun t a L₁ P₁ d₁ m₁ g₁ j => ?_
    dsimp only
    split
    · exact h.arms _ _ _ _ _ _ _ m₁ (fun _ i => by cases i) j (w.on g₁)
    · refine j.settle m₁ fun t' jt _ => j.ty.settle m₁ fun a' ka ea => ?_
      refine Quiet.then_ (equalityLooks _ _).run fun ⟨k,ix⟩ q => ?_
      obtain ⟨_,ek,⟨⟨b,f⟩,at_⟩,k'⟩ := equalityIs D full m₁ ka q
      have j' := jt.conv ka.live ea
      exact h.arms _ _ _ _ _ _ _ m₁ (oneVar (eqRefl D full m₁ at_ ek (k' _ _ j' j'))) j (w.on g₁)
  · split
    · rename_i g
      refine (h.lambda _ _ _ g m (w g rfl)).weaken (fun _ _ p => p) (fun _ _ r g₁ a => ⟨a.1,a.2 ▸ (w g rfl).live.mono g₁.sub⟩) fun _ _ _ _ _ _ _ _ _ a b => a.2 ▸ b
    · exact .wrong
  · split
    · split
      · rename_i g
        refine (w g rfl).settle m fun g' kg eg => ?_
        split
        · rename_i b₁ b₂ a t
          obtain ⟨ka,kt⟩ := kg.parts Now.closes
          refine ValueIs.next (h.check _ _ m ka) ka.live fun x L₁ P₁ d₁ m₁ g₁ jx => ?_
          have kt' := ((kg.on g₁).parts Now.closes).2 _ jx
          refine ValueIs.next (h.check _ _ m₁ kt') kt'.live fun y L₂ P₂ d₂ m₂ g₂ jy => ?_
          have kg' := (kg.on g₁).on g₂
          exact ((Is.pack Now.closes kg' kg'.live (jx.on g₂) jy).conv (((w g rfl).on g₁).on g₂).live fun θ q => by
            obtain ⟨θ₀,q₀,e⟩ := (g₁.trans g₂).back θ q
            exact ((e.agree (w g rfl).live kg.live).mpr (eg θ₀ q₀)).symm).done m₂
        · exact .wrong
      · refine TermIs.next (h.term _ _ m .none) fun x a L₁ P₁ d₁ m₁ g₁ jx => TermIs.next (h.term _ _ m₁ .none) fun y b L₂ P₂ d₂ m₂ g₂ jy => ?_
        dsimp only
        have jx := jx.on g₂
        refine Quiet.then_ .read fun v' e => ?_
        subst e
        have mode : ∀ a, Looks (do return if shareShape v'.w.env.data (← Reread.settle a) then reuse else lin : R Mode) := fun a => (Quiet.looks (.settle _)).bind fun _ => .pure _
        refine Quiet.then_ (mode _) fun b₁ _ => Quiet.then_ (mode _) fun b₂ _ => ?_
        have g := flatSigma (k := b₁) (m := b₂) Now.closes jx.ty jy.ty
        exact (Is.pack Now.closes g g.live jx (by rw [plugLift]; exact jy)).done m₂
    · exact .wrong
  · split
    · rename_i g
      refine TermIs.next (h.term _ _ m .none) fun t a L₁ P₁ d₁ m₁ g₁ j => ?_
      refine Quiet.then_ (equationLooks _ _ _).run fun ⟨k,ix,x,y⟩ q => ?_
      obtain ⟨ek,⟨⟨b,f⟩,at_⟩,k',e⟩ := equationIs m₁ j.ty q
      dsimp only at ek at_ k' e ⊢
      have says := eqSays D full m₁ at_ ek (j.conv k'.live e)
      have lx : In L₁ 0 x ∧ In L₁ 0 y := ⟨Ins.mem k'.live (by simp),Ins.mem k'.live (by simp)⟩
      have go : ∀ {b x y}, In L₁ 0 x → In L₁ 0 y → (∀ θ, Now s P₁ L₁ v d₁ θ → Agree θ x y) → TermIs s P₁ L₁ v d₁ (do return (← check n b (replace x y 0 (← Reread.settle g)),g)) :=
        fun {_ x y} lx ly e => ((w g rfl).on g₁).settle m₁ fun g' kg eg => by
          have e' : ∀ θ, Now s P₁ L₁ v d₁ θ → Agree θ g' (replace x y 0 g') := fun θ q => replaceSame (Now.closes θ q) (e θ q) g' 0
          have kr := kg.conv (replaceIn ly (Nat.le_refl _) kg.live) e'
          refine ValueIs.next (h.check _ _ m₁ kr) kr.live fun r L₂ P₂ d₂ m₂ g₂ j => ?_
          refine (j.conv (((w g rfl).on g₁).on g₂).live fun θ q => ?_).done m₂
          obtain ⟨θ₀,q₀,x⟩ := g₂.back θ q
          exact (x.agree kr.live ((w g rfl).on g₁).live).mpr ((eg θ₀ q₀).trans (e' θ₀ q₀)).symm
      split
      · exact go lx.2 lx.1 fun θ q => (says θ q).symm
      · exact go lx.1 lx.2 says
    · exact .wrong
  · exact .wrong

/-- The next argument, including the path that may be used while the
    body processes it. The caller supplies no result for called. -/
def CallArguments (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View)
    (c : Case) (n : Nat) (t : Expr) : Prop :=
  ∀ {key x f depth i}, Focus key x depth t → n = i+1+depth →
    c.waiting.find? (·.name == key) = some f →
    ∀ {k b A B}, settle f.type v c = .ok (.pi k b A B,c) →
      Domains s P L v c x ∧ CheckedPath s v i P L c x

theorem Ready.callsAt {t} (m : Ready s P L v c) (args : CallArguments s P L v c n t) :
    CallsAt s P L v c n t := by
  intro key x f depth i focus fuel hit k b a B pi xj
  obtain ⟨dom,path⟩ := args focus fuel hit pi
  have result := m.table f (List.mem_of_find?_eq_some hit) i x k b a B pi ⟨xj,dom⟩ path
  have name := List.find?_some hit
  rwa [show f.name = key from eq_of_beq name] at result

theorem goesOnReady {t a} (m : Ready s P L v c) (j : ReadyValue s P L v c t a)
    (args : CallArguments s P L v c n t) : Unfolds s P L v c t (goesOn n t) :=
  goesOnChecked m.toMade j.typed.toIs.live j.domains (m.callsAt args)

include D full in
theorem bindPatReady {q x a} (m : Ready s P L v c)
    (j : ReadyValue s P L v c x a) (path : PatPath s v n P L c q x) :
    VarsIs s P L v c (bindPat n q x a) :=
  (readPatterns D full n).one m.toMade j.typed.toIs path

#print axioms readCheck
#print axioms readType
#print axioms goesOnReady
#print axioms bindPatReady
/-- These are the remaining obligations for the simultaneous induction.
    No unrestricted induction hypothesis is used by readsWith. -/
structure ReadStep (s : Sig) (n : Nat) : Prop where
  core : ReaderCore s (n+1) (Ready s)
    (fun P L v c xs => ∀ x ∈ xs, ∃ a, ReadyValue s P L v c x a)
  lambda : ∀ {P L v c} p ps b g, Ready s P L v c → IsTy s (Now s P L v c) L g →
    LambdaStep s n P L v c p ps b g
  apply : ∀ {P L v c} f a xs, Ready s P L v c → ReadyValue s P L v c f a →
    ApplyStep s n P L v c f a xs
  arms : ∀ {P L v c} p same x a split want arms, Ready s P L v c →
    (∀ u ∈ same, ReadyValue s P L v c u.2.1 u.2.2) →
    ReadyValue s P L v c x a → Wants s (Now s P L v c) L want →
    ArmStep s n P L v c p same x a split want arms

include D full in
theorem readsWith (step : ∀ i, Reads s i → ReadStep s i) : ∀ n, Reads s n
  | 0 => .zero
  | n+1 => by
    have ih := readsWith step n
    have next := step n ih
    exact {
      toReaderCore := next.core
      type _ m := readType ih m
      check _ _ m k := readCheck ih m k
      buildIn _ _ _ _ m i := readBuildIn D full ih m i
      lambda p ps b g m k := readLambda m.toMade k (next.lambda p ps b g m k)
      apply _ f a xs m j := readApply ih m j (next.apply f a xs m j)
      arms p same x a split want arms m vs j w := readArms D full m.toMade j.typed.toIs
        (next.arms p same x a split want arms m vs j w)
      bindPat _ _ _ m j := bindPatReady D full m j.1 j.2
      bindAll _ _ _ _ _ m xs t a := (readPatterns D full _).many m.toMade t a xs.2 }

#print axioms Says.bindWith
#print axioms Says.bindRun
#print axioms readBuildIn
#print axioms readsWith
end Surface.Reread
