import Yuta.Surface.Speech

/-! **Every term that is read says what the source says.** -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Many (erase)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt local_)

variable {s : Sig} {M : Marks} {all : List Module} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}
variable (D : Declared s) (full : s.holes = []) {n : Nat} (h : Speaks s M all home n)

include D full in
theorem typedCheck {e a t} (H : Here s M L θ v c) (k : IsTy s (One θ) L a) (q : check n e a v c = .ok (t,d)) (z : d.waiting = []) : Is s (One θ) L t a :=
  ValueIs.at ((reads D full n).check _ _ H.made (k.on toNow)) H k.live q z
include D full in
theorem typedTerm {e want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term n e want v c = .ok ((t,a),d)) (z : d.waiting = []) : Is s (One θ) L t a :=
  TermIs.at ((reads D full n).term _ _ H.made (w.on toNow)) H q z

/-! ### What the source gives, case by case -/

theorem evalFree {N ρ p x ts} (l : local_ ρ x ts = none) : evalAt all N home ρ (.name p x ts) = evalAt all N home [] (.name p x ts) := by
  cases N with
  | zero => rfl
  | succ N =>
    have l' : local_ ([] : List (String × Meaning.Val)) x ts = none := by unfold local_; split <;> rfl
    rw [evalAt.eq_def,evalAt.eq_def]; dsimp only; rw [l,l']
theorem evalCall {N ρ p f xs} (no : ∀ q x ts, f ≠ .name q x ts) : evalAt all (N+1) home ρ (.call p f xs) =
    (evalAt all N home ρ f).bind fun g => (xs.mapM (evalAt all N home ρ)).bind fun ws => applyAt all N g ws := by
  cases f <;> first | exact (no _ _ _ rfl).elim | (rw [evalAt.eq_def]; rfl)

theorem callCost (K m) : K+m*(cost m+1)+cost m ≤ K+cost (m+1) := by rw [costStep]; omega
theorem stepCost (K m) : K+cost m+cost m ≤ K+cost (m+1) := by have := costStep m; have := Nat.zero_le (m*(cost m+1)); omega
theorem lessCost (K m) : K+cost m ≤ K+cost (m+1) := Nat.add_le_add_left (costMono (Nat.le_succ m)) _

/-- The variable that a name means, in the source and in the reading. -/
theorem sameLocal {K ρ x} {ts : List Syn} (E : Env s M all K θ ρ v.vars) : (local_ ρ x ts = none ∧ (ts.isEmpty = true → v.vars.lookup x = none)) ∨
    ∃ w t a, local_ ρ x ts = some w ∧ ts.isEmpty = true ∧ v.vars.lookup x = some (t,a) ∧ At s M all K w (θ.act t) (θ.act a) := by
  unfold local_
  cases ts.isEmpty with
  | false => exact .inl ⟨rfl,fun e => by cases e⟩
  | true =>
    rcases E.found (x := x) with ⟨a,b⟩ | ⟨w,t,a,p,q,j⟩
    · exact .inl ⟨a,fun _ => b⟩
    · exact .inr ⟨w,t,a,p,rfl,q,j⟩

/-- A proof of an equation. -/
theorem reflAt {K k t g ix p} (H : Here s M L θ v c) (e : isEq k = true) (l : c.env.families.lookup k = some p) (ag : Agree θ g (.fam k ix)) :
    At s M all K .proof t (θ.act g) :=
  .proof (.eq (ix := (θ.fam k).args ++ ix.map θ.act) (by have := ag; unfold Agree at this; rwa [actFam] at this) (H.marked.eq k p e l))

include h in
theorem speakName {p x ts want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.name p x ts) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ o} (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ (.name p x ts) = some o) : At s M all K o (θ.act t) (θ.act a) := by
  unfold Reread.term at q
  dsimp only at q
  -- A name of a declaration.
  have rest : local_ ρ x ts = none → (x == "refl" && ts.isEmpty) = false → (if isUpper x = true then build n p x [] want else function n p x ts [] want) v c = .ok ((t,a),d) →
      At s M all K o (θ.act t) (θ.act a) := fun l ne q => by
    split at q
    · rename_i up
      cases N with
      | zero => simp [evalAt] at ev
      | succ N =>
        rw [evalAt.eq_def] at ev
        dsimp only at ev
        rw [l] at ev
        dsimp only at ev
        rw [ite_eq_right (by simp [ne]),ite_eq_left up] at ev
        cases ev
        exact h.build H w q z S rfl
    · rw [evalFree l] at ev
      exact h.function H w q z (N := N) (m := 0) (ws := []) (by simpa using S) (fun _ => ev) rfl applyNil
  have here : local_ ρ x ts = none → (if (x == "refl" && ts.isEmpty) = true then (match (generalizing := false) want with
        | some g => do
          let (k,ix,x,y) ← equation p "refl" g
          unless x == y do Reread.wrong p "refl between different values"
          return (.intro k 0 (ix ++ [x]),g)
        | _ => do
          Reread.wrong p "refl"
          if isUpper x = true then build n p x [] want else function n p x ts [] want)
        else if isUpper x = true then build n p x [] want else function n p x ts [] want : R (Expr × Expr)) v c = .ok ((t,a),d) → At s M all K o (θ.act t) (θ.act a) := fun l q => by
    split at q
    · rename_i e
      have o' : o = .proof := by
        cases N with
        | zero => simp [evalAt] at ev
        | succ N =>
          rw [evalAt.eq_def] at ev
          dsimp only at ev
          rw [l] at ev
          dsimp only at ev
          rw [ite_eq_left e] at ev
          cases ev; rfl
      subst o'
      cases want with
      | none => cases q
      | some g =>
        dsimp only at q
        obtain ⟨⟨k,ix,x,y⟩,p₁,_,q⟩ := looksAt (equationLooks _ _ _) q
        obtain ⟨ek,⟨⟨b,f⟩,at_⟩,k',ag⟩ := equationIs (P := One θ) H.made ((w g rfl).on toNow) p₁
        dsimp only at q
        split at q
        · cases q; exact reflAt H ek at_ (ag θ ⟨rfl,H.good⟩)
        · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
    · rename_i e; exact rest l (by simpa only [Bool.not_eq_true] using e) q
  rcases sameLocal (x := x) (ts := ts) S.env with ⟨l,l'⟩ | ⟨w',t',a',l,e,l',j⟩
  · split at q
    · rename_i e
      have q := readAt q
      rw [l' e] at q
      exact here l q
    · exact here l q
  · rw [ite_eq_left e] at q
    have q := readAt q
    rw [l'] at q
    cases q
    cases N with
    | zero => simp [evalAt] at ev
    | succ N =>
      rw [evalAt.eq_def] at ev
      dsimp only at ev
      rw [l] at ev
      cases ev
      exact j.down (Nat.le_add_right _ _)

include h in
theorem speakCall {p p' x ts xs want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.call p (.name p' x ts) xs) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ o} (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ (.call p (.name p' x ts) xs) = some o) : At s M all K o (θ.act t) (θ.act a) := by
  cases N with
  | zero => simp [evalAt] at ev
  | succ N =>
  rw [evalAt.eq_def] at ev
  dsimp only at ev
  unfold Reread.term at q
  dsimp only at q
  rcases sameLocal (x := x) (ts := ts) S.env with ⟨l,l'⟩ | ⟨w',t',a',l,e,l',j⟩
  · rw [l] at ev
    simp only [Option.isNone_none,Bool.true_and] at ev
    split at ev
    · cases ev
    · rename_i nab
      have rest : (if isUpper x = true then build n p' x xs want else function n p' x ts xs want) v c = .ok ((t,a),d) → At s M all K o (θ.act t) (θ.act a) := fun q => by
        split at ev
        · rename_i inj
          exfalso
          have inj' := inj
          simp only [special,Bool.and_eq_true] at inj'
          cases eq_of_beq inj'.1.1
          rw [ite_eq_right (by decide)] at q
          cases n with
          | zero => cases q
          | succ n => unfold Reread.function at q; rw [ite_eq_left inj] at q; cases q
        · split at ev
          · rename_i up
            rw [ite_eq_left up] at q
            obtain ⟨ws,es,e⟩ := Option.bind_eq_some_iff.mp ev
            cases e
            exact h.build H w q z (S.down (lessCost K N)) es
          · rename_i up
            rw [ite_eq_right up] at q
            split at ev
            all_goals
              rename_i r
              obtain ⟨g,eg,ev⟩ := Option.bind_eq_some_iff.mp ev
              obtain ⟨ws,es,ap⟩ := Option.bind_eq_some_iff.mp ev
            · exact h.function H w q z (p' := p') (S.down (callCost K N)) (fun ne => by rw [r] at ne; cases ne) es ap
            · rw [evalFree l] at eg
              exact h.function H w q z (S.down (callCost K N)) (fun _ => eg) es ap
      split at q
      · rename_i e
        have q := readAt q
        rw [l' e] at q
        exact rest q
      · exact rest q
  · rw [l] at ev
    simp only [Option.isNone_some,Bool.false_and] at ev
    rw [ite_eq_left e] at q
    have q := readAt q
    rw [l'] at q
    obtain ⟨g,eg,ev⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨ws,es,ap⟩ := Option.bind_eq_some_iff.mp ev
    have : g = w' := by
      cases N with
      | zero => simp [evalAt] at eg
      | succ N => rw [evalAt.eq_def] at eg; dsimp only at eg; rw [l] at eg; cases eg; rfl
    subst this
    have i : Is s (One θ) L t' a' := (varIs (P := One θ) H.made l').on H.toOne
    exact h.apply H i q z (S.down (callCost K N)) (j.down (Nat.le_trans (Nat.le_add_right _ _) (callCost K N))) es ap

theorem boundOption {α β} {x : Option α} {f : α → Option β} {r} (h : x.bind f = some r) : ∃ a, x = some a ∧ f a = some r := Option.bind_eq_some_iff.mp h

include D full h in
theorem speakBind {p u q₀ ty x b want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.bind p u q₀ ty x b) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ o} (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ (.bind p u q₀ ty x b) = some o) : At s M all K o (θ.act t) (θ.act a) := by
  cases N with
  | zero => simp [evalAt] at ev
  | succ N =>
  rw [evalAt.eq_def] at ev
  obtain ⟨y,ex,ev⟩ := boundOption ev
  obtain ⟨more,fit,ev⟩ := boundOption ev
  have S₁ := S.down (stepCost K N)
  have rest : ∀ {t₁ a₁ e}, Here s M L θ v e → Is s (One θ) L t₁ a₁ → At s M all (K+cost N) y (θ.act t₁) (θ.act a₁) → (do
        let some vars ← bindPat n q₀ t₁ a₁ | Reread.wrong q₀.pos "the pattern does not fit"
        Reread.within vars (term n b want) : R (Expr × Expr)) v e = .ok ((t,a),d) → At s M all K o (θ.act t) (θ.act a) := fun {t₁ a₁ e} H₁ j J q => by
    obtain ⟨r,e₂,p₂,q₂,z₂⟩ := steps q z fun r => by cases r <;> follows n
    have H₂ := H₁.on ((keep n).bindPat _ _ _ _ _ _ _ p₂)
    cases r with
    | none => cases q₂
    | some vars =>
      obtain ⟨m₁,f₁,E⟩ := (h.bindPat H₁ j p₂ z₂ J).2 _ rfl
      cases f₁.symm.trans fit
      have vs := VarsIs.at ((reads D full n).bindPat _ _ _ H₁.made (j.on toNow)) H₁ p₂ z₂
      exact h.term (H₂.within vs) w q₂ z ((S.down (lessCost K N)).within E) ev
  unfold Reread.term at q
  dsimp only at q
  cases ty with
  | some ty =>
    dsimp only at q
    obtain ⟨a₂,e₂,p₂,q₂,z₂⟩ := steps q z fun _ => by follows n
    obtain ⟨t₂,e₃,p₃,q₃,z₃⟩ := steps q₂ z fun _ => by follows n
    have k := TypeIs.at ((reads D full n).type _ H.made) H p₂ z₂
    have H₂ := H.on ((keep n).type _ _ _ _ _ p₂)
    exact rest (H₂.on ((keep n).check _ _ _ _ _ _ p₃)) (typedCheck D full H₂ k p₃ z₃) (h.check H₂ k p₃ z₃ S₁ ex) q₃
  | none =>
    dsimp only at q
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
    exact rest (H.on ((keep n).term _ _ _ _ _ _ p₁)) (typedTerm D full H .none p₁ z₁) (h.term H .none p₁ z₁ S₁ ex) q₁

include D full h in
theorem speakCases {p x eq arms want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.cases p x eq arms) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ o} (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ (.cases p x eq arms) = some o) : At s M all K o (θ.act t) (θ.act a) := by
  cases N with
  | zero => simp [evalAt] at ev
  | succ N =>
  rw [evalAt.eq_def] at ev
  obtain ⟨y,ex,ev⟩ := boundOption ev
  obtain ⟨⟨more,e⟩,ch,ev⟩ := boundOption ev
  have S₁ := S.down (stepCost K N)
  have S₂ := S.down (lessCost K N)
  unfold Reread.term at q
  dsimp only at q ev
  obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
  have H₁ := H.on ((keep n).term _ _ _ _ _ _ p₁)
  have j := typedTerm D full H .none p₁ z₁
  have J := h.term H .none p₁ z₁ S₁ ex
  dsimp only at q₁
  split at q₁
  · rename_i e'
    rw [ite_eq_left e'] at ev
    exact h.arms H₁ (fun _ i => by cases i) j w q₁ z S₂ .nil J ch ev
  · rename_i e'
    rw [ite_eq_right e'] at ev
    obtain ⟨t₂,kt,et,q₂⟩ := settleAt_ H₁ j.live q₁
    obtain ⟨a₂,ka,ea,q₃⟩ := settleAt_ H₁ j.type q₂
    obtain ⟨⟨k,ix⟩,p₂,_,q₄⟩ := looksAt (equalityLooks _ _) q₃
    have j' := (j.even kt fun _ e => e ▸ et).one ka ea
    obtain ⟨_,ek,⟨⟨b,f⟩,at_⟩,k'⟩ := equalityIs D full (P := One θ) H₁.made (j'.ty.on toNow) p₂
    have r := (eqRefl D full H₁.made at_ ek (k' _ _ (j'.on toNow) (j'.on toNow))).on H₁.toOne
    exact h.arms H₁ (oneVar r) j w q₄ z S₂ (.cons (reflAt H₁ ek at_ (.refl _)) .nil) J ch ev

include D full h in
theorem speakTuple {p a₀ b want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.tuple p a₀ b) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ o} (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ (.tuple p a₀ b) = some o) : At s M all K o (θ.act t) (θ.act a) := by
  cases N with
  | zero => simp [evalAt] at ev
  | succ N =>
  rw [evalAt.eq_def] at ev
  obtain ⟨x,ax,ev⟩ := boundOption ev
  obtain ⟨y₁,ex,ev⟩ := boundOption ev
  obtain ⟨y₂,eb,ev⟩ := boundOption ev
  cases ev
  have S₂ := S.down (lessCost K N)
  unfold Reread.term at q
  dsimp only at q
  rw [ax] at q
  dsimp only at q
  cases want with
  | some g =>
    dsimp only at q
    obtain ⟨g',kg,eg,q⟩ := settleAt_ H (w g rfl).live q
    split at q
    · rename_i b₁ b₂ A B
      obtain ⟨kA,kB⟩ := ((w g rfl).one kg eg).parts H.closed
      obtain ⟨u,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
      obtain ⟨r,e₂,p₂,q₂,z₂⟩ := steps q₁ z fun _ => .pure _
      cases q₂
      have H₁ := H.on ((keep n).check _ _ _ _ _ _ p₁)
      have j := typedCheck D full H kA p₁ z₁
      have J₁ := h.check H kA p₁ z₁ S₂ ex
      have J₂ := h.check H₁ (kB _ j) p₂ z₂ S₂ eb
      refine At.conv ?_ (.refl _) eg
      rw [SigMap.act,SigMap.act]
      refine .pair J₁ ?_
      rwa [SigMap.actSub (H.closed θ rfl)] at J₂
    · cases q
  | none =>
    dsimp only at q
    have mode : ∀ (w : World) a, Keeps (do return if shareShape w.env.data (← Reread.settle a) then reuse else lin : R YutaUsage.Mode) :=
      fun _ a => (Looks.bind (Quiet.looks (.settle _)) fun _ => .pure _).keeps
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => .bind ((keep n).term _ _) fun _ => .bind Quiet.read.keeps fun _ => .bind (mode _ _) fun _ => .bind (mode _ _) fun _ => .pure _
    obtain ⟨⟨t₂,a₂⟩,e₂,p₂,q₂,z₂⟩ := steps q₁ z fun _ => .bind Quiet.read.keeps fun _ => .bind (mode _ _) fun _ => .bind (mode _ _) fun _ => .pure _
    have H₁ := H.on ((keep n).term _ _ _ _ _ _ p₁)
    have J₁ := h.term H .none p₁ z₁ S₂ ex
    have J₂ := h.term H₁ .none p₂ z₂ S₂ eb
    dsimp only at q₂
    have q₂ := readAt q₂
    obtain ⟨m₁,_,_,q₃⟩ := runBind.mp q₂
    obtain ⟨m₂,_,_,q₄⟩ := runBind.mp q₃
    cases q₄
    rw [SigMap.act,SigMap.act]
    refine .pair J₁ ?_
    rwa [SigMap.actLift (H.closed θ rfl),plugLift]

include D full h in
theorem speakRewrite {p back e b want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.rewrite p back e b) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ o} (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ (.rewrite p back e b) = some o) : At s M all K o (θ.act t) (θ.act a) := by
  cases N with
  | zero => simp [evalAt] at ev
  | succ N =>
  rw [evalAt.eq_def] at ev
  unfold Reread.term at q
  cases want with
  | none => cases q
  | some g =>
    dsimp only at q ev
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
    have H₁ := H.on ((keep n).term _ _ _ _ _ _ p₁)
    have j := typedTerm D full H .none p₁ z₁
    obtain ⟨⟨k,ix,x,y⟩,p₂,_,q₂⟩ := looksAt (equationLooks _ _ _) q₁
    obtain ⟨ek,⟨⟨_,_⟩,at_⟩,k',ag⟩ := equationIs (P := One θ) H₁.made (j.ty.on toNow) p₂
    have says := eqSays D full H₁.made at_ ek ((j.on toNow).conv k'.live ag) θ ⟨rfl,H₁.good⟩
    have lx : In L 0 x ∧ In L 0 y := ⟨Ins.mem k'.live (by simp),Ins.mem k'.live (by simp)⟩
    have go : ∀ {x y}, In L 0 y → Agree θ x y → (do return (← check n b (replace x y 0 (← Reread.settle g)),g) : R (Expr × Expr)) v e₁ = .ok ((t,a),d) →
        At s M all K o (θ.act t) (θ.act a) := fun {x y} ly e q => by
      obtain ⟨g',kg,eg,q⟩ := settleAt_ H₁ (w g rfl).live q
      obtain ⟨r,e₂,p₃,q₃,z₃⟩ := steps q z fun _ => .pure _
      cases q₃
      have e' : Agree θ g' (replace x y 0 g') := replaceSame (H.closed θ rfl) e g' 0
      have kr := (w _ rfl).one (replaceIn ly (Nat.le_refl _) kg) (eg.trans e')
      exact (h.check H₁ kr p₃ z₃ (S.down (lessCost K N)) ev).conv (.refl _) (eg.trans e')
    dsimp only at q₂
    cases back with
    | true => exact go lx.1 says.symm q₂
    | false => exact go lx.2 says q₂

include D full h in
theorem speakTerm {e want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) e want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ o} (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ e = some o) : At s M all K o (θ.act t) (θ.act a) := by
  have call : ∀ {p f xs}, (∀ q x ts, f ≠ .name q x ts) → e = .call p f xs → At s M all K o (θ.act t) (θ.act a) := fun {p f xs} no e' => by
    subst e'
    cases N with
    | zero => simp [evalAt] at ev
    | succ N =>
    rw [evalCall no] at ev
    obtain ⟨g,eg,ev⟩ := boundOption ev
    obtain ⟨ws,es,ap⟩ := boundOption ev
    have q : (do let (f,a) ← term n f none; apply n p f a xs : R (Expr × Expr)) v c = .ok ((t,a),d) := by
      cases f <;> first | exact (no _ _ _ rfl).elim | (unfold Reread.term at q; exact q)
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
    have S₁ := S.down (callCost K N)
    exact h.apply (H.on ((keep n).term _ _ _ _ _ _ p₁)) (typedTerm D full H .none p₁ z₁) q₁ z S₁ (h.term H .none p₁ z₁ S₁ eg) es ap
  cases e with
  | name p x ts => exact speakName h H w q z S ev
  | call p f xs =>
    cases f with
    | name q' x ts => exact speakCall h H w q z S ev
    | _ => exact call (fun _ _ _ e => by cases e) rfl
  | bind p u q₀ ty x b => exact speakBind D full h H w q z S ev
  | cases p x eq arms => exact speakCases D full h H w q z S ev
  | lam p ps body =>
    cases N with
    | zero => simp [evalAt] at ev
    | succ N =>
    rw [evalAt.eq_def] at ev
    unfold Reread.term at q
    cases want with
    | none => cases q
    | some g =>
      have l := h.lambda H (w g rfl) q z
      have eg : a = g := by
        have := (Says.at ((reads D full n).lambda _ _ _ _ H.made ((w g rfl).on toNow)) H q z).1.2
        exact this
      subst eg
      dsimp only at ev
      cases ps with
      | nil => exact l.1 rfl (S.down (lessCost K N)) ev
      | cons a₁ ps => cases ev; exact l.2 (fun e => by cases e) (S.down (Nat.le_add_right _ _))
  | tuple p a₀ b => exact speakTuple D full h H w q z S ev
  | rewrite p back e b => exact speakRewrite D full h H w q z S ev
  | _ => unfold Reread.term at q; cases q

include D full in
/-- **What is read says what the source says**, whatever the bound on the nesting. -/
theorem speaks : ∀ n, Speaks s M all home n
  | 0 => .zero
  | n+1 => by
    have h := speaks n
    exact {
      term H w q z := speakTerm D full h H w q z
      check H k q z := speakCheck D full h H k q z
      lambda H k q z := speakLambda D full h H k q z
      apply H i q z := speakApply D full h H i q z
      build H w q z := speakBuild h H w q z
      buildIn H i q z := speakBuildIn D full h H i q z
      fields H l t q z := fun S es => speakFields h H l t q z S es fun k q z => typedCheck D full H k q z
      function H _ q z := speakFunction h H q z
      arms H vs j w q z := speakArms h H vs j w (fun q z => VarsIs.at ((reads D full n).bindPat _ _ _ H.made (j.on toNow)) H q z) q z
      bindPat H j q z := speakBindPat D full h H j q z
      bindAll H t a l q z := speakBindAll h H t a l q z }
#print axioms speaks
end Surface.Reread
