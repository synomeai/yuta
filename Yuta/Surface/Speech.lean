import Yuta.Surface.Speaks

/-! Patterns and constructors: what a reading makes of them is what the source
says. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Many (erase)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Module} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}
variable (D : Declared s) (full : s.holes = []) {n : Nat} (h : Speaks s M all home n)

theorem iteRun {α} {b : Prop} [Decidable b] {x y : R α} {r} (q : (if b then x else y) v c = r) : x v c = r ∨ y v c = r := by
  split at q
  · exact .inl q
  · exact .inr q
theorem openNot {α} {t a : Expr} {r} (q : (openUp t a : R α) v c = .ok r) : False := by
  unfold Reread.openUp at q
  obtain ⟨_,_,_,q⟩ := runBind.mp q
  obtain ⟨_,_,_,q⟩ := runBind.mp q
  split at q
  · cases q
  · obtain ⟨_,_,p,q⟩ := runBind.mp q; cases q
theorem openNo {α} {t : Expr} {f : Expr → R Expr} {r} (q : (settle t >>= fun t => f t >>= fun a => openUp t a : R α) v c = .ok r) : False := by
  obtain ⟨_,_,_,q⟩ := runBind.mp q
  obtain ⟨_,_,_,q⟩ := runBind.mp q
  exact openNot q
theorem openNo' {α} {t a : Expr} {r} (q : (settle t >>= fun t => openUp t a : R α) v c = .ok r) : False := openNo (t := t) (f := fun _ => pure a) q
theorem actHead (cl : θ.Closed) (seen : List Expr) (b : Binder) : θ.act (UK2.subst seen b.ty) = UK2.subst (seen.map θ.act) (θ.binder b).ty := SigMap.actSub cl ..

include h in
theorem speakBindAll {k qs xs fs seen r} (H : Here s M L θ v c) (t : IsTele s (One θ) L seen (fs.map (Field.binding k)))
    (a : AreVals s (One θ) L seen (fs.map (Field.binding k)) xs) (len : qs.length = xs.length) (q : bindAll (n+1) k qs xs fs seen v c = .ok (r,d)) (z : d.waiting = [])
    {K ys} (A : Ats s M all K ys (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (xs.map θ.act)) :
      (r = none → Meaning.fits.go qs ys = none) ∧ ∀ vars, r = some vars → ∃ more, Meaning.fits.go qs ys = some more ∧ Env s M all K θ more vars := by
  unfold Reread.bindAll at q
  split at q
  · rename_i p qs x xs f fs
    rw [List.map_cons] at t a
    have j := a.head H.closed t
    obtain ⟨r₁,e₁,p₁,q₁,z₁⟩ := steps q z fun r => by cases r <;> follows n
    have H₁ := H.on ((keep n).bindPat _ _ _ _ _ _ _ p₁)
    simp only [List.map_cons] at A
    cases A with
    | cons A₁ A₂ =>
      rename_i y ys
      have first := h.bindPat H j p₁ z₁ (K := K) (y := y) (by rw [actHead (H.closed θ rfl),At.eq]; exact A₁)
      cases r₁ with
      | none => cases q₁; exact ⟨fun _ => by simp [Meaning.fits.go,first.1 rfl],fun _ e => by cases e⟩
      | some here =>
        obtain ⟨m₁,f₁,E₁⟩ := first.2 _ rfl
        obtain ⟨r₂,e₂,p₂,q₂,z₂⟩ := steps q₁ z fun r => by cases r <;> follows n
        have rest := h.bindAll H₁ (t.tail H.closed j) a.tail (by simpa using len) p₂ z₂ A₂
        cases r₂ with
        | none => cases q₂; exact ⟨fun _ => by simp [Meaning.fits.go,rest.1 rfl],fun _ e => by cases e⟩
        | some more =>
          obtain ⟨m₂,f₂,E₂⟩ := rest.2 _ rfl
          cases q₂
          exact ⟨fun e => (by cases e),fun _ e => by cases e; exact ⟨_,by simp [Meaning.fits.go,f₁,f₂],E₂.append E₁⟩⟩
  · rename_i no
    cases q
    refine ⟨fun e => (by cases e),fun _ e => ?_⟩
    cases e
    cases qs with
    | nil =>
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp len.symm
      cases fs with
      | nil => cases A; exact ⟨[],rfl,.nil⟩
      | cons => cases A
    | cons p qs =>
      cases xs with
      | nil => cases len
      | cons x xs =>
        cases fs with
        | nil => cases A
        | cons f fs => exact (no _ _ _ _ _ _ rfl rfl rfl).elim

include D full in
/-- The constructor of a value belongs to the type of the value. -/
theorem tagMine {k k' ix i xs inst b f} (H : Here s M L θ v c) (j : Is s (One θ) L (.intro k' i xs) (.fam k ix)) (hi : v.w.instOf k ix = some inst)
    (shown : ¬ Hidden v k) (at_ : c.env.families.lookup k = some (b,f)) : ∃ x, (x,i) ∈ inst.ctors := by
  obtain ⟨G,S⟩ := H.good.right.tables k b f at_
  have w := j.mean θ rfl
  rw [actFam] at w
  obtain ⟨t,row',xs',tag,sx,st,args,land⟩ := w.dataAt D full S.found (S.first shown) (H.good.shut j.live) fun x i => by
    obtain ⟨x,i',rfl⟩ := List.mem_map.mp i; exact H.good.shut (Ins.mem j.type i')
  rw [actIntro] at st
  obtain ⟨_,rfl,_⟩ := st.ofIntro
  obtain ⟨row,tag,_,re⟩ := S.row shown tag
  have land := Ev.back re land
  cases b' : inst.ctors.any (·.2 == i) with
  | true =>
    obtain ⟨⟨x,t⟩,m,e⟩ := List.any_eq_true.mp b'
    cases eq_of_beq e; exact ⟨x,m⟩
  | false =>
    exfalso
    obtain ⟨p,l,a,l',b,h1,h2,ne⟩ := H.made.known.sorted k b f ix inst i row at_ hi tag b'
    have := land.get (i := p) (by simp [h1]; rfl) (by simp [h2]; rfl)
    simp only [OneContext.Moves.Ev,SigMap.act,List.map_nil,UK2.subst,mapVars,erase] at this
    exact ne (OneContext.Moves.Even.ofIntro this).2.1

include D full h in
theorem speakBindPat {q₀ x a r} (H : Here s M L θ v c) (j : Is s (One θ) L x a) (q : bindPat (n+1) q₀ x a v c = .ok (r,d)) (z : d.waiting = []) {K y}
    (J : At s M all K y (θ.act x) (θ.act a)) :
      (r = none → Meaning.fits q₀ y = none) ∧ ∀ vars, r = some vars → ∃ more, Meaning.fits q₀ y = some more ∧ Env s M all K θ more vars := by
  unfold Reread.bindPat at q
  split at q
  · cases q; exact ⟨fun e => (by cases e),fun _ e => by cases e; exact ⟨[],by simp [Meaning.fits],.nil⟩⟩
  · cases q; exact ⟨fun e => (by cases e),fun _ e => by cases e; exact ⟨[_],by simp [Meaning.fits],.cons J .nil⟩⟩
  · rename_i p l r₀
    obtain ⟨a',ka,ea,q⟩ := settleAt_ H j.type q
    have j' := j.one ka ea
    split at q
    · rename_i m₁ m₂ A B
      obtain ⟨x',kx,ex,q⟩ := settleAt_ H j.live q
      split at q
      · rename_i S x₁ x₂
        have jx := j'.even kx fun _ e => e ▸ ex
        obtain ⟨j₁,j₂⟩ := jx.parts H.closed
        have J' : At s M all K y (.pack (θ.act S) (θ.act x₁) (θ.act x₂)) (.sigma m₁ m₂ (θ.act A) (θ.act B)) := by
          have := J.conv ex.symm ea.symm
          rwa [SigMap.act,SigMap.act] at this
        obtain ⟨y₁,y₂,J₁,J₂,fit⟩ : ∃ y₁ y₂, At s M all K y₁ (θ.act x₁) (θ.act A) ∧ At s M all K y₂ (θ.act x₂) (θ.act (UK2.subst [x₁] B)) ∧
            Meaning.fits (.tuple p l r₀) y = (do return (← Meaning.fits r₀ y₂) ++ (← Meaning.fits l y₁)) := by
          have eB : θ.act (UK2.subst [x₁] B) = UK2.subst [θ.act x₁] (θ.act B) := SigMap.actSub (H.closed θ rfl) ..
          rcases J'.ofSigma with ⟨rfl,pr⟩ | ⟨a,b,rfl,Ja,Jb⟩
          · exact ⟨.proof,.proof,.proof pr.ofSigma.1,by rw [eB]; exact .proof (pr.ofSigma.2 _ (H.good.shut j₁.live) (j₁.mean θ rfl)),by simp [Meaning.fits]⟩
          · exact ⟨a,b,Ja,by rw [eB]; exact Jb,by simp [Meaning.fits]⟩
        rw [fit]
        obtain ⟨r₁,e₁,p₁,q₁,z₁⟩ := steps q z fun r => by cases r <;> follows n
        have H₁ := H.on ((keep n).bindPat _ _ _ _ _ _ _ p₁)
        have first := h.bindPat H j₁ p₁ z₁ J₁
        cases r₁ with
        | none => cases q₁; exact ⟨fun _ => by simp [first.1 rfl],fun _ e => by cases e⟩
        | some here =>
          obtain ⟨m₁,f₁,E₁⟩ := first.2 _ rfl
          obtain ⟨r₂,e₂,p₂,q₂,z₂⟩ := steps q₁ z fun r => by cases r <;> follows n
          have rest := h.bindPat H₁ j₂ p₂ z₂ J₂
          cases r₂ with
          | none => cases q₂; exact ⟨fun _ => by simp [rest.1 rfl],fun _ e => by cases e⟩
          | some more =>
            obtain ⟨m₂,f₂,E₂⟩ := rest.2 _ rfl
            cases q₂
            exact ⟨fun e => (by cases e),fun _ e => by cases e; exact ⟨_,by simp [f₁,f₂],E₂.append E₁⟩⟩
      · exact (openNo q).elim
    · cases q
  · rename_i p cn args
    obtain ⟨a',ka,ea,q⟩ := settleAt_ H j.type q
    have j' := j.one ka ea
    split at q
    · rename_i k ix
      have q := readAt q
      cases hi : v.w.instOf k ix with
      | none => rw [show World.instOf v.w k ix = none from hi] at q; cases q
      | some inst =>
        rw [show World.instOf v.w k ix = some inst from hi] at q
        dsimp only at q
        obtain ⟨mi,rfl⟩ := instAt hi
        cases tag : inst.ctors.find? (·.1 == cn) with
        | none => rw [tag] at q; cases q
        | some p₀ =>
          obtain ⟨x₁,t₁⟩ := p₀
          rw [tag] at q
          dsimp only at q
          have shown := tagShown H.made mi tag
          have mine : (cn,t₁) ∈ inst.ctors := by
            have := List.find?_some tag
            cases eq_of_beq this; exact List.mem_of_find?_eq_some tag
          obtain ⟨x',kx,ex,q⟩ := settleAt_ H j.live q
          split at q
          · rename_i k' i xs
            have jx := j'.even kx fun _ e => e ▸ ex
            obtain ⟨⟨b,f⟩,at_⟩ : ∃ p, c.env.families.lookup inst.family = some p := H.marked.known _ mi
            obtain ⟨x₀,m₀⟩ := tagMine D full H jx hi shown at_
            have J' : At s M all K y (.intro (θ.fam k').name i ((θ.fam k').args ++ xs.map θ.act)) (.fam (θ.fam inst.family).name ((θ.fam inst.family).args ++ ix.map θ.act)) := by
              have := J.conv ex.symm ea.symm
              rwa [actIntro,actFam] at this
            obtain ⟨g',S⟩ := H.good.right.tables _ _ _ at_
            obtain ⟨c₀,vs,g,row,rfl,mc,fg,rg,A⟩ := J'.ofFam (H.marked.data _ mi) (fun _ f => by cases S.found.symm.trans f; exact S.size shown) (H.good.right.names.closed.alike _ _)
            have e₀ := H.marked.same _ mi _ _ _ m₀ mc
            subst e₀
            split at q
            · rename_i ne
              cases q
              refine ⟨fun _ => ?_,fun _ e => by cases e⟩
              unfold Meaning.fits
              rw [ite_eq_right]
              intro e; cases eq_of_beq e
              simp [H.marked.once _ mi _ _ _ m₀ mine] at ne
            · rename_i ne
              have q₉ := getAt q
              simp only [bne_iff_ne,ne_eq,Decidable.not_not] at ne
              subst ne
              have e₁ := H.marked.same _ mi _ _ _ mine mc
              subst e₁
              obtain ⟨f',_,qf,q⟩ := looksAt (Quiet.ofE _) q₉
              obtain ⟨b',at'⟩ := familyOf qf
              cases at_.symm.trans at'
              cases hr : f.rows[i]? with
              | none => rw [hr] at q; cases q
              | some row' =>
                rw [hr] at q
                dsimp only at q
                split at q
                · rename_i len
                  simp only [Bool.and_eq_true,beq_iff_eq] at len
                  cases fg.symm.trans S.found
                  obtain ⟨_,hr',fe,_⟩ := S.row shown rg
                  cases hr.symm.trans hr'
                  have A := Rels.retype (F := Gives s M all K) givesConv A fe
                  have t := rowTele D full (P := One θ) H.made at_ shown hr
                  have := h.bindAll H (t.on H.toOne) (AreVals.on t (fieldsOf D full at_ shown hr (jx.on toNow)) H.toOne) len.1 q z A
                  unfold Meaning.fits
                  rwa [ite_eq_left (by simp)]
                · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
          · exact (openNo' q).elim
    · cases q

include h in
theorem speakFields {k fs xs seen r} (H : Here s M L θ v c) (len : fs.length = xs.length) (t : IsTele s (One θ) L seen (fs.map (Field.binding k)))
    (q : fields (n+1) k fs xs seen v c = .ok (r,d)) (z : d.waiting = []) {N K ρ ws} (S : Sees s M all home (K+cost N) θ v ρ) (es : xs.mapM (evalAt all N home ρ) = some ws)
    (typed : ∀ {e a t d}, IsTy s (One θ) L a → check n e a v c = .ok (t,d) → d.waiting = [] → Is s (One θ) L t a) :
      ∃ more : List Expr, r = more.reverse ++ seen ∧ Ats s M all K ws (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map θ.act) := by
  unfold Reread.fields at q
  split at q
  · rename_i f fs x xs
    rw [List.map_cons] at t
    have ty := t.head H.closed
    obtain ⟨u,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
    have H₁ := H.on ((keep n).check _ _ _ _ _ _ p₁)
    have j := typed ty p₁ z₁
    rw [List.mapM_cons] at es
    obtain ⟨w,e₂,es₁⟩ := Option.bind_eq_some_iff.mp es
    obtain ⟨ws',e₃,e⟩ := Option.bind_eq_some_iff.mp es₁
    cases e
    obtain ⟨more,e,A⟩ := h.fields H₁ (by simpa using len) (t.tail H.closed j) q₁ z S e₃
    refine ⟨u::more,by simp [e],?_⟩
    refine Ats.cons ?_ A
    rw [← actHead (H.closed θ rfl)]
    exact h.check H ty p₁ z₁ S e₂
  · rename_i no
    cases q
    cases fs with
    | nil => cases xs with
      | nil => cases es; exact ⟨[],rfl,.nil⟩
      | cons => cases len
    | cons f fs => cases xs with
      | nil => cases len
      | cons => exact (no _ _ _ _ rfl rfl).elim

include D full h in
theorem speakBuildIn {p cn xs inst t a} (H : Here s M L θ v c) (mi : inst ∈ v.w.insts) (q : buildIn (n+1) p cn xs inst v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ ws} (S : Sees s M all home (K+cost N) θ v ρ) (es : xs.mapM (evalAt all N home ρ) = some ws) : At s M all K (.con cn ws) (θ.act t) (θ.act a) := by
  unfold Reread.buildIn at q
  cases tag : inst.ctors.find? (·.1 == cn) with
  | none => rw [tag] at q; cases q
  | some p₀ =>
    obtain ⟨x₁,j⟩ := p₀
    rw [tag] at q
    dsimp only at q
    have shown := tagShown H.made mi tag
    have mine : (cn,j) ∈ inst.ctors := by
      have := List.find?_some tag
      cases eq_of_beq this; exact List.mem_of_find?_eq_some tag
    have q := getAt q
    obtain ⟨f,_,qf,q⟩ := looksAt (Quiet.ofE _) q
    obtain ⟨b,at_⟩ := familyOf qf
    cases hr : f.rows[j]? with
    | none => rw [hr] at q; cases q
    | some row =>
      rw [hr] at q
      dsimp only at q
      split at q
      · rename_i len
        obtain ⟨r,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => .pure _
        cases q₁
        have tele := (rowTele D full (P := One θ) H.made at_ shown hr).on H.toOne
        obtain ⟨more,e,A⟩ := h.fields H (eq_of_beq len) tele p₁ z S es
        obtain ⟨g,S'⟩ := H.good.right.tables _ _ _ at_
        obtain ⟨_,rg,fe,_⟩ := S'.tag shown hr
        simp only [List.append_nil] at e
        subst e
        rw [List.reverse_reverse,actIntro,actFam]
        exact .con (H.marked.names _ mi _ _ mine) S'.found rg (S'.size shown) (Rels.retype (F := Gives s M all K) givesConv A fe.symm) (S'.size shown)
      · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p

/-- What fits was made in some case. -/
theorem fittingRun {α β : Type} {f : α → R β} (kf : ∀ x, Keeps (f x)) : ∀ {xs : List α} {c rs d}, fitting xs f v c = .ok (rs,d) → d.waiting = [] →
    ∀ r ∈ rs, ∃ x ∈ xs, ∃ c' d', Later c c' ∧ f x v c' = .ok (r,d') ∧ d'.waiting = []
  | [],c,rs,d,q,_,r,i => by unfold Reread.fitting at q; cases q; cases i
  | x::xs,c,rs,d,q,z,r,i => by
    unfold Reread.fitting at q
    obtain ⟨o,e,p,q₁,z₁⟩ := steps q z fun _ => .bind (.fitting kf _) fun _ => .pure _
    obtain ⟨rs',e',p',q₂,z₂⟩ := steps q₁ z fun _ => .pure _
    have l := (kf x).attempt _ _ _ _ p
    cases q₂
    rcases List.mem_append.mp i with i | i
    · rw [runAttempt] at p
      split at p
      · rename_i q'
        cases p
        simp only [Option.toList_some,List.mem_singleton] at i
        subst i
        exact ⟨x,.head _,_,_,.refl _,q',z₁⟩
      · cases p; cases i
      · cases p
    · obtain ⟨y,m,c',d',l',w⟩ := fittingRun kf p' z r i
      exact ⟨y,.tail _ m,c',d',l.trans l',w⟩

theorem theOne {p : Pos} {m₁ m₂ : String} {rs : List (Expr × Expr)} {r} (q : (match rs with | [r] => pure r | [] => Reread.wrong p m₁ | _ => Reread.wrong p m₂ : R (Expr × Expr)) v c = .ok (r,d)) :
    rs = [r] ∧ d = c := by
  split at q
  · cases q; exact ⟨rfl,rfl⟩
  · cases q
  · cases q

include h in
theorem speakBuild {p cn xs want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : build (n+1) p cn xs want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N K ρ ws} (S : Sees s M all home (K+cost N) θ v ρ) (es : xs.mapM (evalAt all N home ρ) = some ws) : At s M all K (.con cn ws) (θ.act t) (θ.act a) := by
  unfold Reread.build at q
  have q := readAt q
  cases want with
  | some g =>
    dsimp only at q
    obtain ⟨g',kg,eg,q⟩ := settleAt_ H (w g rfl).live q
    split at q
    · rename_i k ix
      cases hi : v.w.instOf k ix with
      | none => rw [show World.instOf v.w k ix = none from hi] at q; cases q
      | some inst =>
        rw [show World.instOf v.w k ix = some inst from hi] at q
        exact h.buildIn H (instAt hi).1 q z S es
    · cases q
  | none =>
    dsimp only at q
    cases ho : makerOf v cn with
    | none => rw [ho] at q; cases q
    | some key =>
      rw [ho] at q
      dsimp only at q
      obtain ⟨rs,e₁,p₁,q₁,z₁⟩ := steps q z fun rs => by split <;> first | exact .pure _ | exact .wrong
      obtain ⟨rfl,rfl⟩ := theOne q₁
      obtain ⟨i,mi,c',d',l,q',z'⟩ := fittingRun (fun _ => (keep n).buildIn _ _ _ _) p₁ z₁ _ (.head _)
      exact h.buildIn (H.on l) (List.mem_filter.mp mi).1 q' z' S es

include h in
theorem speakArms {p same x a split want arms t b} (H : Here s M L θ v c) (vs : Vars s (One θ) L same) (j : Is s (One θ) L x a) (w : Wants s (One θ) L want)
    (typed : ∀ {q d r}, bindPat n q x a v c = .ok (some r,d) → d.waiting = [] → Vars s (One θ) L r)
    (q : armsOf (n+1) p same x a split want arms v c = .ok ((t,b),d)) (z : d.waiting = []) {N K ρ ρ' y more e o} (S : Sees s M all home (K+cost N) θ v ρ)
    (E : Env s M all (K+cost N) θ ρ' same) (J : At s M all (K+cost N) y (θ.act x) (θ.act a)) (ch : Meaning.choose arms y = some (more,e))
    (ev : evalAt all N home (more ++ ρ' ++ ρ) e = some o) : At s M all K o (θ.act t) (θ.act b) := by
  unfold Reread.armsOf at q
  dsimp only at q
  split at q
  · rename_i q₀ body arms
    obtain ⟨r,e₁,p₁,q₁,z₁⟩ := steps q z fun r => by cases r <;> follows n
    have H₁ := H.on ((keep n).bindPat _ _ _ _ _ _ _ p₁)
    have first := h.bindPat H j p₁ z₁ J
    simp only [Meaning.choose,List.findSome?_cons] at ch
    cases r with
    | none =>
      rw [first.1 rfl] at ch
      exact h.arms H₁ vs j w q₁ z S E J ch ev
    | some vars =>
      obtain ⟨m₁,f₁,E₁⟩ := first.2 _ rfl
      rw [f₁] at ch
      cases ch
      have go : Reread.within (vars ++ same) (term n e want) v e₁ = .ok ((t,b),d) → At s M all K o (θ.act t) (θ.act b) := fun q =>
        h.term (H₁.within ((typed p₁ z₁).append vs)) w q z (S.within (E₁.append E)) ev
      dsimp only at q₁
      rcases iteRun q₁ with q₁ | q₁
      · obtain ⟨a',ka,ea,q₂⟩ := settleAt_ H₁ j.type q₁
        split at q₂
        · obtain ⟨x',kx,ex,q₃⟩ := settleAt_ H₁ j.live q₂
          rcases iteRun q₃ with q₃ | q₃
          · obtain ⟨_,_,p,_⟩ := runBind.mp q₃; exact (openNot p).elim
          · exact go q₃
        · exact go q₂
      · exact go q₁
  · simp [Meaning.choose] at ch

include h in
theorem speakFunction {p x ts xs want t a} (H : Here s M L θ v c) (q : function (n+1) p x ts xs want v c = .ok ((t,a),d)) (z : d.waiting = [])
    {N m K ρ p' g ws w} (S : Sees s M all home (K+m*(cost m+1)+cost N) θ v ρ) (ev : (x == "refl") = false → evalAt all N home [] (.name p' x ts) = some g)
    (es : xs.mapM (evalAt all N home ρ) = some ws) (ap : applyAt all m g ws = some w) : At s M all K w (θ.act t) (θ.act a) := by
  -- A function that the name can mean.
  have call : ∀ {f c' e t a}, Names v x f → Here s M L θ v c' → apply n p (.global f.key) f.ty xs v c' = .ok ((t,a),e) → e.waiting = [] →
      At s M all K w (θ.act t) (θ.act a) := fun {f c' e t a} nm H' q z => by
    obtain ⟨_,_,key,en,_,mi,st,_⟩ := id nm
    obtain ⟨k₁,k₂⟩ := H'.made.known.fns key en f mi st
    refine h.apply H' ⟨H'.made.plain _ k₁,k₂.mono H'.made.plain,fun _ e => ?_⟩ q z S ((S.knows x f nm).2 p' ts N _ g (Nat.le_refl _) (ev (S.knows x f nm).1)) es ap
    cases e; rw [SigMap.act]; exact H'.good.right.fns key en f mi st
  unfold Reread.function at q
  rcases iteRun q with q | q
  · cases q
  have q := readAt q
  cases ho : ownerOf v x with
  | none => rw [ho] at q; cases q
  | some md =>
    obtain ⟨m₁,d₁⟩ := md
    rw [ho] at q
    dsimp only at q
    split at q
    · rename_i none_
      cases hd : doneOf v (baseOf v x m₁ d₁) with
      | none => rw [hd] at q; cases q
      | some f =>
        rw [hd] at q
        obtain ⟨k,e,rfl,mi,st⟩ := doneIn hd
        exact call ⟨m₁,d₁,_,e,ho,mi,st,by rw [ite_eq_left none_]⟩ H q z
    · rename_i some_
      have look : Looks (ts.mapM fun t => do
          let some r ← refOf deep t | Reread.wrong t.pos "expected a type"
          return r) := Looks.mapM (fun t => (refOfLooks _ _).bind fun _ => by split; exact .pure _; exact .wrong) _
      obtain ⟨given,_,_,q⟩ := looksAt look q
      obtain ⟨fits,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => .bind (distinctIn _ _).keeps fun _ => by keeps
      obtain ⟨rs,p₂,sub,q₂⟩ := looksAt (distinctIn _ _) q₁
      obtain ⟨rfl,rfl⟩ := theOne q₂
      have mr := (sub _ (.head _)).resolve_right (by simp)
      obtain ⟨f,mf,c',d',l,q',z'⟩ := fittingRun (fun f => by follows n) p₁ z₁ _ mr
      obtain ⟨key,mk,hd⟩ := List.mem_filterMap.mp mf
      obtain ⟨⟨k,en⟩,mk,hk⟩ := List.mem_filterMap.mp mk
      obtain ⟨_,e,rfl,mi,st⟩ := doneIn hd
      dsimp only at hk
      split at hk
      · rename_i cond
        cases hk
        have nm : Names v x f := ⟨m₁,d₁,_,e,ho,mi,st,by rw [ite_eq_right some_]; exact (Bool.and_eq_true _ _ ▸ cond).1⟩
        obtain ⟨⟨t',a'⟩,e₂,p₃,q₃,z₃⟩ := steps q' z' fun _ => by follows n
        have : (t',a') = (t,a) := by
          dsimp only at q₃
          split at q₃
          · obtain ⟨_,_,_,q₄⟩ := runBind.mp q₃
            obtain ⟨_,_,_,q₅⟩ := runBind.mp q₄
            rcases iteRun q₅ with q | q
            · cases q; rfl
            · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
          · cases q₃; rfl
        cases this
        exact call nm (H.on l) p₃ z₃
      · cases hk
end Surface.Reread
