import Yuta.Surface.Programs
import Yuta.Surface.Structural

/-! **Structural recursion ends.** `Program.right` says what a value of the source
is, if there is one. Here there is one: for a function of a plan
(`Structural.structured`) that was compared, at every list of arguments.

That a match has an arm for its value and that a call fits its function is not
seen from the syntax; it follows from the reading. That calls go down is seen
from the syntax alone. So the proof follows the reader once more (`Halts`), and
the functions follow each other by rank and by the lexicographic order on two sizes
(`Program.halts`). -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt local_ paramName Below)
open Structural

variable {s : Sig} {M : Marks} {all : List Module} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case} {plan : Plan} {rank : Nat} {B : Bounds}
abbrev Vars₀ := List (String × Meaning.Val)

/-! ### Having a value -/

/-- `e` has a value. -/
def Has (all : List Module) (home : String) (ρ : Vars₀) (e : Syn) : Prop := ∃ N o, evalAt all N home ρ e = some o
def Hass (all : List Module) (home : String) (ρ : Vars₀) (xs : List Syn) : Prop := ∃ N ws, xs.mapM (evalAt all N home ρ) = some ws
theorem evalUp {N N' ρ e o} (le : N ≤ N') (h : evalAt all N home ρ e = some o) : evalAt all N' home ρ e = some o := Meaning.mono all le home ρ e o h
theorem evalsUp {N N' ρ} {xs : List Syn} {ws} (le : N ≤ N') (h : xs.mapM (evalAt all N home ρ) = some ws) : xs.mapM (evalAt all N' home ρ) = some ws :=
  Below.mapM (fun a => Meaning.mono all le home ρ a) xs _ h
theorem applyUp {N N' f ws o} (le : N ≤ N') (h : applyAt all N f ws = some o) : applyAt all N' f ws = some o := by
  induction le with
  | refl => exact h
  | step _ ih => exact (Meaning.more all _).2 f ws o ih
theorem Hass.nil {ρ} : Hass all home ρ [] := ⟨0,[],rfl⟩
theorem Hass.cons {ρ x xs} (h : Has all home ρ x) (k : Hass all home ρ xs) : Hass all home ρ (x::xs) := by
  obtain ⟨N,o,h⟩ := h; obtain ⟨N',ws,k⟩ := k
  exact ⟨max N N',o::ws,by rw [List.mapM_cons,evalUp (Nat.le_max_left ..) h,evalsUp (Nat.le_max_right ..) k]; rfl⟩

/-- The parameters `ps` with the values `ws`, as `applyAt` binds them. -/
def pushed : List String → List Meaning.Val → Vars₀ → Vars₀
  | p::ps,w::ws,ρ => pushed ps ws ((p,w)::ρ)
  | _,_,ρ => ρ
theorem applyHas {m b} : ∀ {ps : List String} {ws : List Meaning.Val} {ρ}, ws.length = ps.length → ps ≠ [] → Has all m (pushed ps ws ρ) b → ∃ N o, applyAt all N (.fn m ρ ps b) ws = some o
  | [],_,_,_,ne,_ => (ne rfl).elim
  | _::_,[],_,len,_,_ => by cases len
  | [p],[w],ρ,_,_,⟨N,o,h⟩ => ⟨N+1,o,by rw [applyAt.eq_def]; dsimp only; rw [show evalAt all N m ((p,w)::ρ) b = some o from h]; exact applyNil⟩
  | [_],_::_::_,_,len,_,_ => by simp at len
  | p::q::ps,w::ws,ρ,len,_,h => by
    obtain ⟨N,o,k⟩ := applyHas (ps := q::ps) (ws := ws) (ρ := (p,w)::ρ) (by simpa using len) (by simp) h
    exact ⟨N+1,o,by rw [applyAt.eq_def]; exact k⟩

theorem paramsSized : ∀ {ps : List String} {ws : List Meaning.Val} {ρ ms} {i : Nat}, ws.length = ps.length →
    (∀ w, ws[i]? = some w → sizeOf w ≤ B.1) → (∀ w, ws[i+1]? = some w → sizeOf w ≤ B.2) →
    Sized B ρ ms → Sized B (pushed ps ws ρ) (paramMarks i ps ms)
  | [],[],_,_,_,_,_,_,h => h
  | [],_::_,_,_,_,len,_,_,_ => by cases len
  | _::_,[],_,_,_,len,_,_,_ => by cases len
  | [p],[w],ρ,ms,0,_,k,_,h => .cons (k w rfl) h
  | [_],_::_::_,_,_,0,len,_,_,_ => by simp at len
  | _::_::_,[_],_,_,0,len,_,_,_ => by simp at len
  | p::q::ps,w::v::ws,ρ,ms,0,len,k,l,h => by
    have len' : ws.length = ps.length := by simpa using len
    refine paramsSized (i := ps.length) (ws := ws) len' ?_ ?_ (.cons (l v rfl) (.cons (k w rfl) h))
    all_goals intro u e; rw [List.getElem?_eq_none (by omega)] at e; cases e
  | p::ps,w::ws,ρ,ms,i+1,len,k,l,h =>
    paramsSized (ws := ws) (by simpa using len) (fun u e => k u (by simpa using e))
      (fun u e => l u (by simpa using e)) (.cons trivial h)

theorem evalsLength {f : Syn → Option Meaning.Val} : ∀ {xs : List Syn} {ws}, xs.mapM f = some ws → ws.length = xs.length
  | [],ws,h => by cases h; rfl
  | x::xs,ws,h => by
    rw [List.mapM_cons] at h
    obtain ⟨w,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws',e,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; simp [evalsLength e]
theorem evalsGet {f : Syn → Option Meaning.Val} : ∀ {xs : List Syn} {ws : List Meaning.Val} {i : Nat} {w}, xs.mapM f = some ws → ws[i]? = some w → ∃ x, xs[i]? = some x ∧ f x = some w
  | [],ws,i,w,h,k => by cases h; simp at k
  | x::xs,ws,i,w,h,k => by
    rw [List.mapM_cons] at h
    obtain ⟨w',a,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws',e,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases i with
    | zero => cases k; exact ⟨x,rfl,a⟩
    | succ i => exact evalsGet (i := i) e k

/-! ### Functions that are ready for their arguments -/

/-- With arguments for the parameters `ps` that belong to the type `A`, the body
`b` has a value, if they satisfy `P`. -/
def Ready (s : Sig) (M : Marks) (all : List Module) (m : String) (b : Syn) (P : Vars₀ → Prop) : List String → Vars₀ → Expr → Prop
  | [],ρ,_ => P ρ → Has all m ρ b
  | x::xs,ρ,A => ∀ k m' X C, Ev A (.pi k m' X C) → ∀ w u, Shut u → El s.fams u X → (∀ K, At s M all K w u X) → Ready s M all m b P xs ((x,w)::ρ) (UK2.subst [u] C)
theorem Ready.conv {m b P ps ρ A A'} (h : Ready s M all m b P ps ρ A) (e : Ev A' A) : Ready s M all m b P ps ρ A' := by
  cases ps with
  | nil => exact h
  | cons => exact fun _ _ _ _ e' => h _ _ _ _ (e.symm.trans e')
theorem Ready.any {m b} {ι : Type} {P : ι → Vars₀ → Prop} : ∀ {ps ρ A}, (∀ i, Ready s M all m b (P i) ps ρ A) → Ready s M all m b (fun ρ => ∃ i, P i ρ) ps ρ A
  | [],_,_,h => fun ⟨i,p⟩ => h i p
  | _::_,_,_,h => fun _ _ _ _ e w u sh j a => Ready.any fun i => h i _ _ _ _ e w u sh j a
theorem Ready.given {m b} {P : Vars₀ → Prop} {Q : Prop} : ∀ {ps ρ A}, (Q → Ready s M all m b P ps ρ A) → Ready s M all m b (fun ρ => Q ∧ P ρ) ps ρ A
  | [],_,_,h => fun ⟨q,p⟩ => h q p
  | _::_,_,_,h => fun _ _ _ _ e w u sh j a => Ready.given fun q => h q _ _ _ _ e w u sh j a
theorem Ready.has {m b} {P : Vars₀ → Prop} : ∀ {ps ρ A}, (∀ ws, ws.length = ps.length → Has all m (pushed ps ws ρ) b) → Ready s M all m b P ps ρ A
  | [],_,_,h => fun _ => h [] rfl
  | _::_,_,_,h => fun _ _ _ _ _ w _ _ _ _ => Ready.has fun ws len => h (w::ws) (by simp [len])

/-- What a call of the function `d` of `m` may rest on: a lower rank, or a
smaller argument at the same one. -/
def Lower (rank : Nat) (B : Bounds) (r i : Nat) (d : FnDecl) (ρ : Vars₀) : Prop := ∃ B', (r < rank ∨ r = rank ∧ Prod.Lex Nat.lt Nat.lt B' B) ∧ Sized B' ρ (paramMarks i (d.params.map paramName) [])
/-- The functions that can be called. -/
def Calls (s : Sig) (M : Marks) (all : List Module) (plan : Plan) (rank : Nat) (B : Bounds) (home : String) (θ : SigMap) (v : View) : Prop :=
  ∀ {x f m d b r i}, Names v x f → Meaning.body all home x = some (m,d) → d.body = some b → plan m d.name = some (r,i) →
    Ready s M all m b (Lower rank B r i d) (d.params.map paramName) [] (θ.act f.ty)

/-- All that the values of the variables satisfy. -/
structure Full (s : Sig) (M : Marks) (all : List Module) (plan : Plan) (rank : Nat) (B : Bounds) (home : String) (θ : SigMap) (v : View) (ρ : Vars₀) (ms : Sizes) : Prop where
  sees : ∀ K, Sees s M all home K θ v ρ
  calls : Calls s M all plan rank B home θ v
  marked : Sized B ρ ms
theorem Full.within {ρ ρ' ms ms' vars} (h : Full s M all plan rank B home θ v ρ ms) (e : ∀ K, Env s M all K θ ρ' vars) (k : Sized B (ρ'++ρ) ms') :
    Full s M all plan rank B home θ {v with vars := vars ++ v.vars} (ρ'++ρ) ms' := ⟨fun K => (h.sees K).within (e K),h.calls,k⟩

/-- What every reader says of the values that there are, with the bound `n`. -/
structure Halts (s : Sig) (M : Marks) (all : List Module) (plan : Plan) (rank : Nat) (B : Bounds) (home : String) (n : Nat) : Prop where
  term : ∀ {L θ v c d e want t a ρ ms}, Here s M L θ v c → Wants s (One θ) L want → term n e want v c = .ok ((t,a),d) → d.waiting = [] →
    Structural.ok all plan home rank ms e = true → Full s M all plan rank B home θ v ρ ms → Has all home ρ e
  check : ∀ {L θ v c d e a t ρ ms}, Here s M L θ v c → IsTy s (One θ) L a → check n e a v c = .ok (t,d) → d.waiting = [] →
    Structural.ok all plan home rank ms e = true → Full s M all plan rank B home θ v ρ ms → Has all home ρ e
  lambda : ∀ {L θ v c d p body g t a ρ ms}, Here s M L θ v c → IsTy s (One θ) L g → lambda n p [] body g v c = .ok ((t,a),d) → d.waiting = [] →
    Structural.ok all plan home rank ms body = true → Full s M all plan rank B home θ v ρ ms → Has all home ρ body
  apply : ∀ {L θ v c d p f a xs t b ρ ms}, Here s M L θ v c → Is s (One θ) L f a → apply n p f a xs v c = .ok ((t,b),d) → d.waiting = [] →
    oks all plan home rank ms xs = true → Full s M all plan rank B home θ v ρ ms →
    Hass all home ρ xs ∧ ∀ {N ws m b P} {ps : List String} {ρ₀}, xs.mapM (evalAt all N home ρ) = some ws → ps.length = xs.length →
      Ready s M all m b P ps ρ₀ (θ.act a) → P (pushed ps ws ρ₀) → Has all m (pushed ps ws ρ₀) b
  build : ∀ {L θ v c d p k xs want t a ρ ms}, Here s M L θ v c → Wants s (One θ) L want → build n p k xs want v c = .ok ((t,a),d) → d.waiting = [] →
    oks all plan home rank ms xs = true → Full s M all plan rank B home θ v ρ ms → Hass all home ρ xs
  buildIn : ∀ {L θ v c d p k xs inst t a ρ ms}, Here s M L θ v c → inst ∈ v.w.insts → buildIn n p k xs inst v c = .ok ((t,a),d) → d.waiting = [] →
    oks all plan home rank ms xs = true → Full s M all plan rank B home θ v ρ ms → Hass all home ρ xs
  fields : ∀ {L θ v c d k fs xs seen r ρ ms}, Here s M L θ v c → fs.length = xs.length → IsTele s (One θ) L seen (fs.map (Field.binding k)) →
    fields n k fs xs seen v c = .ok (r,d) → d.waiting = [] → oks all plan home rank ms xs = true → Full s M all plan rank B home θ v ρ ms → Hass all home ρ xs
  function : ∀ {L θ v c d p x ts xs want t a ρ ms}, Here s M L θ v c → function n p x ts xs want v c = .ok ((t,a),d) → d.waiting = [] →
    oks all plan home rank ms xs = true → callOK all plan home rank ms x xs = true → Full s M all plan rank B home θ v ρ ms →
    (x == "refl") = false ∧ ∃ m d b N ws, Meaning.body all home x = some (m,d) ∧ d.body = some b ∧ xs.mapM (evalAt all N home ρ) = some ws ∧
      ws.length = d.params.length ∧ Has all m (pushed (d.params.map paramName) ws []) b
  arms : ∀ {L θ v c d p same x a split want arms t b ρ ms ρ' below e N y}, Here s M L θ v c → Vars s (One θ) L same → Is s (One θ) L x a → Wants s (One θ) L want →
    armsOf n p same x a split want arms v c = .ok ((t,b),d) → d.waiting = [] →
    armsOK all plan home rank ms below e arms = true → Full s M all plan rank B home θ v ρ ms → (∀ K, Env s M all K θ ρ' same) → Sized B (ρ'++ρ) below →
    evalAt all N home ρ e = some y → (∀ K, At s M all K y (θ.act x) (θ.act a)) →
    ∃ more e', Meaning.choose arms y = some (more,e') ∧ Has all home (more++(ρ'++ρ)) e'

theorem Halts.zero : Halts s M all plan rank B home 0 := by
  exact {
    term _ _ q := by cases q
    check _ _ q := by cases q
    lambda _ _ q := by cases q
    apply _ _ q := by cases q
    build _ _ q := by cases q
    buildIn _ _ q := by cases q
    fields _ _ _ q := by cases q
    function _ q := by cases q
    arms _ _ _ _ q := by unfold armsOf at q; cases q }

variable (D : Declared s) (full : s.holes = []) {n : Nat} (h : Halts s M all plan rank B home n)

theorem oksCons {ms x xs} (o : oks all plan home rank ms (x::xs) = true) : Structural.ok all plan home rank ms x = true ∧ oks all plan home rank ms xs = true := by
  simpa [oks] using o

include D full h in
theorem haltApply {p f a xs t b ρ ms} (H : Here s M L θ v c) (i : Is s (One θ) L f a) (q : apply (n+1) p f a xs v c = .ok ((t,b),d)) (z : d.waiting = [])
    (o : oks all plan home rank ms xs = true) (F : Full s M all plan rank B home θ v ρ ms) :
    Hass all home ρ xs ∧ ∀ {N ws m b P} {ps : List String} {ρ₀}, xs.mapM (evalAt all N home ρ) = some ws → ps.length = xs.length →
      Ready s M all m b P ps ρ₀ (θ.act a) → P (pushed ps ws ρ₀) → Has all m (pushed ps ws ρ₀) b := by
  unfold Reread.apply at q
  split at q
  · refine ⟨.nil,fun {N ws m b P ps ρ₀} es len r k => ?_⟩
    cases es
    obtain rfl := List.length_eq_zero_iff.mp len
    exact r k
  · rename_i x xs
    obtain ⟨ox,os⟩ := oksCons o
    obtain ⟨a',ka,ea,q⟩ := settleAt_ H i.type q
    split at q
    · rename_i k u y C
      have i' := i.one ka ea
      obtain ⟨kd,_⟩ := i'.ty.dom H.closed
      obtain ⟨⟨r,b'⟩,e₁,p₁,q,z₁⟩ := steps q z fun _ => by follows n
      have H₁ := H.on ((keep n).term _ _ _ _ _ _ p₁)
      have ir := TermIs.at ((reads D full n).term _ _ H.made (kd.want.on toNow)) H p₁ z₁
      dsimp only at q
      obtain ⟨_,_,e₂,q⟩ := settleAt_ H₁ ir.type q
      obtain ⟨_,_,e₃,q⟩ := settleAt_ H₁ kd.live q
      split at q
      · rename_i e'; cases eq_of_beq e'
        have ir' := ir.one kd.live (e₂.trans e₃.symm)
        have next := ir'.sub H.closed i'
        have ty : θ.act (UK2.subst [r] C) = UK2.subst [θ.act r] (θ.act C) := SigMap.actSub (H.closed θ rfl) ..
        obtain ⟨here,rest⟩ := h.apply H₁ next q z os F
        refine ⟨.cons (h.term H kd.want p₁ z₁ ox F) here,fun {N ws m b P ps ρ₀} es len R k => ?_⟩
        rw [List.mapM_cons] at es
        obtain ⟨wx,ex,es₁⟩ := Option.bind_eq_some_iff.mp es
        obtain ⟨ws',es',e⟩ := Option.bind_eq_some_iff.mp es₁
        cases e
        cases ps with
        | nil => cases len
        | cons p₀ ps =>
          have jx : ∀ K, At s M all K wx (θ.act r) (θ.act y) := fun K =>
            ((speaks D full n).term H kd.want p₁ z₁ (F.sees (K+cost N)) ex).conv (.refl _) (e₃.trans e₂.symm)
          refine rest (ps := ps) (ρ₀ := (p₀,wx)::ρ₀) es' (by simpa using len) ?_ k
          rw [ty]
          exact R _ _ _ _ (by have := agreeEv ▸ ea; rwa [SigMap.act.eq_def θ (.pi _ _ y C)] at this) wx _ (H.good.shut ir.live) (ir'.mean θ rfl) jx
      · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
    · cases q

include D full h in
theorem haltCheck {e a t ρ ms} (H : Here s M L θ v c) (k : IsTy s (One θ) L a) (q : check (n+1) e a v c = .ok (t,d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms e = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ e := by
  unfold Reread.check at q
  obtain ⟨⟨u,b⟩,e₁,p,q,z₁⟩ := steps q z fun _ => by follows n
  exact h.term H k.want p z₁ o F

include h in
theorem haltLambda {p body g t a ρ ms} (H : Here s M L θ v c) (k : IsTy s (One θ) L g) (q : lambda (n+1) p [] body g v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms body = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ body := by
  unfold Reread.lambda at q
  obtain ⟨r,e₁,p₁,q,z₁⟩ := steps q z fun _ => .pure _
  exact h.check H k p₁ z₁ o F

include D full h in
theorem haltFields {k fs xs seen r ρ ms} (H : Here s M L θ v c) (len : fs.length = xs.length) (t : IsTele s (One θ) L seen (fs.map (Field.binding k)))
    (q : fields (n+1) k fs xs seen v c = .ok (r,d)) (z : d.waiting = []) (o : oks all plan home rank ms xs = true) (F : Full s M all plan rank B home θ v ρ ms) : Hass all home ρ xs := by
  unfold Reread.fields at q
  split at q
  · rename_i f fs x xs
    obtain ⟨ox,os⟩ := oksCons o
    rw [List.map_cons] at t
    have ty := t.head H.closed
    obtain ⟨u,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
    have H₁ := H.on ((keep n).check _ _ _ _ _ _ p₁)
    have j := typedCheck D full H ty p₁ z₁
    exact .cons (h.check H ty p₁ z₁ ox F) (h.fields H₁ (by simpa using len) (t.tail H.closed j) q₁ z os F)
  · rename_i no
    cases xs with
    | nil => exact .nil
    | cons => cases fs with
      | nil => cases len
      | cons => exact (no _ _ _ _ rfl rfl).elim

include D full h in
theorem haltBuildIn {p cn xs inst t a ρ ms} (H : Here s M L θ v c) (mi : inst ∈ v.w.insts) (q : buildIn (n+1) p cn xs inst v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : oks all plan home rank ms xs = true) (F : Full s M all plan rank B home θ v ρ ms) : Hass all home ρ xs := by
  unfold Reread.buildIn at q
  cases tag : inst.ctors.find? (·.1 == cn) with
  | none => rw [tag] at q; cases q
  | some p₀ =>
    obtain ⟨x₁,j⟩ := p₀
    rw [tag] at q
    dsimp only at q
    have shown := tagShown H.made mi tag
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
        exact h.fields H (eq_of_beq len) ((rowTele D full (P := One θ) H.made at_ shown hr).on H.toOne) p₁ z₁ o F
      · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p

include h in
theorem haltBuild {p cn xs want t a ρ ms} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : build (n+1) p cn xs want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : oks all plan home rank ms xs = true) (F : Full s M all plan rank B home θ v ρ ms) : Hass all home ρ xs := by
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
        exact h.buildIn H (instAt hi).1 q z o F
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
      exact h.buildIn (H.on l) (List.mem_filter.mp mi).1 q' z' o F

include D full h in
theorem haltArms {p same x a split want arms t b ρ ms ρ' below e N y} (H : Here s M L θ v c) (vs : Vars s (One θ) L same) (j : Is s (One θ) L x a) (w : Wants s (One θ) L want)
    (q : armsOf (n+1) p same x a split want arms v c = .ok ((t,b),d)) (z : d.waiting = [])
    (o : armsOK all plan home rank ms below e arms = true) (F : Full s M all plan rank B home θ v ρ ms) (E : ∀ K, Env s M all K θ ρ' same) (mk : Sized B (ρ'++ρ) below)
    (ev : evalAt all N home ρ e = some y) (J : ∀ K, At s M all K y (θ.act x) (θ.act a)) :
    ∃ more e', Meaning.choose arms y = some (more,e') ∧ Has all home (more++(ρ'++ρ)) e' := by
  unfold Reread.armsOf at q
  dsimp only at q
  split at q
  · rename_i q₀ body arms
    obtain ⟨r,e₁,p₁,q₁,z₁⟩ := steps q z fun r => by cases r <;> follows n
    have H₁ := H.on ((keep n).bindPat _ _ _ _ _ _ _ p₁)
    have first := fun K => (speaks (home := home) D full n).bindPat H j p₁ z₁ (J K)
    simp only [armsOK,Bool.and_eq_true] at o
    simp only [Meaning.choose,List.findSome?_cons]
    cases r with
    | none =>
      rw [(first 0).1 rfl]
      exact h.arms H₁ vs j w q₁ z o.2 F E mk ev J
    | some vars =>
      obtain ⟨m₁,f₁,_⟩ := (first 0).2 _ rfl
      have E₁ : ∀ K, Env s M all K θ m₁ vars := fun K => by
        obtain ⟨m₂,f₂,E₂⟩ := (first K).2 _ rfl
        cases f₁.symm.trans f₂; exact E₂
      rw [f₁]
      refine ⟨m₁,body,rfl,?_⟩
      have typed := VarsIs.at ((reads D full n).bindPat _ _ _ H.made (j.on toNow)) H p₁ z₁
      have go : Reread.within (vars ++ same) (term n body want) v e₁ = .ok ((t,b),d) → Has all home (m₁++(ρ'++ρ)) body := fun q => by
        have mk' := (boundSized F.marked q₀ ev f₁).append mk
        rw [← List.append_assoc] at mk' ⊢
        exact h.term (H₁.within (typed.append vs)) w q z o.1 (F.within (fun K => (E₁ K).append (E K)) mk')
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
  · -- No arm is left: the reading does not end.
    obtain ⟨a',ka,ea,q⟩ := settleAt_ H j.type q
    exfalso
    have no : ∀ {α} {r : α × Case}, (unreachable : R α) v c ≠ .ok r := unreachableOk
    split at q
    · rename_i k ix
      have q := readAt q
      cases hi : v.w.instOf k ix with
      | none => rw [show World.instOf v.w k ix = none from hi] at q; cases q
      | some inst =>
        rw [show World.instOf v.w k ix = some inst from hi] at q
        obtain ⟨_,_,_,q⟩ := looksAt (Quiet.ofE _) (getAt q)
        rcases iteRun q with q | q
        · obtain ⟨_,_,p,_⟩ := runBind.mp q; exact no p
        · cases q
    · cases q

include h in
theorem haltFunction {p x ts xs want t a ρ ms} (H : Here s M L θ v c) (q : function (n+1) p x ts xs want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : oks all plan home rank ms xs = true) (co : callOK all plan home rank ms x xs = true) (F : Full s M all plan rank B home θ v ρ ms) :
    (x == "refl") = false ∧ ∃ m d b N ws, Meaning.body all home x = some (m,d) ∧ d.body = some b ∧ xs.mapM (evalAt all N home ρ) = some ws ∧
      ws.length = d.params.length ∧ Has all m (pushed (d.params.map paramName) ws []) b := by
  -- A function that the name can mean.
  have call : ∀ {f c' e t a}, Names v x f → Here s M L θ v c' → apply n p (.global f.key) f.ty xs v c' = .ok ((t,a),e) → e.waiting = [] →
      (x == "refl") = false ∧ ∃ m d b N ws, Meaning.body all home x = some (m,d) ∧ d.body = some b ∧ xs.mapM (evalAt all N home ρ) = some ws ∧
        ws.length = d.params.length ∧ Has all m (pushed (d.params.map paramName) ws []) b := fun {f c' e t a} nm H' q z => by
    obtain ⟨_,_,key,en,_,mi,st,_⟩ := id nm
    obtain ⟨k₁,k₂⟩ := H'.made.known.fns key en f mi st
    obtain ⟨⟨N,ws,es⟩,rest⟩ := h.apply H' ⟨H'.made.plain _ k₁,k₂.mono H'.made.plain,fun _ e => by cases e; rw [SigMap.act]; exact H'.good.right.fns key en f mi st⟩ q z o F
    refine ⟨((F.sees 0).knows x f nm).1,?_⟩
    unfold callOK at co
    split at co
    · cases co
    · rename_i m d hb
      split at co
      · cases co
      · rename_i r i hp
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at co
        obtain ⟨⟨hs,len⟩,low⟩ := co
        obtain ⟨b,db⟩ := Option.isSome_iff_exists.mp hs
        refine ⟨m,d,b,N,ws,hb,db,es,(evalsLength es).trans len,?_⟩
        refine rest (ps := d.params.map paramName) (ρ₀ := []) es (by simp [len]) (F.calls nm hb db hp) ?_
        have size : ws.length = (d.params.map paramName).length := by simp [evalsLength es,len]
        have big : ∀ (i : Nat) w, ws[i]? = some w → sizeOf w ≤ sizeOf ws :=
          fun _ _ e => Nat.le_of_lt (sizeMem (List.mem_of_getElem? e))
        have marked : ∀ (i : Nat) m, xs[i]?.map (markOf ms) = some m →
            ∃ w, ws[i]? = some w ∧ m.holds B w := by
          intro i m part
          obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp part
          obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (show ws[i]?.isSome from by
            simp [evalsLength es,(List.getElem?_eq_some_iff.mp hy).1])
          obtain ⟨x,hx,ew⟩ := evalsGet es hw
          cases hx.symm.trans hy
          exact ⟨w,hw,markHolds F.marked ew⟩
        rcases low with low | ⟨same,part | ⟨whole,sub⟩⟩
        · exact ⟨(sizeOf ws,sizeOf ws),.inl low,paramsSized size (big i) (big _) .nil⟩
        · obtain ⟨w,hw,small⟩ := marked _ _ part
          exact ⟨(sizeOf w,sizeOf ws),.inr ⟨same,.left _ _ small⟩,
            paramsSized size (fun u e => by cases hw.symm.trans e; exact Nat.le_refl _) (big _) .nil⟩
        · obtain ⟨w,hw,le⟩ := marked _ _ whole
          obtain ⟨v,hv,small⟩ := marked _ _ sub
          exact ⟨(B.1,sizeOf v),.inr ⟨same,.right _ small⟩,paramsSized size
            (fun u e => by cases hw.symm.trans e; exact le)
            (fun u e => by cases hv.symm.trans e; exact Nat.le_refl _) .nil⟩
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
        exact call nm (H.on l) p₃ z₃
      · cases hk

/-! ### Terms -/

theorem localNone {ρ : Vars₀} {ms x ts} (k : Sized B ρ ms) (h : local_ ms x ts = none) : local_ ρ x ts = none := by
  have := k.locals (x := x) (ts := ts)
  rw [h] at this
  exact Option.isSome_eq_false_iff.mp this |> Option.isNone_iff_eq_none.mp

/-- A name of a declaration, without variables around it. -/
theorem nameHas {x ts m d b p ρ} (l : local_ ρ x ts = none) (nr : (x == "refl" && ts.isEmpty) = false) (nu : isUpper x = false)
    (hb : Meaning.body all home x = some (m,d)) (db : d.body = some b) (k : d.params = [] → Has all m [] b) :
    ∃ N o, evalAt all N home ρ (.name p x ts) = some o ∧ (d.params ≠ [] → o = .fn m [] (d.params.map paramName) b) ∧ (d.params = [] → ∃ N, evalAt all N m [] b = some o) := by
  cases he : d.params with
  | nil =>
    obtain ⟨N,o,k⟩ := k he
    refine ⟨N+1,o,?_,fun e => (e rfl).elim,fun _ => ⟨N,k⟩⟩
    rw [evalAt.eq_def]; dsimp only; rw [l]; dsimp only
    rw [ite_eq_right (by simp [nr]),ite_eq_right (by simp [nu]),hb]
    simp [db,he,k]
  | cons a as =>
    refine ⟨1,_,?_,fun _ => rfl,fun e => by cases e⟩
    rw [evalAt.eq_def]; dsimp only; rw [l]; dsimp only
    rw [ite_eq_right (by simp [nr]),ite_eq_right (by simp [nu]),hb]
    simp [db,he]

include h in
theorem haltName {p x ts want t a ρ ms} (H : Here s M L θ v c) (q : term (n+1) (.name p x ts) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms (.name p x ts) = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ (.name p x ts) := by
  cases l : local_ ρ x ts with
  | some w => exact ⟨1,w,by rw [evalAt.eq_def]; dsimp only; rw [l]⟩
  | none =>
  have l' : local_ ms x ts = none := by
    have := F.marked.locals (x := x) (ts := ts)
    rw [l] at this
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp this.symm)
  simp only [Structural.ok,l',Option.isSome_none,Bool.false_or,Bool.or_eq_true] at o
  by_cases r : (x == "refl" && ts.isEmpty) = true
  · exact ⟨1,.proof,by rw [evalAt.eq_def]; dsimp only; rw [l]; dsimp only; rw [ite_eq_left r]⟩
  have r := Bool.eq_false_iff.mpr r
  by_cases up : isUpper x = true
  · exact ⟨1,.con x [],by rw [evalAt.eq_def]; dsimp only; rw [l]; dsimp only; rw [ite_eq_right (by simp [r]),ite_eq_left up]⟩
  have up := Bool.eq_false_iff.mpr up
  rw [r,up] at o
  simp only [Bool.false_eq_true,or_false,false_or] at o
  split at o
  · cases o
  rename_i m d₀ hb
  simp only [Bool.and_eq_true,Bool.or_eq_true] at o
  obtain ⟨hs,o⟩ := o
  obtain ⟨b,db⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨N,o,e,_⟩ := nameHas (ρ := ρ) (p := p) l r up hb db fun he => by
    have co := o.resolve_left (by simp [he])
    have rest : function n p x ts [] want v c = .ok ((t,a),d) → Has all m [] b := fun q => by
      obtain ⟨_,m',d',b',N,ws,hb',db',es,len,k⟩ := h.function H q z rfl co F
      cases hb.symm.trans hb'
      cases db.symm.trans db'
      cases es
      rw [he] at k; exact k
    unfold Reread.term at q
    dsimp only at q
    split at q
    · rename_i e
      have q := readAt q
      rcases sameLocal (x := x) (ts := ts) (F.sees 0).env with ⟨_,l'⟩ | ⟨_,_,_,l',_⟩
      · rw [l' e] at q; exact rest q
      · rw [l] at l'; cases l'
    · exact rest q
  exact ⟨N,o,e⟩

include D full h in
theorem haltCall {p p' x ts xs want t a ρ ms} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.call p (.name p' x ts) xs) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms (.call p (.name p' x ts) xs) = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ (.call p (.name p' x ts) xs) := by
  simp only [Structural.ok,Bool.and_eq_true] at o
  obtain ⟨⟨lm,os⟩,o⟩ := o
  have l : local_ ρ x ts = none := localNone F.marked (Option.isNone_iff_eq_none.mp lm)
  unfold Reread.term at q
  dsimp only at q
  have rest : (if special "absurd" x ts xs = true then (do
        let [x] := xs | Reread.wrong p "absurd needs an equation"
        let (_,_,.intro _ i _,.intro _ j _) ← equation p "absurd needs an equation" (← term n x none).2 | Reread.wrong p "absurd needs two constructors"
        if i == j then Reread.wrong p "absurd needs two different constructors"
        return ← unreachable)
      else if isUpper x = true then build n p' x xs want else function n p' x ts xs want : R (Expr × Expr)) v c = .ok ((t,a),d) → Has all home ρ (.call p (.name p' x ts) xs) := fun q => by
    split at q
    · exfalso
      cases xs with
      | nil => cases q
      | cons x₀ r =>
      cases r with
      | cons => cases q
      | nil =>
      · obtain ⟨⟨_,_⟩,_,_,q⟩ := runBind.mp q
        obtain ⟨⟨_,_,x₁,x₂⟩,_,_,q⟩ := runBind.mp q
        dsimp only at q
        cases x₁ <;> first
          | (cases q; done)
          | (cases x₂ <;> first
              | (cases q; done)
              | (rcases iteRun q with q | q <;> first | (cases q; done) | (obtain ⟨_,_,p,_⟩ := runBind.mp q; first | (cases p; done) | exact unreachableOk p) | exact unreachableOk q))
    · rename_i nab
      have nab := Bool.eq_false_iff.mpr nab
      split at q
      · rename_i up
        have inj : special "inject" x ts xs = false := by
          cases i : special "inject" x ts xs with
          | false => rfl
          | true => simp only [special,Bool.and_eq_true] at i; cases eq_of_beq i.1.1; exact (show ¬ isUpper "inject" = true by decide) up |>.elim
        obtain ⟨N,ws,es⟩ := h.build H w q z os F
        refine ⟨N+1,.con x ws,?_⟩
        rw [evalAt.eq_def]; dsimp only
        simp [l,nab,inj,up,es]
      · rename_i up
        have up := Bool.eq_false_iff.mpr up
        have inj : special "inject" x ts xs = false := by
          cases i : special "inject" x ts xs with
          | false => rfl
          | true =>
            cases n with
            | zero => cases q
            | succ n => unfold Reread.function at q; rw [ite_eq_left i] at q; cases q
        have co : callOK all plan home rank ms x xs = true := by simpa [nab,inj,up] using o
        obtain ⟨nr,m,g,b,N,ws,hb,db,es,len,k⟩ := h.function H q z os co F
        obtain ⟨N₁,f,ev,cl,op⟩ := nameHas (p := p') (ts := ts) l (by simp [nr]) up hb db fun e => by
          rw [e] at len k
          cases List.length_eq_zero_iff.mp len
          exact k
        have ap : ∃ N o, applyAt all N f ws = some o := by
          by_cases e : g.params = []
          · rw [e] at len
            cases List.length_eq_zero_iff.mp len
            exact ⟨0,f,applyNil⟩
          · rw [cl e]; exact applyHas (by simpa using len) (by simpa using e) k
        obtain ⟨N₂,o,ap⟩ := ap
        refine ⟨max N (max N₁ N₂)+1,o,?_⟩
        rw [evalAt.eq_def]; dsimp only
        simp only [l,nab,inj,up,nr,Option.isNone_none,Bool.true_and,Bool.false_eq_true,ite_false]
        rw [evalUp (by omega : N₁ ≤ _) ev,evalsUp (by omega : N ≤ _) es]
        exact applyUp (by omega) ap
  split at q
  · rename_i e
    have q := readAt q
    rcases sameLocal (x := x) (ts := ts) (F.sees 0).env with ⟨_,l'⟩ | ⟨_,_,_,l',_⟩
    · rw [l' e] at q; exact rest q
    · rw [l] at l'; cases l'
  · exact rest q

include D full h in
theorem haltBind {p u q₀ ty x b want t a ρ ms} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.bind p u q₀ ty x b) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms (.bind p u q₀ ty x b) = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ (.bind p u q₀ ty x b) := by
  simp only [Structural.ok,Bool.and_eq_true] at o
  have rest : ∀ {t₁ a₁ e}, Here s M L θ v e → Is s (One θ) L t₁ a₁ → Has all home ρ x →
      (∀ {N y}, evalAt all N home ρ x = some y → ∀ K, At s M all K y (θ.act t₁) (θ.act a₁)) → (do
        let some vars ← bindPat n q₀ t₁ a₁ | Reread.wrong q₀.pos "the pattern does not fit"
        Reread.within vars (term n b want) : R (Expr × Expr)) v e = .ok ((t,a),d) → Has all home ρ (.bind p u q₀ ty x b) := fun {t₁ a₁ e} H₁ j ⟨N,y,ex⟩ J q => by
    obtain ⟨r,e₂,p₂,q₂,z₂⟩ := steps q z fun r => by cases r <;> follows n
    have H₂ := H₁.on ((keep n).bindPat _ _ _ _ _ _ _ p₂)
    cases r with
    | none => cases q₂
    | some vars =>
      have fit := fun K => ((speaks (home := home) D full n).bindPat H₁ j p₂ z₂ (J ex K)).2 _ rfl
      obtain ⟨m₁,f₁,_⟩ := fit 0
      have E : ∀ K, Env s M all K θ m₁ vars := fun K => by obtain ⟨m₂,f₂,E⟩ := fit K; cases f₁.symm.trans f₂; exact E
      have vs := VarsIs.at ((reads D full n).bindPat _ _ _ H₁.made (j.on toNow)) H₁ p₂ z₂
      obtain ⟨N',r,er⟩ := h.term (H₂.within vs) w q₂ z o.2 (F.within E ((boundSized F.marked q₀ ex f₁).append F.marked))
      refine ⟨max N N'+1,r,?_⟩
      rw [evalAt.eq_def]; dsimp only
      rw [evalUp (Nat.le_max_left ..) ex]
      simp only [Option.bind_eq_bind,Option.bind_some,f₁]
      exact evalUp (Nat.le_max_right ..) er
  unfold Reread.term at q
  dsimp only at q
  cases ty with
  | some ty =>
    dsimp only at q
    obtain ⟨a₂,e₂,p₂,q₂,z₂⟩ := steps q z fun _ => by follows n
    obtain ⟨t₂,e₃,p₃,q₃,z₃⟩ := steps q₂ z fun _ => by follows n
    have k := TypeIs.at ((reads D full n).type _ H.made) H p₂ z₂
    have H₂ := H.on ((keep n).type _ _ _ _ _ p₂)
    exact rest (H₂.on ((keep n).check _ _ _ _ _ _ p₃)) (typedCheck D full H₂ k p₃ z₃) (h.check H₂ k p₃ z₃ o.1 F)
      (fun {N _} ex K => (speaks D full n).check H₂ k p₃ z₃ (F.sees (K+cost N)) ex) q₃
  | none =>
    dsimp only at q
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
    exact rest (H.on ((keep n).term _ _ _ _ _ _ p₁)) (typedTerm D full H .none p₁ z₁) (h.term H .none p₁ z₁ o.1 F)
      (fun {N _} ex K => (speaks D full n).term H .none p₁ z₁ (F.sees (K+cost N)) ex) q₁

include D full h in
theorem haltCases {p x eq arms want t a ρ ms} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.cases p x eq arms) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms (.cases p x eq arms) = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ (.cases p x eq arms) := by
  simp only [Structural.ok,Bool.and_eq_true] at o
  unfold Reread.term at q
  dsimp only at q
  obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
  have H₁ := H.on ((keep n).term _ _ _ _ _ _ p₁)
  have j := typedTerm D full H .none p₁ z₁
  obtain ⟨N,y,ex⟩ := h.term H .none p₁ z₁ o.1 F
  have J : ∀ K, At s M all K y (θ.act t₁) (θ.act a₁) := fun K => (speaks D full n).term H .none p₁ z₁ (F.sees (K+cost N)) ex
  have done : ∀ {ρ'}, (if eq == "" then [] else [(eq,Meaning.Val.proof)]) = ρ' → (∃ more e', Meaning.choose arms y = some (more,e') ∧ Has all home (more++(ρ'++ρ)) e') → Has all home ρ (.cases p x eq arms) := by
    rintro _ rfl ⟨more,e',ch,N',r,er⟩
    refine ⟨max N N'+1,r,?_⟩
    rw [evalAt.eq_def]; dsimp only
    rw [evalUp (Nat.le_max_left ..) ex]
    simp only [Option.bind_eq_bind,Option.bind_some,ch]
    rw [List.append_assoc]
    exact evalUp (Nat.le_max_right ..) er
  have o₂ := o.2
  dsimp only at q₁
  split at q₁
  · rename_i e'
    rw [ite_eq_left (by simpa using e')] at o₂
    exact done (by rw [ite_eq_left e']) (h.arms (ρ' := []) H₁ (fun _ i => by cases i) j w q₁ z o₂ F (fun _ => .nil) F.marked ex J)
  · rename_i e'
    rw [ite_eq_right (by simpa using e')] at o₂
    obtain ⟨t₂,kt,et,q₂⟩ := settleAt_ H₁ j.live q₁
    obtain ⟨a₂,ka,ea,q₃⟩ := settleAt_ H₁ j.type q₂
    obtain ⟨⟨k,ix⟩,p₂,_,q₄⟩ := looksAt (equalityLooks _ _) q₃
    have j' := (j.even kt fun _ e => e ▸ et).one ka ea
    obtain ⟨_,ek,⟨⟨b,f⟩,at_⟩,k'⟩ := equalityIs D full (P := One θ) H₁.made (j'.ty.on toNow) p₂
    have r := (eqRefl D full H₁.made at_ ek (k' _ _ (j'.on toNow) (j'.on toNow))).on H₁.toOne
    exact done (by rw [ite_eq_right e']) (h.arms (ρ' := [(eq,.proof)]) H₁ (oneVar r) j w q₄ z o₂ F (fun _ => .cons (reflAt H₁ ek at_ (.refl _)) .nil) (.cons trivial F.marked) ex J)

include D full h in
theorem haltTuple {p a₀ b want t a ρ ms} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.tuple p a₀ b) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms (.tuple p a₀ b) = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ (.tuple p a₀ b) := by
  obtain ⟨p₀,u₀,x₀,ty⟩ := a₀
  cases ty with
  | none => cases o
  | some x =>
  simp only [Structural.ok,Bool.and_eq_true] at o
  have done : Has all home ρ x → Has all home ρ b → Has all home ρ (.tuple p (.mk p₀ u₀ x₀ (some x)) b) := fun ⟨N,y,ex⟩ ⟨N',y',eb⟩ => by
    refine ⟨max N N'+1,.pair y y',?_⟩
    rw [evalAt.eq_def]; dsimp only
    show (some x).bind _ = _
    simp only [Option.bind_some]
    rw [evalUp (Nat.le_max_left ..) ex,evalUp (Nat.le_max_right ..) eb]; rfl
  unfold Reread.term at q
  dsimp only [Param.ty] at q
  cases want with
  | some g =>
    dsimp only at q
    obtain ⟨g',kg,eg,q⟩ := settleAt_ H (w g rfl).live q
    split at q
    · rename_i b₁ b₂ A B
      obtain ⟨kA,kB⟩ := ((w g rfl).one kg eg).parts H.closed
      obtain ⟨u,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
      obtain ⟨r,e₂,p₂,q₂,z₂⟩ := steps q₁ z fun _ => .pure _
      have H₁ := H.on ((keep n).check _ _ _ _ _ _ p₁)
      have j := typedCheck D full H kA p₁ z₁
      exact done (h.check H kA p₁ z₁ o.1 F) (h.check H₁ (kB _ j) p₂ z₂ o.2 F)
    · cases q
  | none =>
    dsimp only at q
    have mode : ∀ (w : World) a, Keeps (do return if shareShape w.env.data (← Reread.settle a) then reuse else lin : R YutaUsage.Mode) :=
      fun _ a => (Looks.bind (Quiet.looks (.settle _)) fun _ => .pure _).keeps
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => .bind ((keep n).term _ _) fun _ => .bind Quiet.read.keeps fun _ => .bind (mode _ _) fun _ => .bind (mode _ _) fun _ => .pure _
    obtain ⟨⟨t₂,a₂⟩,e₂,p₂,q₂,z₂⟩ := steps q₁ z fun _ => .bind Quiet.read.keeps fun _ => .bind (mode _ _) fun _ => .bind (mode _ _) fun _ => .pure _
    exact done (h.term H .none p₁ z₁ o.1 F) (h.term (H.on ((keep n).term _ _ _ _ _ _ p₁)) .none p₂ z₂ o.2 F)

include D full h in
theorem haltRewrite {p back e b want t a ρ ms} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) (.rewrite p back e b) want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms (.rewrite p back e b) = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ (.rewrite p back e b) := by
  simp only [Structural.ok] at o
  unfold Reread.term at q
  cases want with
  | none => cases q
  | some g =>
    dsimp only at q
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁,z₁⟩ := steps q z fun _ => by follows n
    have H₁ := H.on ((keep n).term _ _ _ _ _ _ p₁)
    have j := typedTerm D full H .none p₁ z₁
    obtain ⟨⟨k,ix,x,y⟩,p₂,_,q₂⟩ := looksAt (equationLooks _ _ _) q₁
    obtain ⟨ek,⟨⟨_,_⟩,at_⟩,k',ag⟩ := equationIs (P := One θ) H₁.made (j.ty.on toNow) p₂
    have says := eqSays D full H₁.made at_ ek ((j.on toNow).conv k'.live ag) θ ⟨rfl,H₁.good⟩
    have lx : In L 0 x ∧ In L 0 y := ⟨Ins.mem k'.live (by simp),Ins.mem k'.live (by simp)⟩
    have go : ∀ {x y}, In L 0 y → Agree θ x y → (do return (← check n b (replace x y 0 (← Reread.settle g)),g) : R (Expr × Expr)) v e₁ = .ok ((t,a),d) →
        Has all home ρ b := fun {x y} ly e q => by
      obtain ⟨g',kg,eg,q⟩ := settleAt_ H₁ (w g rfl).live q
      obtain ⟨r,e₂,p₃,q₃,z₃⟩ := steps q z fun _ => .pure _
      have e' : Agree θ g' (replace x y 0 g') := replaceSame (H.closed θ rfl) e g' 0
      exact h.check H₁ ((w _ rfl).one (replaceIn ly (Nat.le_refl _) kg) (eg.trans e')) p₃ z₃ o F
    have : Has all home ρ b := by
      dsimp only at q₂
      cases back with
      | true => exact go lx.1 says.symm q₂
      | false => exact go lx.2 says q₂
    obtain ⟨N,r,er⟩ := this
    exact ⟨N+1,r,by rw [evalAt.eq_def]; exact er⟩

include D full h in
theorem haltTerm {e want t a ρ ms} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term (n+1) e want v c = .ok ((t,a),d)) (z : d.waiting = [])
    (o : Structural.ok all plan home rank ms e = true) (F : Full s M all plan rank B home θ v ρ ms) : Has all home ρ e := by
  cases e with
  | name p x ts => exact haltName h H q z o F
  | call p f xs =>
    cases f with
    | name q' x ts => exact haltCall D full h H w q z o F
    | _ => simp [Structural.ok] at o
  | bind p u q₀ ty x b => exact haltBind D full h H w q z o F
  | cases p x eq arms => exact haltCases D full h H w q z o F
  | lam p ps body =>
    cases ps with
    | cons => simp [Structural.ok] at o
    | nil =>
    unfold Reread.term at q
    cases want with
    | none => cases q
    | some g =>
      obtain ⟨N,r,er⟩ := h.lambda H (w g rfl) q z (by simpa [Structural.ok] using o) F
      exact ⟨N+1,r,by rw [evalAt.eq_def]; exact er⟩
  | tuple p a₀ b => exact haltTuple D full h H w q z o F
  | rewrite p back e b => exact haltRewrite D full h H w q z o F
  | _ => simp [Structural.ok] at o

include D full in
/-- **What is read has a value**, if it is structural and what it calls has values. -/
theorem halts : ∀ n, Halts s M all plan rank B home n
  | 0 => .zero
  | n+1 => by
    have h := halts n
    exact {
      term H w q z := haltTerm D full h H w q z
      check H k q z := haltCheck D full h H k q z
      lambda H k q z := haltLambda h H k q z
      apply H i q z := haltApply D full h H i q z
      build H w q z := haltBuild h H w q z
      buildIn H i q z := haltBuildIn D full h H i q z
      fields H l t q z := haltFields D full h H l t q z
      function H q z := haltFunction h H q z
      arms H vs j w q z := haltArms D full h H vs j w q z }

/-! ### Functions -/

theorem Calls.on {home} (H : Here s M L θ v c) (e : Ext L θ θ') (h : Calls s M all plan rank B home θ v) : Calls s M all plan rank B home θ' v := fun {x f m d b r i} nm hb db hp => by
  obtain ⟨_,_,key,en,_,mi,st,_⟩ := id nm
  obtain ⟨_,k⟩ := H.made.known.fns key en f mi st
  rw [e.act (k.mono H.made.plain)]
  exact h nm hb db hp

include D full in
/-- A function that was compared is ready for its arguments, if what it calls is. -/
theorem enterReady {p name own m b θ₀ c₀ ms} (H₀ : Here s M Plain θ₀ own c₀) (o : Structural.ok all plan m rank ms b = true)
    (rest : ∀ vars a t e y, everywhere 256 (sameBody p name b a t) {own with vars} e = .ok y → Rests s {own with vars} b a)
    (kn : ∀ J, Knows s M all m J θ₀ own) (calls : Calls s M all plan rank B m θ₀ own) :
    ∀ {xs a t vars u c L θ ρ y}, Ext Plain θ₀ θ → Here s M L θ u c → Here s M L θ {own with vars} c → c.waiting = [] →
      IsTy s (One θ) L a → In L 0 t → enter p name own b xs a t vars u c = .ok y → (∀ K, Env s M all K θ ρ vars) →
      Ready s M all m b (fun ρ => Sized B ρ ms) xs ρ (θ.act a) := by
  intro xs
  induction xs with
  | nil =>
    intro a t vars u c L θ ρ y ext Hu H still ka kt q E size
    have q : everywhere 256 (sameBody p name b a t) {own with vars} c = .ok y := q
    obtain ⟨e,r,d,L',θ',q',z,w,x,m',g',fams,_⟩ := compared D full q still H.made H.good kt ka.live (ka.mean θ rfl) (rest _ _ _ _ _ q)
    have H' : Here s M L' θ' {own with vars} e := ⟨m',g',by rw [fams]; exact H.marked.on x.fam⟩
    have k' : IsTy s (One θ') L' a := ⟨ka.live.mono w,fun _ e => by cases e; rw [x.act ka.live]; exact ka.mean θ rfl⟩
    have S : ∀ K, Sees s M all m K θ {own with vars} ρ := fun K => ⟨E K,show Knows s M all m K θ own from Knows.on H₀ ext (kn K)⟩
    have C : Calls s M all plan rank B m θ {own with vars} := show Calls s M all plan rank B m θ own from Calls.on H₀ ext calls
    exact (halts D full deep).check H' k' q' z o ⟨fun K => (S K).on H x,Calls.on H x C,size⟩
  | cons n₁ xs ih =>
    intro a t vars u c L θ ρ y ext Hu H still ka kt q E
    unfold enter at q
    obtain ⟨a',ka',ea,q⟩ := settleAt_ Hu ka.live q
    split at q
    · rename_i k₁ m₁ X B
      obtain ⟨gk,_,p₁,q₁⟩ := runBind.mp q
      rw [runFresh] at p₁; cases p₁
      have kP := ka.one ka' ea
      obtain ⟨kX,_⟩ := kP.dom H.closed
      refine Ready.conv (ps := n₁::xs) (A := θ.act (.pi k₁ m₁ X B)) ?_ ea
      have ty := kP.mean θ rfl
      have eP : θ.act (.pi k₁ m₁ X B) = .pi k₁ m₁ (θ.act X) (θ.act B) := by rw [SigMap.act]
      rw [eP] at ty ⊢
      intro k' m' X' B' e w u' sh j wj
      obtain ⟨eX,eB⟩ := e.ofPi
      have j := j.conv eX.symm
      have x := extSet H.made θ u'
      have at_ : (SigMap.set θ (freshName c.next) u').act (.global (freshName c.next)) = u' := by rw [SigMap.act,setHere]
      have sub : ∀ k, L k → More L c k := fun _ => .inl
      have H₁ := H.more kX.live sh j
      have tB : (SigMap.set θ (freshName c.next) u').act (UK2.subst [.global (freshName c.next)] B) = UK2.subst [u'] (θ.act B) := by
        rw [SigMap.actSub (H₁.closed _ rfl),List.map_cons,List.map_nil,at_,x.act ka'.2]
      have vs : Vars s (One (SigMap.set θ (freshName c.next) u')) (More L c) [(n₁,.global (freshName c.next),X)] :=
        oneVar ⟨.inr rfl,kX.live.mono sub,fun _ e => by cases e; rw [at_,x.act kX.live]; exact j⟩
      have next := ih (ρ := (n₁,w)::ρ) (ext.trans x H.made.plain) (Hu.more kX.live sh j) (H₁.within vs) still
        ⟨liveSub (seen := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩,fun _ e => by cases e; rw [tB]; exact ty.ofPi.2 _ j⟩
        (show In (More L c) 0 (.app t (.global (freshName c.next))) from ⟨kt.mono sub,.inr rfl⟩) q₁
        fun K => .cons (by rw [at_,x.act kX.live]; exact (wj K).conv (.refl _) eX) ((E K).on x H.made.vars)
      rw [tB] at next
      exact next.conv (eB.inst (.refl _)).symm
    · cases q

theorem namedMem {α} {home} {pick : Item → Option α} {m d} (h : Meaning.named all home pick = some (m,d)) : ∃ mod ∈ all, mod.name = m ∧ ∃ i ∈ mod.items, pick i = some d := by
  unfold Meaning.named at h
  obtain ⟨mod,q,h⟩ := Option.bind_eq_some_iff.mp h
  have here := eq_of_beq (List.find?_some (p := fun n : Module => n.name == home) q)
  dsimp only at h
  split at h
  · rename_i e
    cases h
    obtain ⟨i,a,b⟩ := List.exists_of_findSome?_eq_some e
    exact ⟨mod,List.mem_of_find?_eq_some q,here,i,a,b⟩
  · have h := Meaning.onlyMem h
    obtain ⟨⟨n,hole,d'⟩,a,h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    · cases h
    cases h
    obtain ⟨k,_,h⟩ := List.mem_filterMap.mp a
    obtain ⟨n',q,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i,r,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d'',t,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨n,List.mem_of_find?_eq_some q,rfl,i,List.mem_of_find?_eq_some r,t⟩
theorem bodyMem {home x m d} (h : Meaning.body all home x = some (m,d)) : ∃ mod ∈ all, mod.name = m ∧ .fn d ∈ mod.items := by
  have item : ∀ {i}, Meaning.fnItem x i = some d → i = .fn d := fun {i} e => by
    cases i with
    | fn => simp only [Meaning.fnItem] at e; split at e <;> cases e; rfl
    | _ => cases e
  unfold Meaning.body at h
  obtain ⟨⟨m',d'⟩,q,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
    obtain ⟨mod,a,b,i,c,e⟩ := namedMem q
    exact ⟨mod,a,b,item e ▸ c⟩
  · have h := Meaning.onlyMem h
    obtain ⟨mod,a,h⟩ := List.mem_filterMap.mp h
    split at h
    · obtain ⟨d',e,h⟩ := Option.map_eq_some_iff.mp h
      cases h
      obtain ⟨i,c,e⟩ := List.exists_of_findSome?_eq_some e
      exact ⟨mod,a,rfl,item e ▸ c⟩
    · cases h

theorem structuredAt (S : structured all plan = true) {home x m d b r i} (h : Meaning.body all home x = some (m,d)) (db : d.body = some b) (hp : plan m d.name = some (r,i)) :
    Structural.ok all plan m r (paramMarks i (d.params.map paramName) []) b = true := by
  obtain ⟨mod,a,rfl,e⟩ := bodyMem h
  have := List.all_eq_true.mp (List.all_eq_true.mp S _ a) _ e
  simpa [structuredFn,hp,db] using this

include D full in
/-- **Every function of the plan is ready for its arguments**, whatever the size
of the argument that it goes down on. The induction is on the rank, then on that size. -/
theorem Program.ready {views} (P : Program s M all views) (S : structured all plan = true) : ∀ rank B {θ c m v x f m' d b i}, views θ c m v → Names v x f →
    Meaning.body all m x = some (m',d) → d.body = some b → plan m' d.name = some (rank,i) →
    Ready s M all m' b (fun ρ => Sized B ρ (paramMarks i (d.params.map paramName) [])) (d.params.map paramName) [] (θ.act f.ty) := by
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihr =>
  intro B
  induction B using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
  | h B ihb =>
  intro θ c m v x f m' d b i vw nm hb db hp
  have names : d.params.map nameOf = d.params.map paramName := List.map_congr_left fun a _ => nameParam a
  rcases P.told vw nm hb db with ⟨p',rfl,ne,_⟩ | ⟨θ',c',own,a,whole,vo,kf,eq,kw,_,p',name,u,r,Hu,q,rest⟩
  · refine Ready.has fun ws len => ⟨1,.proof,?_⟩
    have l : ∀ {ps : List String} {ws : List Meaning.Val} {ρ : Vars₀}, "refl" ∉ ps → ρ.lookup "refl" = none → (pushed ps ws ρ).lookup "refl" = none := by
      intro ps
      induction ps with
      | nil => intro ws ρ _ h; cases ws <;> exact h
      | cons p ps ih =>
        intro ws ρ ne h
        cases ws with
        | nil => exact h
        | cons w ws =>
          refine ih (fun h => ne (.tail _ h)) ?_
          have : ("refl" == p) = false := by simp only [beq_eq_false_iff_ne]; intro h; subst h; exact ne (.head _)
          simpa [List.lookup,this] using h
    have l := l (ws := ws) (ρ := []) (names ▸ ne) rfl
    rw [evalAt.eq_def]; dsimp only
    rw [show local_ (pushed (d.params.map paramName) ws []) "refl" [] = none from l]; rfl
  · obtain ⟨still,none_,H₀⟩ := P.here vo
    have H₁ : Here s M Plain θ' {own with vars := []} c' := by
      have : {own with vars := []} = own := by rw [← none_]
      rw [this]; exact H₀
    rw [names] at q
    refine Ready.conv ?_ eq
    refine enterReady D full H₀ (structuredAt S hb db hp) rest (fun J => P.knows D full J vo) ?_ (.refl _ _) Hu H₁ still kf kw q fun _ => .nil
    intro x₁ f₁ m₁ d₁ b₁ r₁ i₁ nm₁ hb₁ db₁ hp₁
    refine Ready.any fun B' => Ready.given fun low => ?_
    rcases low with low | ⟨rfl,low⟩
    · exact ihr r₁ low B' vo nm₁ hb₁ db₁ hp₁
    · exact ihb B' low vo nm₁ hb₁ db₁ hp₁

/-- `ws` are values for the parameters of a function of type `A`, and `us` are
the kernel's terms for them. -/
inductive Suits (s : Sig) (M : Marks) (all : List Module) : List Meaning.Val → List Expr → Expr → Prop
  | nil : Suits s M all [] [] A
  | cons : Ev A (.pi k m X C) → Shut u → El s.fams u X → (∀ K, At s M all K w u X) → Suits s M all ws us (UK2.subst [u] C) → Suits s M all (w::ws) (u::us) A

theorem Ready.run {m b} {P : Vars₀ → Prop} {A us} : ∀ {ps ws ρ}, Ready s M all m b P ps ρ A → Suits s M all ws us A → ws.length = ps.length → P (pushed ps ws ρ) → Has all m (pushed ps ws ρ) b := by
  intro ps ws ρ h k
  induction k generalizing ps ρ with
  | nil => intro len p; cases ps with | nil => exact h p | cons => cases len
  | cons e sh j a _ ih => intro len p; cases ps with | nil => cases len | cons => exact ih (h _ _ _ _ e _ _ sh j a) (by simpa using len) p

variable {views : Views₀} {m m' x : String} {f : FnInfo} {g : FnDecl} {b : Syn} {i : Nat}
include D full in
/-- **Structural recursion ends.** In a program that was compared and whose plan
is structured, a function of the plan has a value at every list of arguments. -/
theorem Program.halts (P : Program s M all views) (S : structured all plan = true) (vw : views θ c m v) (nm : Names v x f)
    (hb : Meaning.body all m x = some (m',g)) (db : g.body = some b) (hp : plan m' g.name = some (rank,i)) {ws us} (k : Suits s M all ws us (θ.act f.ty)) (len : ws.length = g.params.length) (p) :
    ∃ N h o, evalAt all N m [] (.name p x []) = some h ∧ applyAt all N h ws = some o := by
  have size : ws.length = (g.params.map paramName).length := by simp [len]
  have big : ∀ (i : Nat) w, ws[i]? = some w → sizeOf w ≤ sizeOf ws :=
    fun _ _ e => Nat.le_of_lt (sizeMem (List.mem_of_getElem? e))
  have run := Ready.run (P.ready D full S rank (sizeOf ws,sizeOf ws) vw nm hb db hp) k size
    (paramsSized size (big i) (big _) .nil)
  obtain ⟨n₁,n₂⟩ := P.names vw nm
  obtain ⟨N,h,ev,cl,_⟩ := nameHas (ρ := []) (p := p) (ts := []) rfl (by simp [n₁]) n₂ hb db fun e => by
    rw [e] at len run; cases List.length_eq_zero_iff.mp len; exact run
  by_cases e : g.params = []
  · rw [e] at len; cases List.length_eq_zero_iff.mp len
    exact ⟨N,h,h,ev,applyNil⟩
  · obtain ⟨N',o,ap⟩ := applyHas size (by simpa using e) run
    rw [← cl e] at ap
    exact ⟨max N N',h,o,evalUp (Nat.le_max_left ..) ev,applyUp (Nat.le_max_right ..) ap⟩

/-- What a function gives for arguments is what its kernel term gives. -/
theorem Suits.apply {ws us A} (k : Suits s M all ws us A) : ∀ {h t N K o}, (∀ K, At s M all K h t A) → applyAt all N h ws = some o → ∃ T, At s M all K o (us.foldl .app t) T := by
  induction k with
  | nil => intro h t N K o a ap; rw [applyNil] at ap; cases ap; exact ⟨_,a K⟩
  | @cons A k' m' X C u w ws us e sh j a k ih =>
    intro h t N K o J ap
    have one : ∃ n₁ n₂ r, applyAt all n₁ h [w] = some r ∧ applyAt all n₂ r ws = some o := by
      rcases ((J 0).conv (.refl _) e.symm).ofPi with ⟨rfl,_⟩ | ⟨_,_,_,_,rfl⟩
      · rw [applyProof] at ap; cases ap; exact ⟨0,0,.proof,applyProof,applyProof⟩
      · obtain ⟨n₂,r,_,p,q⟩ := applySplit ap; exact ⟨_,n₂,r,p,q⟩
    obtain ⟨n₁,n₂,r,p,q⟩ := one
    exact ih (fun K => ((J (K+cost n₁+1)).conv (.refl _) e.symm).app (Nat.lt_succ_self _) sh j (a _) p) q

include D full in
/-- **The kernel term of a function gives, for all arguments, the value that the source has.** -/
theorem Program.total (P : Program s M all views) (S : structured all plan = true) (vw : views θ c m v) (nm : Names v x f)
    (hb : Meaning.body all m x = some (m',g)) (db : g.body = some b) (hp : plan m' g.name = some (rank,i)) {ws us} (k : Suits s M all ws us (θ.act f.ty)) (len : ws.length = g.params.length) (p) :
    ∃ N h o, evalAt all N m [] (.name p x []) = some h ∧ applyAt all N h ws = some o ∧ ∀ K, ∃ T, At s M all K o (us.foldl .app (θ.act (.global f.key))) T := by
  obtain ⟨N,h,o,ev,ap⟩ := P.halts D full S vw nm hb db hp k len p
  exact ⟨N,h,o,ev,ap,fun K => k.apply (fun K => P.right D full vw nm ev K) ap⟩

include D full in
/-- The value of a function without parameters is an argument that `Suits` accepts. -/
theorem Program.argument (P : Program s M all views) (S : structured all plan = true) (vw : views θ c m v) (nm : Names v x f)
    (hb : Meaning.body all m x = some (m',g)) (db : g.body = some b) (hp : plan m' g.name = some (rank,i)) (none_ : g.params = []) :
    ∃ w, Shut (θ.act (.global f.key)) ∧ El s.fams (θ.act (.global f.key)) (θ.act f.ty) ∧ ∀ K, At s M all K w (θ.act (.global f.key)) (θ.act f.ty) := by
  obtain ⟨N,w,_,ev,_⟩ := P.halts D full S vw nm hb db hp .nil (by rw [none_]; rfl) ⟨"",0,0⟩
  obtain ⟨_,_,H⟩ := P.here vw
  obtain ⟨_,_,key,en,_,mi,st,_⟩ := id nm
  refine ⟨w,H.good.shut (H.made.plain _ (H.made.known.fns key en f mi st).1),?_,P.right D full vw nm ev⟩
  rw [SigMap.act]; exact H.good.right.fns key en f mi st
#print axioms Program.total
end Surface.Reread
